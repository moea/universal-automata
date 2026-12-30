"""Run with python3 -B lean/Strong/serial_example.py.

Close the single-diagonal loop at logical slot resolution. The port returns
the XOR of earlier writes at power-of-two distances, inverted on a probe.
Only the test harness has the time, tape, echo history and expected schedule.
This checks SerialTiming and SerialCompact without simulating physical cells.
"""

from netlist import U15


class Controller:
    """One clock/data input, one enable pulse, and finite registers only."""

    def __init__(self, state, scan):
        self.state, self.scan = state, scan
        self.mode = "done"
        self.enabled = False
        self.phase = self.wait = self.hold = 0

    def sample(self, bit):
        # When reading pair i+1, issue pair i a field at a time.
        if self.mode in ("done", "stop"):
            return 0
        if self.mode == "seek":
            if not bit:
                return 0
            self.mode, self.partial = "first", ()
        field = len(self.partial)
        if self.mode == "first":
            sent = 0
        elif field == 0:
            sent = 1
        elif self.mode == "pad":
            sent = 0
        elif (field == 1) == (self.direction == 1):
            sent = self.carry
        else:
            sent = self.mode == "run" and self.partial[0] and bit
        self.partial += (bit,)
        if field == 2:
            valid, left, right = self.partial
            self.partial = ()
            near, far = (right, left) if self.direction == 1 else (left, right)
            if self.mode == "first":
                self.scan, self.saved, self.mode = near, far, "run"
            elif self.mode == "run":
                self.carry, self.saved = self.saved, far
                if not valid:
                    self.mode = "tail"
            elif self.mode == "tail":
                self.mode = "pad"
            else:
                self.mode = "done"
        return sent

    def tick(self, enable, reply):
        # A bit enters the holding register every 12 slots and leaves after 6.
        write = self.phase in (9, 11) and self.wait == 6 and bool(self.hold)
        alarm = False
        if self.enabled and self.phase in (4, 8) and not reply:
            assert self.mode in ("done", "stop") and not self.hold
            self.wait = 6 if self.phase == 8 else 12
            if self.mode == "done":
                instruction = U15[self.scan][self.state]
                if instruction is None:
                    self.mode, alarm = "stop", True
                else:
                    self.carry, self.direction, self.state = instruction
                    self.mode = "seek"
        elif self.wait:
            self.wait -= 1
        else:
            self.hold = self.sample(not reply)
            self.wait = 11
        self.enabled |= enable
        self.phase = (self.phase + 1) % 12
        return write, alarm


def word(tape, head, width):
    return [bit for i in range(1, width + 1)
            for bit in (1, head - i in tape, head + i in tape)]


def check_right_move(writes, echoes):
    """Check the first sweep in §4.2, including both output tails."""
    command = 1024

    def triple(start, bit):
        return "".join("1" if bit(command + start + j) else "0" for j in (0, 12, 24))

    assert [triple(s, echoes.__getitem__) for s in (13, 49, 85)] == ["000", "101", "111"]
    assert not echoes[command + 121]
    assert [triple(s, writes.__contains__) for s in (91, 127, 163, 199)] == [
        "111", "100", "110", "100"]


def run(state, tape, rounds, halt, noisy=False, check_trace=None):
    b = max(1, max(map(abs, tape), default=0))
    scale = 1
    while scale <= max(114, 36 * b + 49):
        scale *= 4
    enable = 2 * scale
    preload = {0} | {enable + 42 + 7 + 12 * i for i, x in enumerate(word(tape, 0, b)) if x}
    end = (4 * scale) << rounds
    controller = Controller(state, 0 in tape)
    echoes = bytearray(end)
    writes, alarms, headers, first_reads = set(), [], {}, []
    for slot in range(end):
        phase = controller.phase
        query = phase in (3, 4, 5, 8)
        reply = query and not echoes[slot]
        if controller.enabled and phase in (4, 8) and not reply:
            headers[slot] = (controller.state, controller.scan) if controller.mode == "done" else None
        elif len(headers) > len(first_reads) and not controller.wait:
            first_reads.append(slot)
        # Stress the flush logic with high bits after the first missing validity.
        if noisy and headers and phase in (3, 5):
            blank = controller.mode == "run" and controller.partial and not controller.partial[0]
            if blank or controller.mode in ("tail", "pad", "done"):
                reply = False
        write, alarm = controller.tick(slot == enable, reply)
        if alarm:
            alarms.append(slot)
        if write or slot in preload:
            assert not query and not echoes[slot] and (not write or slot >= 4 * scale)
            assert all(slot - (1 << k) not in writes for k in range(slot.bit_length()))
            writes.add(slot)
            delay = 1
            while slot + delay < end:
                echoes[slot + delay] ^= 1
                delay *= 2

    if check_trace:
        check_trace(writes, echoes)

    # Replay independently on a tape indexed by absolute head position.
    head, expected, stray = 0, set(), 0
    tape = tape.copy()
    edges = [4 * scale << n for n in range(rounds)]
    assert list(headers) == edges
    assert first_reads == [edge + (13 if n % 2 == 0 else 7) for n, edge in enumerate(edges)]
    assert alarms == ([] if halt is None else [edges[halt]])
    for n, edge in enumerate(edges):
        if state is None:
            assert headers[edge] is None
            continue
        assert headers[edge] == (state, head in tape)
        bits = word(tape, head, b + 2 * n)
        start = first_reads[n]
        gap = 3 * (n + 1) + (n + 1) // 2
        stop = start + 12 * (gap + len(bits) + 1)
        assert list(echoes[start:stop:12]) == [0] * gap + bits + [0]
        stray += sum(echoes[edge + (11 if n % 2 == 0 else 9):2 * edge:12])
        move = U15[head in tape][state]
        if move is None:
            state = None
            continue
        mark, direction, state = move
        (tape.add if mark else tape.discard)(head)
        head += direction
        successor = word(tape, head, b + 2 * n + 2)
        first = start + 12 * gap + 42
        assert first == edge + 7 + 42 * (n + 2)
        expected.update(first + 12 * i for i, x in enumerate(successor) if x)
    assert writes == preload | expected
    assert stray or halt == 0
    return len(writes), alarms, stray


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for name, args, check_trace in [
        ("right move in section 4.2", (1, {-2, 1, 2}, 2, None), check_right_move),
        ("immediate halt", (9, {0}, 2, 0), None),
        ("halt after two moves", (7, {-2, -1}, 4, 2), None),
        ("both directions", (0, {-2, -1, 2}, 4, None), None),
        # States 3 and 5 alternate moving left forever over fresh blanks.
        ("blank leftward walk", (3, set(), 4, None), None),
    ]:
        result = run(*args, check_trace=check_trace)
        assert run(*args, noisy=True, check_trace=check_trace) == result
        print(f"{name}: {result[0]} writes, alarms {result[1]}, {result[2]} off-phase echoes")
