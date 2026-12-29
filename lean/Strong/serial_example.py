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
        self.phase = self.wait = self.pipe = 0

    def sample(self, bit):
        # Send the preceding output triple while assembling the next input.
        if self.mode in ("done", "stop"):
            return 0
        if self.mode == "seek":
            if not bit:
                return 0
            self.mode, self.partial, self.out = "first", (), (0, 0, 0)
        sent = self.out[len(self.partial)]
        self.partial += (bit,)
        if len(self.partial) < 3:
            return sent
        valid, left, right = self.partial
        self.partial = ()
        near, far = (right, left) if self.direction == 1 else (left, right)
        if self.mode == "first":
            self.scan, self.saved, self.mode = near, far, "run"
        elif self.mode in ("run", "tail"):
            take = near if self.mode == "run" and valid else 0
            self.out = (1, self.carry, take) if self.direction == 1 else (1, take, self.carry)
            self.carry, self.saved = self.saved, far
            if self.mode == "tail":
                self.mode = "pad"
            elif not valid:
                self.mode = "tail"
        elif self.mode == "pad":
            self.out, self.mode = (1, 0, 0), "flush"
        else:
            self.mode = "done"
        return sent

    def tick(self, enable, reply):
        # A bit enters the five-stage pipe every 12 slots and leaves after 54.
        write = self.phase in (9, 11) and self.wait == 6 and bool(self.pipe >> 4)
        alarm = False
        if self.enabled and self.phase in (4, 8) and not reply:
            assert self.mode in ("done", "stop") and not self.pipe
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
            self.pipe = ((self.pipe << 1) & 31) | self.sample(not reply)
            self.wait = 11
        self.enabled |= enable
        self.phase = (self.phase + 1) % 12
        return write, alarm


def word(tape, head, width):
    return [bit for i in range(1, width + 1)
            for bit in (1, head - i in tape, head + i in tape)]


def run(state, tape, rounds, halt, noisy=False):
    b = max(1, max(map(abs, tape), default=0))
    scale = 1
    while scale <= 8 * (126 + 24 * b):
        scale *= 4
    enable = 2 * scale
    preload = {0} | {enable + 126 + 7 + 12 * i for i, x in enumerate(word(tape, 0, b)) if x}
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
            if blank or controller.mode in ("tail", "pad", "flush", "done"):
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
        gap = 10 * (n + 1) + (n + 1) // 2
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
        first = start + 12 * gap + 126
        assert first == edge + 7 + 126 * (n + 2)
        expected.update(first + 12 * i for i, x in enumerate(successor) if x)
    assert writes == preload | expected
    assert stray or halt == 0
    return len(writes), alarms, stray


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for name, args in [
        ("immediate halt", (9, {0}, 2, 0)),
        ("halt after two moves", (7, {-2, -1}, 4, 2)),
        ("both directions", (0, {-2, -1, 2}, 4, None)),
        # States 3 and 5 alternate moving left forever over fresh blanks.
        ("blank leftward walk", (3, set(), 4, None)),
    ]:
        result = run(*args)
        assert run(*args, noisy=True) == result
        print(f"{name}: {result[0]} writes, alarms {result[1]}, {result[2]} off-phase echoes")
