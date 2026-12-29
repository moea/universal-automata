"""Single-diagonal VETO controller. Run with python3 -B.

At slot q, first marks q = 2*T0, load is the initial data bit for
q+1, and reply is the raw return for q. Probe and write drive slot
q+1, halt is immediate. The clock pair at slot zero is external.
All registers start empty, encoding state 0 and scanned bit 0.
The tests also seed other headers directly to exercise every instruction.
These simulations check only the register logic and external pins.
"""

from collections import Counter
from functools import reduce
from itertools import product

from netlist import Circuit, U15


class SerialCircuit(Circuit):
    def build(self):
        R, N, V = self.reg, self.link, self.veto
        first, load, reply = map(self.port, ("first", "load", "reply"))
        neg = {"0": "1", "1": "0"}

        def inv(x):
            if x not in neg:
                y = V(x, "1")
                neg[x], neg[y] = y, x
            return neg[x]

        def both(x, *xs):
            return reduce(lambda a, b: V(inv(b), a), xs, x)

        def either(*xs):
            return inv(reduce(lambda a, b: V(b, a), xs, "1"))

        def mux(c, x, y):
            return either(both(x, c), V(c, y))

        def latch(r, c, x):
            N(r, mux(c, x, r))

        # A six-stage twisted ring gives twelve phases from all zeroes.
        p = [R(f"p{i}") for i in range(6)]
        for target, source in zip(p, [inv(p[-1])] + p):
            N(target, source)
        p3, p4, p5 = (V(p[i], p[i-1]) for i in (3, 4, 5))
        p7, p8, p10 = (V(p[i-1], p[i]) for i in (1, 2, 4))
        probe = either(V(p[4], p[1]), p7)  # now 2,3,4,7

        armed, stopped, scan = map(R, ("armed", "stopped", "scan"))
        N(armed, either(armed, first))
        edge = both(V(stopped, V(reply, armed)), either(p4, p8))
        state = [R(f"q{i}") for i in range(4)]
        select = [both(*(v if q >> j & 1 else inv(v) for j, v in enumerate(state)))
                  for q in range(15)]
        halt = both(edge, scan, select[9])
        N(stopped, either(stopped, halt))
        begin = V(halt, edge)

        def decode(test):
            # Share state decoders across all outputs and scan polarities.
            terms = []
            for q, sel in enumerate(select):
                lo, hi = (ins is not None and test(*ins) for ins in (U15[0][q], U15[1][q]))
                if lo or hi:
                    terms.append(sel if lo and hi else V(scan if lo else inv(scan), sel))
            return either(*terms)

        for i, reg in enumerate(state):
            latch(reg, begin, decode(lambda w, d, q: q >> i & 1))
        move, short, skip = map(R, ("move", "short", "skip"))
        latch(move, begin, decode(lambda w, d, q: d == 1))
        latch(short, begin, p8)
        # After phase 4, skip the immediately following phase 5.
        N(skip, begin)
        sample = V(skip, mux(short, p3, p5))

        # Wait for the first valid triple. Shift out the previous triple
        # while collecting validity, left, right. No row counter or end bit.
        seek, run, tail, pad = map(R, ("seek", "run", "tail", "pad"))
        left, right, valid, payload = map(R, ("left", "right", "valid", "payload"))
        emit, out_l, out_r = map(R, ("emit", "outL", "outR"))
        flag = V(right, V(left, "1"))
        capture = both(sample, flag, either(V(reply, seek), run, emit))
        N(left, either(capture, V(sample, left)))
        latch(right, sample, left)
        latch(valid, capture, inv(reply))
        latch(payload, both(sample, left), inv(reply))
        end = both(sample, right)
        near, far = mux(move, inv(reply), payload), mux(move, payload, inv(reply))
        latch(scan, both(end, seek), near)
        N(seek, either(begin, V(end, seek)))
        latch(run, end, either(seek, both(run, valid)))
        latch(tail, end, V(valid, run))
        latch(pad, end, tail)

        carry, saved = map(R, ("carry", "saved"))
        latch(saved, end, far)
        latch(carry, either(begin, both(end, run)), mux(begin, decode(lambda w, d, q: w), saved))
        latch(emit, end, either(run, tail, pad))
        put = both(carry, either(run, tail))
        take = both(near, run, valid)
        latch(out_l, end, mux(move, put, take))
        latch(out_r, end, mux(move, take, put))
        sent = either(both(emit, flag), both(left, out_l), both(right, out_r))

        # Five data bits suffice for 54 slots. Form the write pin a slot
        # early at phase 8 or 10. The pipe is empty between instructions.
        for i in range(5):
            reg = R(f"pipe{i}")
            latch(reg, sample, sent)
            sent = reg
        write = either(load, both(sent, mux(short, p8, p10)))
        self.outputs.update(halt=halt, write=write, probe=probe)
        assert all(src is not None for src in self.ff.values())
        return self

    def graph(self):
        graph = super().graph()
        uses = Counter(self.ff.values())
        uses.update(self.outputs.values())
        for _, a, b in graph["veto"]:
            uses.update((a, b))
        # Two write arms and one extra copy for circulating constant one.
        graph["forks"] = sum(n-1 for x, n in uses.items() if x != "0") + 2
        return graph


def compare(graph, state, scan, stimuli):
    """Replay the actual gate list, comparing all three output pins."""
    from serial_example import Controller

    ref = Controller(state, scan)
    wires = dict.fromkeys(graph["registers"], False)
    wires.update({f"q{i}": bool(state >> i & 1) for i in range(4)})
    wires.update({"0": False, "1": True, "scan": scan})
    outputs = graph["outputs"]
    regs = list(graph["registers"].items())
    last = loaded = False
    for q, (enable, load, reply) in enumerate(stimuli):
        wires.update(first=enable, load=load, reply=reply)
        for v, a, b in graph["veto"]:
            wires[v] = not wires[a] and wires[b]
        fired, halt = ref.tick(enable, reply)
        actual = last, wires[outputs["halt"]], wires[outputs["probe"]]
        expected = fired or loaded, halt, ref.phase in (3, 4, 5, 8)
        assert actual == expected, (state, scan, q, actual, expected)
        last, loaded = wires[outputs["write"]], load
        wires.update({reg: wires[src] for reg, src in regs})
        if ref.mode == "done":
            assert all(wires[f"q{i}"] == (ref.state >> i & 1) for i in range(4))
            assert wires["scan"] == ref.scan
    assert not last and not loaded
    return q+1


def stimuli(seed, short, lengths):
    """Inject valid command windows with noisy off-phase and trailing bits."""
    from random import Random

    rand = Random(seed)
    phase = 8 if short else 4
    start = 12*4 + phase
    for q in range(start):
        yield q == 24, q < 24 and rand.getrandbits(1), True
    for length in lengths:
        gap = rand.randrange(17)
        row = [b for _ in range(length) for b in (1, rand.getrandbits(1), rand.getrandbits(1))]
        bits = [0]*gap + row + [0]
        offset = 7 if phase == 8 else 13
        span = 12*(len(bits)+21) + (4 if phase == 4 else 8)
        for j in range(span):
            i, sub = divmod(j-offset, 12)
            if (phase+j) % 12 in (4, 8):
                reply = j != 0
            elif sub == 0 and 0 <= i < len(bits):
                reply = not bits[i]
            else:
                reply = rand.getrandbits(1)
            yield False, False, reply
        phase = 12-phase


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    graph = SerialCircuit().build().graph()
    print(len(graph["veto"]), "VETOs,", len(graph["registers"]), "registers,",
          graph["forks"], "forks")
    slots = 0
    for state, scan, short in product(range(15), range(2), range(2)):
        seed = 4*state + 2*scan + short
        slots += compare(graph, state, scan, stimuli(seed, short, [1, 3, 8, 16]))
    print("Checked all 30 instructions in both clock phases over", slots, "slots")
