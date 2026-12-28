"""An input-independent VETO netlist for the U15 streaming controller.
Register values are packet-presence feedback wires. A logical wire of
fanout k>1 needs k-1 SMALL or composite forks. No tri-state joins.
"""

from collections import Counter
from functools import reduce
from itertools import product


# Entries are write, signed move, next state. Same order as SourceMachine.u15.
def entries(line):
    return [
        None if z == "-" else (int(z[0] == "b"), 1 if z[1] == "R" else -1, int(z[2:]))
        for z in line.split()
    ]


U15 = [
    entries(s)
    for s in [
        "cR1 bR2 cL6 cL5 bR0 bL3 cL7 bL8 cR0 bL10 cR11 cR12 cL1 cL2 cR13",
        "bR0 bR0 cL4 bL4 bL3 bL3 bL6 bL6 bL9 - bR13 bR11 bR11 cR14 bR13",
    ]
]


class Circuit:
    def __init__(self):
        self.nodes = {}
        self.ports = []
        self.ff = {}
        self.outputs = {}

    def port(self, name):
        if name not in self.ports:
            self.ports.append(name)
        return name

    def reg(self, name):
        self.ff.setdefault(name, None)
        return name

    def link(self, name, driver):
        assert name in self.ff and self.ff[name] is None
        self.ff[name] = driver

    def shift(self, name, d, z):
        for k in range(d):
            n = self.reg(name + "_" + str(k))
            self.link(n, z)
            z = n
        return z

    def veto(self, inhibit, data):
        if inhibit == "0":
            return data
        if inhibit == "1" or data == "0" or inhibit == data:
            return "0"
        p = inhibit, data
        if p not in self.nodes:
            self.nodes[p] = "v" + str(len(self.nodes))
        return self.nodes[p]

    def build(self):
        P, R, N, V = self.port, self.reg, self.link, self.veto
        NOT = lambda x: V(x, "1")
        AND = lambda *xs: reduce(lambda x, y: V(NOT(y), x), xs, "1")
        OR = lambda *xs: reduce(lambda x, y: NOT(V(x, NOT(y))), xs, "0")
        mux = lambda c, x, y: OR(AND(c, x), V(c, y))

        def latch(name, c, d):
            N(name, mux(c, d, R(name)))

        def onehot(bits, i):
            return AND(*(v if i >> j & 1 else NOT(v) for j, v in enumerate(bits)))

        # Phase 0 starts with p1=p2=0. Input begins later.
        p1, p2 = R("p1"), R("p2")
        N(p1, NOT(OR(p1, p2)))
        N(p2, p1)
        armed, stopped = R("armed"), R("stopped")
        first = P("first")
        N(armed, OR(armed, first))
        # Read returns are raw. A missing probe signals a one on read slots.
        edge = AND(armed, NOT(stopped), NOT(P("clockReturn")))
        state = [R("q" + str(i)) for i in range(4)]
        bit = R("bit")
        fire = {}
        for b, q in product(range(2), range(15)):
            fire[b, q] = AND(edge, bit if b else NOT(bit), onehot(state, q))
        halt = fire[1, 9]
        N(stopped, OR(stopped, halt))
        self.outputs["halt"] = halt
        begin = V(halt, edge)

        def decoded(prop):
            return OR(*(fire[b, q] for b, q in fire if U15[b][q] and prop(*U15[b][q])))

        for j in range(4):
            latch(
                state[j],
                OR(first, begin),
                mux(
                    first,
                    P("init" + str(j)),
                    decoded(lambda w, d, s, j=j: (s >> j) & 1),
                ),
            )
        dest2, right = R("dest2"), R("right")
        latch(dest2, begin, p2)
        latch(right, begin, decoded(lambda w, d, s: d == 1))
        listen = AND(armed, NOT(stopped), NOT(edge), mux(dest2, p2, p1))
        # Exactly one active read bank at a selected reply.
        seen, end, lo, hi = [
            NOT(mux(dest2, P("a" + key), P("b" + key))) for key in "VELR"
        ]
        wait, run, flush, tail, pad = [
            R(k) for k in ("wait", "run", "flush", "tail", "pad")
        ]
        grab = AND(listen, seen, OR(wait, run))
        start = AND(wait, grab)
        latch(bit, OR(first, start), mux(first, P("head"), mux(right, hi, lo)))
        N(wait, OR(begin, V(grab, wait)))
        N(run, OR(V(grab, run), V(end, grab)))
        N(flush, OR(V(listen, flush), AND(grab, end)))
        N(tail, mux(listen, flush, tail))
        N(pad, mux(listen, tail, pad))
        # The two tracks carry the tape stacks, nearest cells first.
        x, w = R("x"), R("w")
        latch(x, grab, mux(right, lo, hi))
        latch(
            w,
            OR(begin, AND(listen, OR(run, flush))),
            mux(begin, decoded(lambda w, d, s: w), x),
        )
        emit = AND(listen, OR(AND(run, seen), flush, tail, pad))
        cmd = [
            emit,
            AND(pad, emit),
            AND(emit, NOT(pad), mux(right, w, AND(run, lo))),
            AND(emit, NOT(pad), mux(right, AND(run, hi), w)),
        ]
        for key, v in zip("VELR", cmd):
            load = self.shift("init" + key, 3, P("load" + key))
            for c, z in [("a", OR(load, V(dest2, v))), ("b", AND(dest2, v))]:
                # Two registers plus the outgoing one-slot command path.
                self.outputs[c + key] = self.shift("out" + c + key, 2, z)
        self.outputs["probeA"] = p1  # q+1 has residue 2
        self.outputs["probeB"] = NOT(OR(p1, p2))  # q+1 has residue 1
        self.outputs["probeClock"] = "1"
        assert all(x is not None for x in self.ff.values())
        return self

    def graph(self):
        # Remove unused logic before counting fork multiplicities.
        use = Counter(list(self.ff.values()) + list(self.outputs.values()))
        gates = []
        for (a, b), v in reversed(list(self.nodes.items())):
            if use[v]:
                gates.append([v, a, b])
                use.update([a, b])
        forks = sum(max(0, n - 1) for x, n in use.items() if x != "0")
        # A written one needs two simultaneous arms. Constant-one feedback
        # needs an extra circulating branch. Each duplicated probe has 4 arms.
        return {
            "inputs": self.ports,
            "registers": self.ff,
            "veto": gates[::-1],
            "outputs": self.outputs,
            "forks": forks + 8 + 1 + 6,
        }
