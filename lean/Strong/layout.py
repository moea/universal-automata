"""Place the finite controller and schedule one signal path per connection.

Space is measured in diagonal coordinates. The clock period Q is given
in pairs of physical steps. Lean checks the generated paths independently.
"""

import itertools
from collections import Counter, defaultdict, deque
from dataclasses import dataclass

from netlist import Circuit

I, Y = (1, 0, 0, 1), (1, 0, 0, -1)
CW, CCW = (0, -1, 1, 0), (0, 1, -1, 0)
SWAP, ANTI = (0, 1, 1, 0), (0, -1, -1, 0)
X = (-1, 0, 0, 1)


# Displacement, orientation and physical delay of the four turns.
# Positive chooses the side, same chooses the transverse orientation.
def corner(positive, same):
    return {
        (False, False): (1404, (0, 512), X),
        (False, True): (1040, (0, 512), CW),
        (True, False): (1392, (512, 0), CCW),
        (True, True): (1028, (512, 0), Y),
    }[positive, same]


def diag(p):
    x, y = p
    return x + y, x - y


def apply(m, p):
    a, b, c, d = m
    x, y = p
    return a * x + b * y, c * x + d * y


def compose(m, n):
    a, c = apply(m, n[::2])
    b, d = apply(m, n[1::2])
    return a, b, c, d


def offset(p, q, sign=1):
    return p[0] + sign * q[0], p[1] + sign * q[1]


M = 44
R = 1 << (2 * M)
S = 1 << (3 * M)
Q = R * R
GATE = -100 * S
BANKS = ["clock"] + [c + k for c in "ab" for k in "VELR"]
LANE = (
    ["first", "head"]
    + ["init" + str(j) for j in range(4)]
    + ["load" + k for k in "VELR"]
)
BOOT = -16
CLOCK = "clockGen"
WEST = (-1, 0)
EAST = (1, 0)
NORTH = (0, -1)
SOUTH = (0, 1)


def neg(p):
    return -p[0], -p[1]


def xy(p):  # diagonal half-integer anchor (x+1/2,y+1/2)
    a, b = diag(p)
    assert a % 2 == b % 2 == 1
    return a // 2, b // 2


def phys(x, y):
    return x + y, x - y


def anchor(x, y):
    return x + y + 1, x - y


def axes(f):
    return tuple(tuple(i // 2 for i in diag(apply(f, p))) for p in [(1, 1), (1, -1)])


def direction(p, q):
    x, y = offset(q, p, -1)
    assert bool(x) != bool(y)
    return (x // abs(x), 0) if x else (0, y // abs(y))


def length(p, q):
    x, y = offset(q, p, -1)
    return abs(x) + abs(y)


@dataclass(frozen=True)
class End:
    owner: str
    role: str
    lag: int = 0


class Graph:
    """Turn register feedback and gate fanout into timed, directed links."""

    def __init__(self, serial=None):
        self.net = net = Circuit().build().graph() if serial is None else serial
        self.banks = BANKS if serial is None else ["line"]
        self.lanes = LANE if serial is None else ["first", "load"]
        self.use = defaultdict(list)
        self.src = {}
        self.kind = {CLOCK: "fork", "detector": "veto"}
        self.links = []
        self.src["1"] = End(CLOCK, "side")
        self.links.append((End(CLOCK, "straight"), End(CLOCK, "in", 1)))
        for name in net["inputs"]:
            if name in self.lanes:
                self.src[name] = End(name, "loader")
            elif serial is not None:
                assert name == "reply"
                self.src[name] = End("line", "reply")
            else:
                assert name == "clockReturn" or name in BANKS
                self.src[name] = End(
                    "clock" if name == "clockReturn" else name, "reply"
                )
        for name, z in net["registers"].items():
            self.kind[name] = "veto"
            self.use[z].append(End(name, "B", 1))
            self.src[name] = End(name, "out")
        for v, a, b in net["veto"]:
            self.kind[v] = "veto"
            self.src[v] = End(v, "out")
            for wire, role in [(a, "A"), (b, "B")]:
                if wire != "0":
                    self.use[wire].append(End(v, role))
        for name, v in net["outputs"].items():
            if name == "halt":
                self.use[v].append(End("detector", "A"))
            elif serial is not None:
                roles = {"probe": ("probe",), "write": ("top", "bottom")}
                self.use[v].extend(End("line", role, 1) for role in roles[name])
            elif name.startswith("probe"):
                for bank in BANKS:
                    if (name == "probeClock" and bank == "clock") or (
                        bank != "clock" and name[-1].lower() == bank[0]
                    ):
                        self.use[v].append(End(bank, "probe", 1))
            else:
                assert name in BANKS[1:]
                for side in ("top", "bottom"):
                    self.use[v].append(End(name, side, 1))

        def connect(src, users):
            assert users
            if len(users) == 1:
                self.links.append((src, users[0]))
                return
            tag = "split" + str(len(self.kind))
            self.kind[tag] = "fork"
            self.links.append((src, End(tag, "in")))
            mid = len(users) // 2
            connect(End(tag, "side"), users[:mid])
            connect(End(tag, "straight"), users[mid:])

        for v, src in self.src.items():
            connect(src, self.use[v])
        assert (
            len({x for x, y in self.links})
            == len({y for x, y in self.links})
            == len(self.links)
        )
        assert Counter(self.kind.values()) == {
            "fork": net["forks"],
            "veto": len(net["veto"]) + len(net["registers"]) + 1,
        }
        self.pos = {g: (1000 + 60 * i) * S for i, g in enumerate(self.kind)}
        self.order()

    def order(self):
        """Assign gates and long route segments disjoint slots within one period."""
        waiting = Counter()
        succ = defaultdict(list)
        forward = []
        for i, (a, b) in enumerate(self.links):
            if b.lag:
                continue
            waiting[b.owner] += 1
            if a.owner in self.kind:
                succ[a.owner].append((i, b))
            else:
                forward.append((i, b))
        self.when = {CLOCK: 0}
        self.trunk = {}
        queue = deque(g for g in self.kind if not waiting[g])
        index = 0

        def visit(b):
            waiting[b.owner] -= 1
            if not waiting[b.owner]:
                assert b.owner not in self.when
                queue.append(b.owner)

        for i, b in forward:
            self.trunk[i] = 5 * Q // 16 + (len(self.trunk) + 1) * (Q // 4096)
            assert self.trunk[i] < 7 * Q // 16
            visit(b)
        while queue:
            a = queue.popleft()
            if a != CLOCK:
                index += 1
                self.when[a] = 15 * Q // 32 + index * (Q // 65536)
            for i, b in succ[a]:
                index += 1
                self.trunk[i] = 15 * Q // 32 + index * (Q // 65536)
                assert self.trunk[i] < 19 * Q // 32
                visit(b)
        assert self.when.keys() == self.kind.keys()
        j = 0
        for i, (a, b) in enumerate(self.links):
            if b.lag:
                j += 1
                self.trunk[i] = 11 * Q // 16 + j * (Q // 4096)
                assert self.trunk[i] < 13 * Q // 16
        events = sorted([*self.when.values(), *self.trunk.values(), Q])
        assert min(y - x for x, y in itertools.pairwise(events)) >= Q // 65536


class Plan:
    """Route one connection per lane, with a delay before and after its crossing."""

    def __init__(self, graph):
        self.g = graph
        self.top = (-300 - 5 * len(graph.links)) * S
        self.load = {
            p: ((500 + 6 * j) * S, self.top - 50 * S) for j, p in enumerate(graph.lanes)
        }

        for i, (a, b) in enumerate(graph.links):
            self.route(i, a, b)

    def origin(self, name):
        shift = self.host == 453 or self.g.kind[name] == "veto"
        return offset(phys(self.g.pos[name], GATE), (int(shift), 0))

    def port(self, end):
        n, role, lag = end.owner, end.role, end.lag
        if role == "loader":
            return 0, anchor(*self.load[n]), Y
        if n in self.g.banks:
            line = (1 + self.g.banks.index(n)) * 40 * S
            t, p, f = {
                "top": (-4, (-4, 5), Y),
                "bottom": (-4, (5, -4), X),
                "probe": (-2, (-5, 6), Y),
                "reply": (5, (2, -1), Y),
            }[role]
            u = 10001 if role in ("probe", "reply") else 0
            return t + lag * Q, offset(phys(u, line), p), f
        if self.host == 453:
            t, p, f = {
                "in": (0, (0, 0), I),
                "straight": (48, (45, 31), I),
                "side": (48, (-5, 27), X),
                "A": (0, (-10, 6), Y),
                "B": (0, (-12, -12), I),
                "out": (24, (10, -16), Y),
            }[role]
        else:
            t, p, f = {
                "in": (0, (-10, -3), I),
                "straight": (20, (-10, 11), SWAP),
                "side": (20, (-13, -8), X),
                "A": (0, (-13, -15), SWAP),
                "B": (0, (-13, 7), CCW),
                "out": (24, (11, -17), CCW),
            }[role]
        return self.g.when[n] + t + lag * Q, offset(self.origin(n), p), f

    def arm(self, end, src):
        n, role = end.owner, end.role
        _, p, f = self.port(end)
        x, y = xy(p)
        sign = axes(f)[0]
        if not src:
            sign = neg(sign)
        if role == "loader":
            assert sign == SOUTH
            return [(x, y)], 0
        if n in self.g.banks:
            i = self.g.banks.index(n)
            v = -1 if role in ("top", "probe") else 1
            u = -1 if role in ("top", "bottom") else 1
            assert sign == (0, v)
            h = (i + 1) * 40 * S + v * 4 * S
            col = u * (22 + 20 * i + 5 * v) * S
            return [(x, y), (x, h), (col, h)], 1
        if sign == NORTH:
            return [(x, y)], 0
        center = self.g.pos[n]
        if sign == SOUTH:
            return [(x, y), (x, GATE + 8 * S), (center + 18 * S, GATE + 8 * S)], 2
        return [(x, y), (center + sign[0] * 9 * S, y)], 1

    def route(self, i, a, b):
        left, front = self.arm(a, True)
        right, back = self.arm(b, False)
        y = (-200 - 5 * i) * S
        points = left + [(left[-1][0], y), (right[-1][0], y)] + right[::-1]
        back = len(points) - 2 - back
        assert front < back
        src, dst = self.port(a), self.port(b)
        frames = src[2]
        segments = list(itertools.pairwise(points))
        ds = [direction(x, y) for x, y in segments]
        assert ds[0] == axes(src[2])[0] and ds[-1] == axes(dst[2])[0]
        total = 0
        parts = []
        for j, (x, y) in enumerate(segments):
            free = length(x, y) - 256 * int(j != 0) - 256 * int(j + 1 < len(ds))
            assert free > 3 * S, (i, j, points)
            if j in (front, back):
                parts += (
                    [2 * S, "front", free - 2 * S - 512 * (R + 1)]
                    if j == front
                    else [free - 2 * S - 512 * (R + 1), "back", 2 * S]
                )
            else:
                parts.append(free)
            total += free
            if j + 1 == len(ds):
                break
            e, f = axes(frames)
            assert e == ds[j] and ds[j + 1] in (f, neg(f))
            goal = axes(dst[2])[1] if j + 2 == len(ds) else e
            assert goal in (e, neg(e))
            word = (ds[j + 1] == f, goal == e)
            end = corner(*word)
            frames = compose(frames, end[2])
            total += end[0] // 2
            parts.append(word)
        assert total < Q // (65536 * 10)
        phase = self.g.trunk[i]
        d1 = phase - src[0]
        d2 = dst[0] - phase - total
        assert min(d1, d2) > Q // 100000 and max(d1, d2) < 2 * Q, (
            i,
            a,
            b,
            src,
            dst,
            d1,
            d2,
        )
        z = src
        for op in parts:
            if op == "front":
                z = self.pocket(z, d1)
            elif op == "back":
                z = self.pocket(z, d2)
            else:
                z = self.add(z, op)
        assert z == dst, (i, a, b, z, dst)
