"""The rules that display their own tables at a corner (Section 3.4 of the article),
and the facts about their dynamics that the proofs use. Here m is the number of values.

usage: python3 -B family.py            every fact, for m = 2 and 3 and several tables
       python3 -B family.py --negative  each fact must fail for some damaged rule
"""
import itertools
import random
import sys

B = ("blank",)
I1, I2, J1, J2 = ("i1",), ("i2",), ("j1",), ("j2",)
N1, N2, W1, W2 = ("N1",), ("N2",), ("W1",), ("W2",)


def val(v):
    return ("val", v)


def act(v):
    return ("act", v)


def states(m):
    return [B, I1, I2, J1, J2, N1, N2, W1, W2] + [val(v) for v in range(m)] + [act(v) for v in range(m)]


def rule(m, psi, damage=None):
    """Local rule (centre, west, east, north, south). `damage` removes one clause."""
    on = lambda clause: clause != damage
    isv = lambda z: z[0] == "val"
    isa = lambda z: z[0] == "act"

    def f(o, w, e, n, s):
        if isv(o):
            if on("table") and isv(w) and isv(n) and isa(e) and isa(s):
                return val(psi[o[1], w[1], e[1], n[1], s[1]])
            if on("increment") and I1 in (w, e, n, s):
                return val(min(o[1] + 1, m - 1))
            return o
        if o == N2:
            return N1 if on("N2") and isv(n) else o
        if o == N1:
            return act(n[1]) if on("N1") and isv(n) else o
        if o == W2:
            return W1 if on("W2") and isv(w) else o
        if o == W1:
            return act(w[1]) if on("W1") and isv(w) else o
        if o == I2:
            return I1 if on("i2") else B
        if o == B:
            if on("j2") and J2 in (w, n):
                return J1
            if on("j1") and J1 in (w, n):
                return I1
            return B
        return B if on("fade") else o        # i1, j1, j2 and active states
    return f


# A pattern is a dictionary from cells to nonblank states. The corner at which four
# blocks meet is the top left corner of the cell (0, 0), and y increases southwards.
def SE(v, pull=0):
    r = {(0, 0): val(v)}
    if pull:
        r[1, 0], r[0, 1] = (N1, W1) if pull == 1 else (N2, W2)
    return r


def NE(n, e):
    return {(0, -1): val(n), (1, -1): val(e)}


def SW(w, s):
    return {(-1, 0): val(w), (-1, 1): val(s)}


def dot(x, y, z):
    return {(x, y): z}


def quadrant(x, y):
    return ("N" if y < 0 else "S") + ("W" if x < 0 else "E")


def keys():
    """The six configurations whose encodings are recorded."""
    return [{}, join(SE(0), NE(0, 0), SW(0, 0), dot(-1, -1, I1)),
            join(SE(0, 1), dot(0, -1, I1)), join(dot(1, 0, I1), dot(0, 1, I1)),
            join(SE(0, 2), dot(0, -1, I2), dot(-1, -1, I2)), join(dot(1, 0, I2), dot(0, 1, I2))]


def step(f, c):
    near = {(x + a, y + b) for (x, y) in c for a, b in ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1))}
    g = lambda x, y: c.get((x, y), B)
    out = {}
    for x, y in near:
        z = f(g(x, y), g(x - 1, y), g(x + 1, y), g(x, y - 1), g(x, y + 1))
        if z != B:
            out[x, y] = z
    return out


def run(f, c, t):
    for _ in range(t):
        c = step(f, c)
    return c


def join(*parts):
    c = {}
    for p in parts:
        assert not set(p) & set(c)
        c.update(p)
    return c


def facts(m, psi, damage=None, powers=(1, 2, 3, 4, 7)):
    """Yield (name, truth) for every fact used in the proofs. T is the number of
    steps of the simulated rule in one round of the simulator. The letters are those
    of the list in the article, and e stands for the steps added before (a) to (e)."""
    f = rule(m, psi, damage)
    V = range(m)
    S = states(m)
    yield "blank is quiescent", f(B, B, B, B, B) == B
    # the patterns do not change by themselves
    for v in V:
        for r in [SE(v), SE(v, 1), SE(v, 2)]:
            yield "rest SE", step(f, r) == r
        for u in V:
            yield "rest NE", step(f, NE(v, u)) == NE(v, u)
            yield "rest SW", step(f, SW(v, u)) == SW(v, u)
    for T in powers:
        k3 = -(-3 // T)          # rounds that contain at least three steps
        k2 = -(-2 // T)
        up = lambda v: v + 1
        for v in range(m - 1):
            # one value raised by a counter in either adjacent quadrant
            for pull in (0, 1, 2):
                for side in [(0, -1), (-1, 0)]:
                    c = run(f, join(SE(v, pull), dot(*side, I1)), T)
                    yield f"a{pull} {quadrant(*side)}", c == SE(v + 1, pull)
            for u in V:
                for side in [(-1, -1), (0, 0)]:
                    c = run(f, join(NE(v, u), dot(*side, I1)), T)
                    yield f"b n {quadrant(*side)}", c == NE(v + 1, u)
                    c = run(f, join(SW(v, u), dot(*side, I1)), T)
                    yield f"d w {quadrant(*side)}", c == SW(v + 1, u)
                both = join(dot(1, 0, I1), dot(0, 1, I1))
                yield "c e SE", run(f, join(NE(u, v), both), T) == NE(u, v + 1)
                yield "d s SE", run(f, join(SW(u, v), both), T) == SW(u, v + 1)
                # the far value raised from the third side by a mover
                c = run(f, join(NE(u, v), dot(-1, -2, J2)), k3 * T)
                yield "c e NW", c == NE(u, v + 1)
                c = run(f, join(SW(u, v), dot(-2, -1, J2)), k3 * T)
                yield "d s NW", c == SW(u, v + 1)
        # the table is read in two steps
        for o, w, e, n, s in itertools.product(V, repeat=5):
            c = run(f, join(SE(o, 1), NE(n, e), SW(w, s)), k2 * T)
            yield "e table", c == join(SE(psi[o, w, e, n, s]), NE(n, e), SW(w, s))
    # one more step before each of these
    for v, u in itertools.product(V, repeat=2):
        for r, sides in [*((SE(v, a), [(0, -1)]) for a in (0, 1, 2)),
                         (NE(v, u), [(-1, -1)]), (NE(u, v), [(1, 0), (0, 1)]),
                         (SW(v, u), [(-1, -1)]), (SW(u, v), [(1, 0), (0, 1)])]:
            before, after = (join(r, *(dot(*p, z) for p in sides)) for z in (I2, I1))
            yield "first", step(f, before) == after
    for o, w, e, n, s in itertools.product(V, repeat=5):
        rest = join(NE(n, e), SW(w, s))
        yield "wait", step(f, join(SE(o, 2), rest)) == join(SE(o, 1), rest)
    # the rule is total and closed
    if m == 2:
        yield "closed", all(f(*a) in S for a in itertools.product(S, repeat=5))


def table(m, seed):
    rng = random.Random(seed)
    return {a: rng.randrange(m) for a in itertools.product(range(m), repeat=5)}


CLAUSES = ["table", "increment", "N1", "N2", "W1", "W2", "i2", "j1", "j2", "fade"]

if __name__ == "__main__":
    if "--negative" in sys.argv:
        for d in CLAUSES:
            bad = sorted({name for name, ok in facts(2, table(2, 1), d) if not ok})
            print(f"without {d:9s}: {len(bad)} facts fail, e.g. {bad[:3]}")
            assert bad, d
    else:
        for m in (2, 3):
            for seed in range(3):
                n = 0
                for name, ok in facts(m, table(m, seed)):
                    assert ok, (m, seed, name)
                    n += 1
                print(f"m={m} seed={seed}: {n} facts hold, {len(states(m))} states")
