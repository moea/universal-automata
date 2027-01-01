"""Repeat the proofs of Lemmas 3.17 and 3.18(i) by congruence closure, for small m and Rg.

Two members psi, psi' of the family that differ in one table entry are given
hypothetical simulations by one unknown automaton F, with the same slowdown g and
shift d. Nothing is known about F or about the encodings: the symbol in cell p of a
quadrant with contents X is an unknown term (member, X, p). Of each quadrant the
program keeps the w x w cells nearest to the corner. It knows only
  * locality: if two encoded configurations agree, term by term, on the window
    p + kd + [-k nu, k nu]^2, nu = Rg, then after k rounds they agree in cell p;
  * the seeds: the encodings of the key configurations agree in both members
    within distance rho of the corner.
It closes the terms under these rules. The argument is right if the encodings of
SE(u) and SE(u') in ONE member become equal in every cell, which contradicts
injectivity. For shifts out of range this must happen without seeds.

usage: uv run --no-project --with numpy python -B deduction.py
"""
import itertools

import numpy as np

from family import I1, J2, NE, SE, SW, dot, join, keys, rule, run, table

NX = NY = 3                          # the part of a quadrant that can hold nonblank states
BLANK = frozenset()
K = (1, 2, 3)


def rects(c):
    """The contents of the four quadrants, each in its own coordinates."""
    out = {}
    for X, Y in itertools.product((-1, 0), repeat=2):
        out[X, Y] = frozenset(((x - X * NX, y - Y * NY), z) for (x, y), z in c.items()
                              if x // NX == X and y // NY == Y)
    assert sum(map(len, out.values())) == len(c), "pattern is too wide"
    return out


def configurations(m, entry, movers=True, from_west=True):
    V = range(m)
    cs = [{}]
    for v in V:
        for pull in (0, 1):
            cs += [SE(v, pull), join(SE(v, pull), dot(0, -1, I1))]
            if from_west:
                cs += [join(SE(v, pull), dot(-1, 0, I1))]
        for u in V:
            cs += [NE(v, u), SW(v, u)]
            for r in (NE(v, u), SW(v, u)):
                cs += [join(r, dot(*p, I1)) for p in [(-1, -1), (0, 0)]]
                cs += [join(r, dot(1, 0, I1), dot(0, 1, I1))]
            if movers:
                cs += [join(NE(v, u), dot(-1, -2, J2)), join(SW(v, u), dot(-2, -1, J2))]
    if entry:
        o, w, e, n, s = entry
        cs.append(join(SE(o, 1), NE(n, e), SW(w, s)))
    return cs


def seeds():
    """The quadrants of the key configurations without i2, which alone are used here."""
    return {(pos, r) for c in keys()[:4] for pos, r in rects(c).items()}


class Closure:
    def __init__(self, m, tables, nu, d, w, rho, cs, use_seeds=True):
        self.w, self.d, self.nu = w, d, nu
        self.ids = {}                # (member, pattern) -> index of a w x w array of terms
        f = [rule(m, t) for t in tables]
        self.pad = 3 * nu + 3 * max(map(abs, d))
        self.items = [(k, self.grid(a, rects(c)), self.grid(a, rects(run(f[a], c, k))))
                      for a in range(len(tables)) for c in cs for k in K]
        self.label = np.arange(len(self.ids) * w * w)
        if use_seeds and len(tables) == 2:
            s, t = [], []
            for (X, Y), r in seeds():
                for i, j in itertools.product(range(rho), repeat=2):
                    p = (i if X == 0 else w - 1 - i, j if Y == 0 else w - 1 - j)
                    s.append(self.term(0, r, p))
                    t.append(self.term(1, r, p))
            self.merge(np.array(s), np.array(t))
        rng = np.random.default_rng(1)
        self.weights = {k: rng.integers(1, 2**63, size=(2 * k * nu + 1,) * 2, dtype=np.uint64) | np.uint64(1)
                        for k in K}
        self.noise = rng.integers(0, 2**63, size=len(self.label), dtype=np.uint64)

    def index(self, a, r):
        return self.ids.setdefault((a, r), len(self.ids))

    def term(self, a, r, p):
        return self.index(a, r) * self.w**2 + p[0] * self.w + p[1]

    def grid(self, a, rs):
        w = self.w
        span = np.arange(-w - self.pad, w + self.pad)
        x, y = np.meshgrid(span, span, indexing="ij")
        which = np.full(x.shape, self.index(a, BLANK))
        for (X, Y), r in rs.items():
            which[(x // w == X) & (y // w == Y)] = self.index(a, r)
        return which * w * w + (x % w) * w + y % w

    def merge(self, s, t):
        """Union of the classes of s[i] and t[i], by relabelling with minima."""
        before = self.label.copy()
        n = len(self.label)
        s, t = self.label[s], self.label[t]
        root = np.arange(n)
        while True:
            lo = np.minimum(root[s], root[t])
            new = root.copy()
            np.minimum.at(new, root[s], lo)
            np.minimum.at(new, root[t], lo)
            new = new[new]
            if (new == root).all():
                break
            root = new
        while (root[root] != root).any():
            root = root[root]
        self.label = root[self.label]
        return (self.label != before).any()

    def close(self):
        w, (dx, dy), pad = self.w, self.d, self.pad
        while True:
            s, t = [], []
            value = self.noise[self.label]
            for k in K:
                r = k * self.nu
                befores = [(b, a) for kk, b, a in self.items if kk == k]
                sig = np.zeros((len(befores), 2 * w, 2 * w), dtype=np.uint64)
                stack = np.stack([value[b] for b, _ in befores])
                for i in range(-r, r + 1):
                    for j in range(-r, r + 1):
                        x0, y0 = pad + k * dx + i, pad + k * dy + j
                        sig += self.weights[k][i + r, j + r] * stack[:, x0:x0 + 2 * w, y0:y0 + 2 * w]
                after = np.stack([a[pad:pad + 2 * w, pad:pad + 2 * w] for _, a in befores])
                order = np.argsort(sig, axis=0, kind="stable")
                ss = np.take_along_axis(sig, order, 0)
                aa = np.take_along_axis(after, order, 0)
                same = ss[1:] == ss[:-1]
                s.append(aa[1:][same])
                t.append(aa[:-1][same])
            if not self.merge(np.concatenate(s), np.concatenate(t)):
                return self

    def distinct(self, r1, r2, a=0):
        """Cells in which the two blocks are not forced to be equal."""
        u = self.label[np.arange(self.w**2) + self.index(a, r1) * self.w**2]
        v = self.label[np.arange(self.w**2) + self.index(a, r2) * self.w**2]
        return [divmod(int(i), self.w) for i in np.nonzero(u != v)[0]]


def corner(v):
    return rects(SE(v))[0, 0]


def shifts(m, nu, w):
    """One member, no seeds: which shifts are possible, and where the codes differ."""
    cs = configurations(m, None)
    good = []
    for d in itertools.product(range(-nu - 1, nu + 2), repeat=2):
        cl = Closure(m, [table(m, 5)], nu, d, w, 0, cs, False).close()
        se = cl.distinct(corner(0), corner(m - 1))
        ne = [cl.distinct(rects(NE(0, 0))[0, -1], rects(NE(*v))[0, -1]) for v in ((m - 1, 0), (0, m - 1))]
        sw = [cl.distinct(rects(SW(0, 0))[-1, 0], rects(SW(*v))[-1, 0]) for v in ((m - 1, 0), (0, m - 1))]
        possible = all([se, *ne, *sw])
        assert possible == (max(map(abs, d)) <= nu - 1), (d, se, ne, sw)
        if possible:
            good.append(d)
            assert all(max(p) < 2 * nu for p in se)
            assert all(x < 6 * nu and w - y <= 2 * nu for c in ne for x, y in c)
            assert all(y < 6 * nu and w - x <= 2 * nu for c in sw for x, y in c)
    print(f"m={m} Rg={nu} w={w}: shifts not excluded: {good}; all differences in the stated regions")
    return good


def verdict(m, nu, d, w, rho, same=False, use_seeds=True, entry=None, value=None, **kw):
    entry = entry or (m - 1,) * 5
    psi = table(m, 5)
    if value is not None:
        psi[entry] = value
    psi2 = dict(psi)
    if not same:
        psi2[entry] = (psi[entry] + 1) % m
    cl = Closure(m, [psi, psi2], nu, d, w, rho, configurations(m, entry, **kw), use_seeds).close()
    return not cl.distinct(corner(psi[entry]), corner((psi[entry] + 1) % m))


def threshold(m, nu, d, w, **kw):
    """Least side rho of the seed corners for which the contradiction is derived."""
    for rho in range(1, w + 1):
        if verdict(m, nu, d, w, rho, **kw):
            return rho
    return None


if __name__ == "__main__":
    shifts(2, 1, 9)
    good = shifts(2, 2, 14)
    for m in (2, 3, 4):
        w = 14
        one = dict(entry=(0,) + (m - 1,) * 4, value=0)
        assert verdict(m, 1, (0, 0), w, 8)
        assert verdict(m, 1, (0, 0), w, 8, **one)
        assert not verdict(m, 1, (0, 0), w, 8, same=True)
        assert not verdict(m, 1, (0, 0), w, 8, use_seeds=False)
        print(f"m={m} Rg=1 w={w}: contradiction with rho=8; none for equal members or without seeds;"
              f" least rho {threshold(m, 1, (0, 0), w)},"
              f" without movers {threshold(m, 1, (0, 0), w, movers=False)},"
              f" without any change from the west {threshold(m, 1, (0, 0), w, movers=False, from_west=False, **one)}",
              flush=True)
        # A mover next to SW(w,s) also puts i1 into the north-east rectangle, so removing only the
        # counter west of the corner cell would still leave an indirect control from the west.
    for d in good:
        assert verdict(2, 2, d, 17, 16)
        assert not verdict(2, 2, d, 17, 16, same=True)
    print(f"m=2 Rg=2 w=17 rho=16: contradiction for all {len(good)} shifts, none for equal members")
    for e in itertools.product(range(2), repeat=5):
        assert verdict(2, 1, (0, 0), 10, 8, entry=e), e
    print("m=2 Rg=1 w=10 rho=8: contradiction for each of the 32 entries")
