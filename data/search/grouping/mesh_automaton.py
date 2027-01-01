"""The mesh automaton: a batch table lookup by sorting, one step of a grouped cross rule.

A block is W columns wide and R slots high. A slot is a column of H cells that holds
one record, written in binary from the top: a tag T, a key K, an address A and a
value V. Slots in even rows belong to simulated cells, slots in odd rows to entries of
the transition table. Commands move down every column, one cell per step, and a cell
obeys the command that is passing over it, so row y runs the program y steps after
row 0. Every cell is simulated, with its real neighbours, on a torus of blocks.

usage: mesh_automaton.py q,k,s,R,bx,by[,seed] ...      (W = s*s, s divides R, R even, R/2*W >= q^5)
       mesh_automaton.py --negative                     (broken variants must fail)
"""
import sys
import time
import numpy as np

NOP, LDST, LDR, SHD, SHU, LATS, LATN, LOAD, CLRT, CLRK, UPD, RST, TAG, HCE, VCE = range(15)


def log2ceil(n):
    return max(1, (n - 1).bit_length())


class Layout:
    """All numbers of the construction, and the stationary layer of a block."""

    def __init__(self, q, k, s, R, f, H=None):
        assert q <= 2 ** k and R % s == 0 and R % 2 == 0
        self.q, self.k, self.s, self.R, self.W = q, k, s, R, s * s
        W = self.W
        assert W % 2 == 0 and R // 2 * W >= q ** 5
        self.tb = max(log2ceil(W), log2ceil(R))
        self.ab = log2ceil(R * W)
        self.kk = self.tb + 5 * k + self.ab           # rows that are compared
        need = self.kk + 5 * k
        self.H = H or need
        assert self.H >= need
        H = self.H
        self.Y = R * H
        x = np.arange(W)[None, :]
        y = np.arange(self.Y)[:, None]
        r, i = y // H, y % H
        self.x, self.r, self.i = (np.broadcast_to(a, (self.Y, W)) for a in (x, r, i))
        x, r, i = self.x, self.r, self.i
        tb, kk = self.tb, self.kk
        self.top = i == 0
        self.fT = i < tb
        self.fK = (i >= tb) & (i < tb + 5 * k)
        self.fA = (i >= tb + 5 * k) & (i < kk)
        self.fV = i >= kk
        j = i - tb
        self.seg = np.where(self.fK, j // k, 9)
        self.isQ = r % 2 == 0
        self.xodd, self.xfst, self.xlst = x % 2 == 1, x == 0, x == W - 1
        self.rodd, self.rfst, self.rlst = r % 2 == 1, r == 0, r == R - 1
        msb = lambda v, n, p: (v >> np.clip(n - 1 - p, 0, None)) & 1
        d1 = x // s * s + (x % s + r % s) % s
        d2 = (x // s + r % s) % s * s + x % s
        d3 = r // s * s + (r % s + x % s) % s
        self.tg = [np.where(self.fT, msb(d, tb, i), 0).astype(np.uint8) for d in (d1, d2, d3)]
        rank = r * W + np.where(r % 2 == 1, W - 1 - x, x)
        self.ad = np.where(self.fA, msb(rank, self.ab, i - tb - 5 * k), 0).astype(np.uint8)
        # table entries as in lean/Universal/MeshSim.lean (tkC, tvC); unused slots hold zeros
        idx = r // 2 * W + x
        used = ~self.isQ & (idx < q ** 5)
        dig = [idx // q ** g % q for g in range(5)]
        seg = np.clip(j, 0, None) // k
        bit = np.clip(j, 0, None) % k
        own = np.select([seg == g for g in range(5)], dig, 0)
        self.tk = np.where(self.fK & used, own >> bit & 1, 0).astype(np.uint8)
        val = f[tuple(dig)]
        jv = i - kk
        self.tv = np.where(self.fV & (jv < 5 * k) & used, val >> np.clip(jv, 0, None) % k & 1, 0).astype(np.uint8)

    # ---- the program -------------------------------------------------------
    def hsort(self, sn, orf=0):
        return [(HCE, j % 2, sn, orf) for j in range(self.W + 2)]

    def vsort(self, orf=0):
        H = self.H
        out = []
        for j in range(self.R + 2):
            out += [(LDR,)] + [(SHD,)] * H + [(SHU,)] * (2 * H) + [(VCE, j % 2, orf)]
        return out

    def fullsort(self):
        h, v = self.hsort, self.vsort
        out = v()
        out += [(TAG, 0)] + h(0) + [(CLRT,)] + v()
        out += [(TAG, 1)] + h(0) + [(CLRT,)] + v()
        out += h(0) + [(TAG, 2)] + v() + [(CLRT,)] + h(0)
        out += [(TAG, 1)] + h(0) + [(CLRT,)] + v()
        for _ in range(3):
            out += h(1) + v()
        return out + h(1)

    def program(self):
        H, Y = self.H, self.Y
        shifts = [(LDST,)] + [(SHD,)] * (2 * H) + [(SHU,)] * (4 * H)
        assert len(shifts) + 2 <= Y
        out = shifts + [(LATS,)]
        out += [(NOP,)] * (Y - len(out))
        out += shifts + [(LATN,), (LOAD,)]
        out += self.fullsort()
        out += self.hsort(1, 1) + self.vsort(1) + self.hsort(1, 1) + self.vsort(1)
        out += [(CLRK,)] + self.fullsort()
        out += [(LDR,)] * 2 + [(SHU,)] * (2 * (5 * self.k + self.ab)) + [(UPD,), (RST,)]
        return out


def simulate(L, C, program=None, trace=False):
    """Run one round on the configuration C, whose sides are multiples of W and R/2."""
    W, Y, H, k = L.W, L.Y, L.H, L.k
    n, m = C.shape
    assert m % W == 0 and n % (L.R // 2) == 0
    by, bx = n // (L.R // 2), m // W
    P = program or L.program()
    B = -(-len(P) // Y)
    P = P + [(NOP,)] * (B * Y - len(P))
    T = (B + 1) * Y
    tile = lambda a: np.tile(a, (by, bx))
    S = {a: tile(getattr(L, a)) for a in ('top', 'fT', 'fK', 'fA', 'fV', 'seg', 'isQ', 'xodd', 'xfst', 'xlst', 'rodd', 'rfst', 'rlst', 'ad', 'tk', 'tv')}
    tg = [tile(a) for a in L.tg]
    st0 = encode(L, C)
    st = st0.copy()
    z = lambda: np.zeros(st.shape, np.uint8)
    rec, D, E, U, lt, gt, ck = z(), z(), z(), z(), z(), z(), z()
    rows = by * Y
    # Streams are the same in every column. Track b holds command b*Y + ((-y) mod Y) at row y.
    idx = (-np.arange(rows)) % Y
    trk = np.array([[b * Y + idx[y] for y in range(rows)] for b in range(B)])
    mk = idx == 0
    p = np.zeros(rows, int)
    up, dn = (lambda a: np.roll(a, 1, 0)), (lambda a: np.roll(a, -1, 0))
    lf, rt = (lambda a: np.roll(a, 1, 1)), (lambda a: np.roll(a, -1, 1))
    for t in range(T):
        p = np.where(mk, (p + 1) % (B + 1), p)
        cur = [(NOP,) if p[y] == 0 else P[trk[p[y] - 1, y]] for y in range(rows)]
        groups = {}
        for y, c in enumerate(cur):
            if c[0] != NOP:
                groups.setdefault(c, []).append(y)
        new = {}
        uE, dU, ulg = up(E), dn(U), None
        for c, ys in groups.items():
            ys = np.array(ys)
            op = c[0]
            g = lambda a: a[ys]
            if op == LDST: new[c] = [('D', g(st)), ('U', g(st))]
            elif op == LDR: new[c] = [('D', g(rec)), ('U', g(rec))]
            elif op == SHD: new[c] = [('D', g(uE)), ('E', g(D))]
            elif op == SHU: new[c] = [('U', g(dU))]
            elif op == LATS: new[c] = [('rec', np.where(g(S['isQ']) & (g(S['seg']) == 4), g(U), g(rec)))]
            elif op == LATN: new[c] = [('rec', np.where(g(S['isQ']) & (g(S['seg']) == 3), g(D), g(rec)))]
            elif op == LOAD:
                seg, Q = g(S['seg']), g(S['isQ'])
                own = np.select([seg == 0, seg == 1, seg == 2], [g(st), g(lf(st)), g(rt(st))], g(rec))
                new[c] = [('rec', np.select([g(S['fT']), g(S['fK']), g(S['fA'])], [0 * seg, np.where(Q, own, g(S['tk'])), g(S['ad'])], g(S['tv'])).astype(np.uint8))]
            elif op == CLRT: new[c] = [('rec', np.where(g(S['fT']), 0, g(rec)).astype(np.uint8))]
            elif op == CLRK: new[c] = [('rec', np.where(g(S['fK']), 0, g(rec)).astype(np.uint8))]
            elif op == TAG: new[c] = [('rec', np.where(g(S['fT']), g(tg[c[1]]), g(rec)))]
            elif op == UPD: new[c] = [('st', np.where(g(S['isQ']) & g(S['fK']), g(U), g(st)))]
            elif op == RST: new[c] = [(a, np.zeros((len(ys), rec.shape[1]), np.uint8)) for a in ('rec', 'D', 'E', 'U', 'lt', 'gt', 'ck')]
            elif op in (HCE, VCE):
                mine = g(rec)
                if op == HCE:
                    e, sn, orf = c[1:]
                    left = (g(S['xodd']) == e) & ~g(S['xlst'])
                    right = (g(S['xodd']) != e) & ~g(S['xfst'])
                    oth = np.where(left, g(rt(rec)), g(lf(rec)))
                    act = left | right
                    first = left ^ (bool(sn) & g(S['rodd']))
                else:
                    e, orf = c[1:]
                    upper = (g(S['rodd']) == e) & ~g(S['rlst'])
                    lower = (g(S['rodd']) != e) & ~g(S['rfst'])
                    oth = np.where(upper, g(U), g(D))
                    act = upper | lower
                    first = upper
                a, b = np.where(first, mine, oth), np.where(first, oth, mine)
                top = g(S['top'])
                ult, ugt, uck = (np.where(top, d, g(up(v))) for v, d in ((lt, 0), (gt, 0), (ck, 1)))
                cmpd = ~g(S['fV'])
                und = (ult == 0) & (ugt == 0)
                nlt = np.where(und & cmpd & (a < b), 1, ult).astype(np.uint8)
                ngt = np.where(und & cmpd & (a > b), 1, ugt).astype(np.uint8)
                nck = np.where((g(S['fT']) | g(S['fK'])) & (a != b), 0, uck).astype(np.uint8)
                out = np.where(bool(orf) & g(S['fV']) & (nck == 1), a | b, np.where(ngt == 1, oth, mine))
                new[c] = [('rec', np.where(act, out, mine).astype(np.uint8)), ('lt', nlt), ('gt', ngt), ('ck', nck)]
        reg = dict(st=st, rec=rec, D=D, E=E, U=U, lt=lt, gt=gt, ck=ck)
        for c, ups in new.items():
            ys = np.array(groups[c])
            for name, v in ups:
                reg[name][ys] = v
        trk = np.roll(trk, 1, 1)
        mk = np.roll(mk, 1)
    F = L.f
    N = F[C, np.roll(C, 1, 1), np.roll(C, -1, 1), np.roll(C, 1, 0), np.roll(C, -1, 0)]
    okst = (st == encode(L, N)).all()
    clean = all((a == 0).all() for a in (rec, D, E, U, lt, gt, ck)) and (p == 0).all()
    streams = (trk == np.array([[b * Y + idx[y] for y in range(rows)] for b in range(B)])).all()
    return bool(okst), bool(clean), bool(streams), B, T


def encode(L, C):
    """State bits: five copies of the state of a simulated cell, in the key rows of its slot."""
    n, m = C.shape
    by, bx = n // (L.R // 2), m // L.W
    full = lambda a: np.tile(a, (by, bx))
    r = np.arange(by * L.Y)[:, None] // L.H
    i = np.arange(by * L.Y)[:, None] % L.H
    x = np.arange(m)[None, :]
    c = C[np.broadcast_to(r // 2, (len(r), m)), np.broadcast_to(x, (len(r), m))]
    j = i - L.tb
    return np.where(full(L.fK & L.isQ), c >> np.clip(j, 0, None) % L.k & 1, 0).astype(np.uint8)


def run(q, k, s, R, bx, by, seed=0, program=None):
    rng = np.random.default_rng(seed)
    f = rng.integers(0, q, (q,) * 5)
    L = Layout(q, k, s, R, f)
    L.f = f
    C = rng.integers(0, q, (by * R // 2, bx * L.W))
    if seed % 2:                                     # many equal keys
        C[:] = C[0, 0]
        C[rng.integers(0, C.shape[0]), rng.integers(0, C.shape[1])] = (C[0, 0] + 1) % q
    t0 = time.time()
    r = simulate(L, C, program(L) if program else None)
    print(f"q={q} k={k} s={s} W={L.W} R={R} slot={L.H} block {L.W}x{L.Y} torus {bx}x{by} seed {seed}: "
          f"successor {r[0]}, registers clear {r[1]}, streams restored {r[2]}; {r[3]} tracks, {r[4]} steps, {time.time()-t0:.0f} s", flush=True)
    return all(r[:3])


if __name__ == "__main__":
    args = sys.argv[1:] or ["2,1,4,8,2,2,0", "2,1,4,8,1,2,1", "2,1,4,12,2,2,2"]
    if args[0] == "--negative":
        def nofinal(L):      # leave out the exchange of state bits with the block above
            P = L.program()
            return [(NOP,) if c[0] == LATN else c for c in P]
        def noflood(L):
            P = L.program()
            return [tuple(list(c[:-1]) + [0]) if c[0] in (HCE, VCE) else c for c in P]
        bad = [run(2, 1, 4, 8, 2, 2, 0, p) for p in (nofinal, noflood)]
        print("both broken programs fail:", not any(bad))
        sys.exit(any(bad))
    good = [run(*map(int, a.split(','))) for a in args]
    sys.exit(not all(good))
