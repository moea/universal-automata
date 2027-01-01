"""The conveyor automaton of Lemma G.10 of the supplement, as formalised in Lean.

Mirrors lean/Universal/Conveyor.lean (states, `rowStep`, `rule`) and
lean/Universal/ConveyorTable.lean (`recCmd`, `tprog`, `block`). A target symbol is
written in k bits, one above the other. A stream of commands moves east through every
row. The test is the statement of `CA.Conveyor.conveyor_runs`: starting from the code
of a target configuration, after 3W ticks the configuration is the code of its
successor, in every field of every cell.

usage:  stream_conveyor.py q,k,extra,rows,blocks ...   (W = q^5 (3k+2) + 1 + extra,
                                                       rounded up to a multiple of k;
                                                       default 2,1,0,5,2 3,2,0,3,1)
        stream_conveyor.py --negative
"""
import sys
import numpy as np

IDLE, MARK, LOAD, CMP, INJ, LATCH = range(6)


def build(q, k, f):
    """The command alphabet in use and the program of the table f (`tprog`)."""
    ids = {}
    kinds, cb, wb, eb, sb, ib = [], [], [], [], [], []

    def cid(kind, c=0, w=0, e=0, s=0, i=0):
        key = (kind, c, w, e, s, i)
        if key not in ids:
            ids[key] = len(kinds)
            for lst, v in zip((kinds, cb, wb, eb, sb, ib), key):
                lst.append(v)
        return ids[key]

    cid(IDLE)
    cid(MARK)
    bit = lambda v, r: (v >> r) & 1
    prog = []
    for a in range(q ** 5):
        o, w, e, n, s = a % q, a // q % q, a // q ** 2 % q, a // q ** 3 % q, a // q ** 4 % q
        v = f[o, w, e, n, s]
        prog.append(cid(LOAD))
        for j in range(2 * k):                       # `cmpCmd`
            c = bit(o, k - 1 - j) if j < k else bit(n, 2 * k - 1 - j)
            ww = 1 + bit(w, k - 1 - j) if j < k else 0
            ee = 1 + bit(e, k - 1 - j) if j < k else 0
            ss = 1 + bit(s, j - 1) if 1 <= j <= k else 0
            prog.append(cid(CMP, c, ww, ee, ss))
        for i in range(k):
            prog.append(cid(INJ, i=bit(v, i)))
        prog.append(cid(LATCH))
    return prog, [np.array(z) for z in (kinds, cb, wb, eb, sb, ib)]


def init(conf, k, W, stream):
    """`host`: the conveyor at rest on a target configuration (rows beta, columns x)."""
    mrows, cols = conf.shape
    H = k * mrows
    r = np.arange(H) % k
    beta = np.arange(H) // k
    st = {'bot': np.repeat((r == k - 1)[:, None], cols, axis=1),
          'cur': ((conf[beta, :] >> r[:, None]) & 1).astype(bool)}
    for name in ('nxt', 'D', 'DW', 'DE', 'U', 'm'):
        st[name] = np.zeros((H, cols), bool)
    st['p'] = np.zeros((H, cols), np.int8)
    st['R'] = np.zeros((H, cols), np.int8)           # 0 none, 1 some false, 2 some true
    st['cmd'] = np.repeat(np.array([stream[x % W] for x in range(cols)])[None, :], H, axis=0)
    return st


def step(st, tab):
    """`rule`, on a torus."""
    kinds, cb, wb, eb, sb, ib = tab
    N = lambda X: np.roll(X, 1, axis=0)
    S = lambda X: np.roll(X, -1, axis=0)
    Wn = lambda X: np.roll(X, 1, axis=1)
    E = lambda X: np.roll(X, -1, axis=1)
    cmd, p = st['cmd'], st['p']
    kind = kinds[cmd]
    run = p == 1
    mark = kind == MARK
    commit = mark & (p == 2)
    load, cmp_, inj, latch = (run & (kind == z) for z in (LOAD, CMP, INJ, LATCH))
    D, DW, DE, U, m, R, cur, nxt, bot = (st[x] for x in ('D', 'DW', 'DE', 'U', 'm', 'R', 'cur', 'nxt', 'bot'))
    c = cb[cmd].astype(bool)
    w, e, s, i = wb[cmd], eb[cmd], sb[cmd], ib[cmd]
    ok = (D == c) & ((w == 0) | (DW == (w == 2))) & ((e == 0) | (DE == (e == 2))) & ((s == 0) | (U == (s == 2)))
    return {
        'bot': bot,
        'p': np.where(mark, (p + 1) % 3, p).astype(np.int8),
        'cur': np.where(commit, nxt, cur),
        'D': np.where(load, cur, np.where(cmp_, N(D), False)),
        'DW': np.where(load, Wn(cur), np.where(cmp_, N(DW), False)),
        'DE': np.where(load, E(cur), np.where(cmp_, N(DE), False)),
        'U': np.where(load, cur, np.where(cmp_, S(U), False)),
        'm': np.where(load, True, np.where(cmp_, m & ok, np.where(inj, m, False))),
        'R': np.where(inj, np.where(bot, np.where(m, 1 + i, 0), S(R)), 0).astype(np.int8),
        'nxt': np.where(commit, False, np.where(latch & (R > 0), R == 2, nxt)),
        'cmd': Wn(cmd),
    }


def run(q, k, W, rows, blocks, seed, rounds=1, quiet=False, last=False):
    rng = np.random.default_rng(seed)
    f = rng.integers(0, q, size=(q,) * 5)
    if last:
        f[(q - 1,) * 5] = q - 1
    prog, tab = build(q, k, f)
    P = len(prog)
    stream = [1] + [0] * (W - 1)                     # `strm`: the mark at position 0
    for sidx, c in enumerate(prog):
        pos = W - 1 - sidx
        if pos >= 1:
            stream[pos] = c                          # cut off if W is too small
    conf = rng.integers(0, q, size=(rows, W * blocks))
    if last:
        conf[:] = q - 1
    st = init(conf, k, W, stream)
    for rnd in range(rounds):
        for _ in range(3 * W):
            st = step(st, tab)
        new = f[conf, np.roll(conf, 1, axis=1), np.roll(conf, -1, axis=1),
                np.roll(conf, 1, axis=0), np.roll(conf, -1, axis=0)]
        want = init(new, k, W, stream)
        bad = [name for name in st if not np.array_equal(st[name], want[name])]
        if bad:
            if not quiet:
                print(f"q={q} k={k} W={W}: round {rnd}: MISMATCH in {bad}")
            return False
        conf = new
    if not quiet:
        print(f"q={q} k={k} W={W} program={P} target rows={rows} blocks={blocks} "
              f"rounds={rounds}: exact reset OK ({len(tab[0])} commands in use)")
    return True


if __name__ == "__main__":
    args = sys.argv[1:] or ["2,1,0,5,2", "3,2,0,3,1"]
    if args and args[0] == "--negative":
        q, k = 2, 1
        P = q ** 5 * (3 * k + 2)
        ok = run(q, k, P, 6, 2, 1, quiet=True, last=True)
        print("W = q^5(3k+2), one cell too short (the last latch is cut off):",
              "fails as it must" if not ok else "UNEXPECTEDLY PASSES")
        ok2 = run(q, k, P + 1, 6, 2, 1, quiet=True, last=True)
        print("W = q^5(3k+2) + 1:", "passes" if ok2 else "FAILS")
        sys.exit(0 if (not ok and ok2) else 1)
    good = True
    for a in args:
        q, k, extra, rows, blocks = map(int, a.split(","))
        assert q <= 2 ** k
        W = q ** 5 * (3 * k + 2) + 1 + extra
        if W % k:
            W += k - W % k
        good &= run(q, k, W, rows, blocks, seed=q * 100 + k, rounds=2)
    sys.exit(0 if good else 1)
