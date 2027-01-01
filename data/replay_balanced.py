"""Replay the balanced layout in papers/intrinsic/balanced.tex on a 3×3 torus.

Use one rule per alphabet. Try every central cross for q=2 and q=3, and
optionally a sample for q=11. Check both outputs at every operation after
one round in all nine blocks. Each bit of a Python integer is one trial.

With --every-step also compare all bits at every step of a round with the
invariant printed in the proof of Lemma 5.1, for random configurations.
"""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import defaultdict
from itertools import product
from math import isqrt
from random import Random


OPERATIONS = {
    "turnV": lambda u, v: (v, 0),
    "turnH": lambda u, v: (0, u),
    "forkV": lambda u, v: (v, v),
    "forkH": lambda u, v: (u, u),
    "stop": lambda u, v: (u, 0),
    "join": lambda u, v: (0, u | v),
    "veto": lambda u, v: (u & ~v, v),
}


def layout(q, f, m=None):
    """Transcribe the non-crossing operations of a single square.

    The article fixes m. Any other 1 <= m <= q gives a correct, larger layout.
    """
    k = (q - 1).bit_length()
    C = 2*k + 1
    m = m or min(q, isqrt(q*C) + 1)
    ell = (q + m - 1) // m
    M = max(q*q*m, q*q*ell*C)
    h = 2 + 16*q + 4*M
    L = 2*h
    Q = range(q)
    W = [2 + 2*z for z in Q]
    Z = [4*q - 1 - 2*z for z in Q]
    O = [4*q + 2*z for z in Q]
    R = [4*q + 1 + 2*c for c in range(C)]
    P = [8*q + 2 + 2*z for z in Q]
    J = [8*q + 1 + 2*z for z in Q]
    D = [10*q + 2 + 2*z for z in Q]
    T = [14*q + 2*M + 1 - 2*r for r in range(q*q*m)]
    N = [12*q + 2 + 2*z for z in Q]
    E = [h + 2*q - 1 - 2*z for z in Q]
    S = [h + 4*q - 1 - 2*z for z in Q]
    gates = defaultdict(dict)

    def row(y, *ops):
        for x, op in ops:
            if not (0 <= x < L and 0 <= y < L) or x in gates[y]:
                raise ValueError(f"Invalid placement at {(x, y)}")
            gates[y][x] = OPERATIONS[op]

    def rail(c, z):
        return c == 2*k or ((z >> (c//2)) & 1) == c % 2

    for z in Q:
        row(2 + 2*z, (Z[z], "turnV"), (O[z], "forkH"), (P[z], "turnH"))
        row(h + 2 + 2*z, (W[z], "turnH"), (Z[z], "forkV"),
            (D[z], "forkH"), (S[z], "forkH"))
        row(h + 2*q + 3 + 2*z, (R[2*k], "forkV"), (Z[z], "join"),
            *((R[c], "veto") for c in range(C) if not rail(c, z)))
        row(L - 6*q - 1 - 2*z, (E[z], "turnH"), (D[z], "forkV"))
        row(L - 6*q + 2*z, (D[z], "turnV"), (N[z], "turnH"))
        row(L - 4*q - 1 - 2*z, (P[z], "turnV"), (J[z], "turnH"))
    row(h + 2*q + 2, *((x, "stop") for x in R))
    row(h + 6*q + 2, *((x, "stop") for x in T + E + J))
    row(L - 10*q, *((x, "stop") for x in W + O + N))

    # Product varies w fastest in A and e fastest in B.
    trials = list(product(range(m), Q, Q))
    for r, (a, n, w) in enumerate(trials):
        row(h + 6*q + 2*M + 2 + 2*r, (W[w], "forkV"), (T[r], "turnH"),
            *((O[z], "veto") for z in Q if z // ell != a),
            *((N[z], "veto") for z in Q if z != n))
    for j, (c, b, s, e) in enumerate(product(range(C), range(ell), Q, Q)):
        row(h + 6*q + 3 + 2*j, (S[s], "forkV"), (R[c], "join"),
            *((E[z], "veto") for z in Q if z != e),
            *((T[r], "veto") for r, (a, n, w) in enumerate(trials)
              if not rail(c, f((ell*a + b) % q, w, e, n, s))),
            *((J[z], "veto") for z in Q if z % ell != b))
    return L, gates


def simulate(L, gates, initial):
    """Skip crossings, which pass both inputs independently even on collision."""
    rows = {y: sorted(row) for y, row in gates.items()}
    columns = defaultdict(list)
    for y in sorted(rows):
        for x in rows[y]:
            columns[x].append(y)
    arrivals = [{} for _ in range(2*L + 1)]
    final = {}

    def send(t, x, y, axis, mask):
        # A pulse goes straight to the next listed gate, possibly in a neighbour.
        pos, lane = (x, y) if axis == 0 else (y, x)
        stops = (rows if axis == 0 else columns)[lane % L]
        i = pos % L
        if lane % 2:
            j = bisect_left(stops, i) - 1
            step = stops[j] - i if j >= 0 else stops[-1] - i - L
        else:
            j = bisect_right(stops, i)
            step = stops[j] - i if j < len(stops) else stops[0] - i + L
        due = t + abs(step)
        if due > 2*L:
            # At reset this pulse would still be at a crossing, outside storage.
            raise AssertionError(f"Pulse in transit from {(x, y)} at tick {t}")
        end = (pos + step) % (3*L)
        site = (end, y) if axis == 0 else (x, end)
        # Each input has a unique predecessor. Combine simultaneous H and V.
        arrivals[due].setdefault(site, [0, 0])[axis] = mask

    for (x, y), mask in initial.items():
        send(0, x, y, 0, mask)
        send(0, x, y, 1, mask)
    for t, batch in enumerate(arrivals):
        for (x, y), (u, v) in batch.items():
            u, v = gates[y % L][x % L](u, v)
            if t == 2*L:
                if u or v:
                    final[x, y] = u, v
            else:
                if u:
                    send(t, x, y, 0, u)
                if v:
                    send(t, x, y, 1, v)
        batch.clear()
    return final


def replay(q, f, crosses):
    L, gates = layout(q, f)
    offsets = [(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1)]
    grid = list(product(range(3), repeat=2))
    initial, expected = defaultdict(int), defaultdict(int)

    def storage(x, y, z):
        return x*L + 4*q - 1 - 2*z, y*L + L//2 + 2 + 2*z

    crosses = list(crosses)
    for i, values in enumerate(crosses):
        board = {(x, y): (i + x + 2*y) % q for x, y in grid}
        board.update({(1+a, 1+b): z for (a, b), z in zip(offsets, values)})
        for x, y in grid:
            result = f(*(board[(x+a) % 3, (y+b) % 3] for a, b in offsets))
            initial[storage(x, y, board[x, y])] |= 1 << i
            expected[storage(x, y, result)] |= 1 << i
    actual = simulate(L, gates, initial)
    for site in actual.keys() | expected.keys():
        u, v = actual.get(site, (0, 0))
        wanted = expected.get(site, 0)
        error = (u ^ wanted) | (v ^ wanted)
        if error:
            cross = crosses[error.bit_length() - 1]
            raise AssertionError(f"Incorrect reset at {site} for q={q}, central cross {cross}")
    print(f"q={q}, {len(crosses)} central crosses, {2*L} ticks, all nine blocks reset correctly")


def predicted(q, f, m, cross, t):
    """The bits of one square at step t, as listed in the proof of Lemma 5.1.

    A bit is (x, y, axis) with axis 0 for the horizontal and 1 for the
    vertical output of the intersection (x, y).
    """
    o, w, e, n, s = cross
    z = f(*cross)
    k = (q - 1).bit_length()
    K = 2*k + 1
    ell = (q + m - 1)//m
    M = max(q*q*m, q*q*ell*K)
    h = 2 + 16*q + 4*M
    L, sigma = 2*h, h + 4*q + 1
    St, Ce, Pa = 4*q - 1 - 2*o, 4*q + 2*o, 8*q + 2 + 2*o
    Re, Di = 8*q + 1 + 2*o, 10*q + 2 + 2*o
    We, No, Ea, So = 2 + 2*w, 12*q + 2 + 2*n, h + 2*q - 1 - 2*e, h + 4*q - 1 - 2*s
    rail = lambda c: 4*q + 1 + 2*c
    turned = lambda r: 14*q + 2*M + 1 - 2*r
    own, store = lambda i: 2 + 2*i, lambda i: h + 2 + 2*i
    west, south = lambda i: L - 6*q - 1 - 2*i, lambda i: L - 6*q + 2*i
    back, decode = L - 4*q - 1 - 2*o, lambda i: h + 2*q + 3 + 2*i
    clear_rails, clear2, clear1 = h + 2*q + 2, h + 6*q + 2, L - 10*q
    row1, row2 = lambda r: h + 6*q + 2*M + 2 + 2*r, lambda j: h + 6*q + 3 + 2*j
    rho = lambda c, v: c == 2*k or (v >> (c//2)) & 1 == c % 2
    bits = set()

    def along(axis, line, first, last, wave, sign, passes=lambda p: True):
        """A pulse on the wave t + sign*(x+y) = wave, with first <= p <= last."""
        p = sign*(wave - t) - line
        if first <= p <= last and passes(p):
            bits.add((p, line, 0) if axis == 0 else (line, p, 1))

    first, second = L - sigma, 2*L + sigma
    along(1, St, own(o) + 1, store(o), sigma, 1)
    along(0, store(o), St, L - 1, -sigma, -1)
    along(1, Di, store(o), south(o) - 1, -sigma, -1)
    along(0, south(o), Di, 12*q + 1 + 2*o, -sigma, -1)
    along(1, 12*q + 2 + 2*o, south(o), L - 1, -sigma, -1)
    along(0, west(o), 0, Di, L + sigma, 1)
    along(1, h + 4*q - 1 - 2*o, 0, store(o), L + sigma, 1)

    along(0, store(w), 0, We - 1, first, -1)
    along(1, We, store(w), clear1 - 1, first, -1)
    along(1, No, 0, clear1 - 1, first, -1)
    along(0, own(o), St, Pa - 1, first, -1)
    along(1, Ce, own(o), clear1 - 1, first, -1)
    along(1, Pa, own(o), back - 1, first, -1)
    for a, nr in product(range(m), range(q)):
        r = w + q*(nr + q*a)
        along(0, row1(r), We, turned(r) - 1, first, -1,
              lambda x: (a == o//ell or x < Ce) and (nr == n or x < No))

    along(0, west(e), Ea + 1, L - 1, second, 1)
    along(1, Ea, clear2 + 1, west(e), second, 1)
    along(1, So, store(s) + 1, L - 1, second, 1)
    along(0, back, Re + 1, Pa, second, 1)
    along(1, Re, clear2 + 1, back, second, 1)
    r0 = w + q*(n + q*(o//ell))
    Tu = turned(r0)
    along(1, Tu, clear2 + 1, row1(r0), second, 1)
    for c, b, er in product(range(K), range(ell), range(q)):
        j = er + q*(s + q*(b + ell*c))
        value = f((ell*(o//ell) + b) % q, w, er, n, s)
        along(0, row2(j), rail(c) + 1, So, second, 1,
              lambda x: (er == e or x > Ea) and (rho(c, value) or x > Tu)
              and (b == o % ell or x > Re))
    for c in range(K):
        if rho(c, z):
            along(1, rail(c), clear_rails + 1, row2(e + q*(s + q*(o % ell + ell*c))), second, 1)
    for v in range(q):
        along(0, decode(v), 4*q - 2*v, rail(2*k), second, 1,
              lambda x: all(rho(c, v) or not rho(c, z) or x > rail(c) for c in range(K)))
    along(1, 4*q - 1 - 2*z, store(z), decode(z), second, 1)
    if t == 2*L:
        bits.add((4*q - 1 - 2*z, store(z), 0))
    return bits


def every_step(q, f, trials, m=None):
    """Compare a torus of 3×3 squares with `predicted` at each of the 2L steps."""
    m = m or min(q, isqrt(q*(2*(q - 1).bit_length() + 1)) + 1)
    L, gates = layout(q, f, m)
    grid = list(product(range(3), repeat=2))
    offsets = [(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1)]
    random = Random(q)
    size = 0
    for _ in range(trials):
        board = {p: random.randrange(q) for p in grid}
        crosses = {(x, y): tuple(board[(x+a) % 3, (y+b) % 3] for a, b in offsets)
                   for x, y in grid}
        live = {(x*L + 4*q - 1 - 2*board[x, y], y*L + L//2 + 2 + 2*board[x, y], axis)
                for x, y in grid for axis in (0, 1)}
        for t in range(2*L + 1):
            if t:
                inputs = defaultdict(lambda: [0, 0])
                for x, y, axis in live:
                    if axis == 0:
                        x = (x + (-1)**y) % (3*L)
                    else:
                        y = (y + (-1)**x) % (3*L)
                    inputs[x, y][axis] = 1
                live = set()
                for (x, y), (u, v) in inputs.items():
                    gate = gates.get(y % L, {}).get(x % L)
                    u, v = gate(u, v) if gate else (u, v)
                    live |= {(x, y, axis) for axis, bit in enumerate((u, v)) if bit & 1}
            wanted = {(x*L + a, y*L + b, axis) for x, y in grid
                      for a, b, axis in predicted(q, f, m, crosses[x, y], t)}
            if live != wanted:
                raise AssertionError(f"q={q}, m={m}, step {t}: {sorted(live ^ wanted)[:4]}")
            size = max(size, len(live))
    print(f"q={q}, m={m}, {trials} configurations, all bits at steps 0 to {2*L} as listed, "
          f"at most {size} ones")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--remainder", action="store_true", help="also sample q=11 with ell=2")
    parser.add_argument("--every-step", action="store_true",
                        help="also compare every bit at every step for q=2, 3 and for q=3 with ell=2")
    args = parser.parse_args()
    replay(2, lambda z, w, e, n, s: z ^ (w & e) ^ (n | s) ^ (w & s),
           product(range(2), repeat=5))
    replay(3, lambda z, w, e, n, s: (z + 2*w + e + n*s + w*n + s) % 3,
           product(range(3), repeat=5))
    if args.remainder:
        # Every centre, west and east triple, including both remainders.
        sample = ((z, w, e, (w + 3*e) % 11, (2*w + z) % 11)
                  for z, w, e in product(range(11), repeat=3))
        replay(11, lambda z, w, e, n, s: (z + 2*w + e + n*s + w*n + s) % 11, sample)
    if args.every_step:
        every_step(2, lambda z, w, e, n, s: z ^ (w & e) ^ (n | s) ^ (w & s), 12)
        for m in (None, 2):
            every_step(3, lambda z, w, e, n, s: (z + 2*w + e + n*s + w*n + s) % 3, 6, m)
