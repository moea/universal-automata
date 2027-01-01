"""The obstruction of Section 6 of the census and the direct encodings.

The obstruction needs two rows a, b of Rule 54 such that the encoding E_0(a)
is a translate of a configuration in the host orbit of E_0(b), and a pattern
that occurs in the orbit of a and not in that of b.  This program decides,
for each vertically periodic encoding of Section 3, which rows satisfy the
first condition: the 296 encodings of Theorem 3.3, the checkerboard for rule
604 (Proposition 3.7) and the encodings of Proposition 3.11 for the rules
1953, 2142 and 2588.  The supplement reduces the bands to these encodings by
a written argument (Proposition S.F.2(ii)).

By the simulation every configuration in the orbit of E_0(b) has the form
F^i(E_p(c)) with 0 <= i < g, a phase p and a generation c of b.  The program
takes ALL rows c, not only generations.  A translate moves it by g*X0 + X1
columns and Y lines.  For fixed p, i, X0 mod q, X1 and Y mod V (an
alignment), the equation with E_0(a) is a condition on windows of c: each
site of a is read from one cell, and the columns of each site are compared.
Seven letters of c suffice.  The rows c that solve the equation at every
site are the bi-infinite paths of a finite graph, which is pruned to the
edges that lie on such paths.  The program reports the alignments with no
j such that a is the translate of c by j along all remaining edges.

Result: there are none.  So E_0(a) is a translate of a configuration in the
orbit of E_0(b) only if a is a translate of a generation of b, and then every
pattern of the orbit of a occurs in the orbit of b.  The obstruction gives
nothing for these encodings.

The control treats rule 766 as a simulation of the square of Rule 54.  There
the obstruction does apply, and the same code must report alignments.

  uv run -q --no-project --with numpy --python 3.12 data/search/reach_check.py
"""
import itertools
import re
import sys
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean/Rule54"
sys.path.insert(0, str(ROOT / "papers"))
from wolfram import from_lean, to_lean  # noqa: E402

RADIUS, SLOT = 3, 16
WORDS = list(itertools.product((0, 1), repeat=2 * RADIUS + 1))


def rule54(a):
    return a ^ (np.roll(a, 1) | np.roll(a, -1))


def step(n, c):
    """One step of the rule with Lean number n on a torus c[y, x]."""
    up, down = np.roll(c, 1, 0), np.roll(c, -1, 0)
    s = up + down + np.roll(c, 1, 1) + np.roll(c, -1, 1)
    case = np.where(s < 2, s, np.where(s == 2, np.where(up == down, 3, 2), s + 1))
    return (n >> (case + 6 * c)) & 1


# --- the encodings, read from the tables of the Lean proof ------------------

def columns(tables, row):
    """tables[y] is a truth table on (left, own, right)."""
    index = 4 * np.roll(row, 1) + 2 * row + np.roll(row, -1)
    return np.array([[(t >> k) & 1 for k in range(8)] for t in tables])[:, index]


def by_type(even, odd):
    def paint(phase, row):
        full = np.stack([columns(t, row) for t in (odd if phase else even)])
        i = np.arange(len(row))
        return full[i % len(even), :, i].T
    return paint


def one_bit(h, a, b, c, d):
    table = lambda u, v: [51 * (u >> y & 1) + 204 * (v >> y & 1) for y in range(h)]
    return by_type([table(a, b)], [table(c, d)])


def pairs(h, l0, r0, l1, r1):
    block = np.array([[[m >> y & 1 for y in range(h)] for m in p] for p in ((l0, r0), (l1, r1))])
    return lambda phase, row: np.concatenate([block[b] for b in row]).T


def spacer(rows):
    def paint(phase, row):
        j = (np.arange(len(row)) + phase) % 2
        out = np.zeros((len(rows), 2 * len(row)), dtype=int)
        for y, m in enumerate(rows):
            out[y, 0::2] = (m >> (2 * j + row)) & 1
            out[y, 1::2] = (m >> 4) & 1
        return out
    return paint


def body(name):
    """The text of the definition cert in a Lean file."""
    text = (LEAN / name).read_text()
    return text[text.index("def cert :"):]


def encodings():
    """Yield (Lean number, columns per site, types, period, map)."""
    strip = eval(re.search(r"def rules : List Nat := (\[.*\])", (LEAN / "Strip54.lean").read_text())[1])
    lists = {"(rules.take 8)": strip[:8]}
    for m in re.finditer(r"batch ⟨(\d+),(\d+),(\d+),(\d+),(\d+)⟩ (\(rules.take 8\)|\[[\d,]*\]|\(\(List.range 4096\).*)",
                         body("Periodic.lean").split("theorem")[0]):
        h, *rest = map(int, m.groups()[:5])
        if "range" in m[6]:
            mask, value = map(int, re.search(r"&&& (\d+) == (\d+)", m[6]).groups())
            ns = [n for n in range(4096) if n & mask == value]
        else:
            ns = lists.get(m[6]) or eval(m[6])
        for n in ns:
            yield n, 1, 1, h, one_bit(h, *rest)
    for m in re.finditer(r"batch (?:\((fixed|blink) (\[[\d,]*\])\)|⟨(\[[\d,]*\]), (\[[\d,]*\])⟩) (\[[\d,]*\])",
                         body("Window.lean").split("def pixel")[0]):
        if m[1]:
            even = [17 * x for x in eval(m[2])]
            odd = even if m[1] == "fixed" else [255 - x for x in even]
        else:
            even, odd = eval(m[3]), eval(m[4])
        for n in eval(m[5]):
            yield n, 1, 1, len(even), by_type([even], [odd])
    for m in re.finditer(r"batch ⟨(\d+),(\d+),(\d+),(\d+),(\d+)⟩ (\[[\d,]*\])", body("Pairs.lean")):
        for n in eval(m[6]):
            yield n, 2, 1, int(m[1]), pairs(*map(int, m.groups()[:5]))
    single, double = body("StaggeredCodes.lean").split("namespace Double")
    for m in re.finditer(r"batch ⟨(\d+), (\d+), (?:false|true),\s*(\[\[.*?\]\]),\s*(\[\[.*?\]\])⟩\s*(\[[\d,\s]*\])",
                         single, re.S):
        for n in eval(m[5]):
            yield n, 1, int(m[1]), int(m[2]), by_type(eval(m[3]), eval(m[4]))
    for m in re.finditer(r"batch ⟨(\[[\d, ]*\]), \d+, (?:true|false)⟩\s*(\[[\d,\s]*\])", double):
        rows = eval(m[1])
        for n in eval(m[2]):
            yield n, 2, 2, len(rows), spacer(rows)


def further():
    """The encodings of Propositions 3.7 and 3.11 that differ from those of Theorem 3.3."""
    single = body("StaggeredCodes.lean")
    # The first table of the file is the checkerboard.
    m = re.search(r"batch ⟨2, 2, false,\s*(\[\[.*?\]\]),\s*(\[\[.*?\]\])⟩", single, re.S)
    yield to_lean(604), 1, 2, 2, by_type(eval(m[1]), eval(m[2]))
    table = {"0": 0, "1": 255, "a": 204, "A": 51}
    lines = (LEAN / "BandTables.lean").read_text()
    for r in (1953, 2142, 2588):
        m = next(m for m in re.finditer(r'one (\[[\d,]*\]) \d+ (\["[^\]]*\]) (\["[^\]]*\])', lines)
                 if to_lean(r) in eval(m[1]))
        even, odd = ([[table[x] for x in w] for w in eval(t)] for t in (m[2], m[3]))
        yield to_lean(r), 1, len(even), len(even[0]), by_type(even, odd)


# --- the analysis -----------------------------------------------------------

def reading(paint, g, q, V):
    """For each type a height y and a bit b with E_0(a)(g i, y) = a(i) ^ b."""
    a = np.random.default_rng(0).integers(0, 2, 64 * q)
    c, out = paint(0, a), []
    for t in range(q):
        x = c[:, g * t::g * q] ^ a[t::q]
        y = next(y for y in range(V) if (x[y] == x[y, 0]).all())
        out.append((y, int(x[y, 0])))
    return out


def slots(t, seed):
    """A ring with every word centred at a site of type t, random elsewhere."""
    ring = np.random.default_rng(seed).integers(0, 2, SLOT * len(WORDS))
    centre = SLOT * np.arange(len(WORDS)) + 8 + t
    for c, w in zip(centre, WORDS):
        ring[c - RADIUS:c + RADIUS + 1] = w
    return ring, centre


def alignments(n, g, q, V, paint, delay):
    """Yield, for each alignment, the letter of a for each type and window of c."""
    read = reading(paint, g, q, V)
    for phase, i in itertools.product((0, 1), range(delay)):
        orbit = {}
        for t, seed in itertools.product(range(q), (0, 1)):
            ring, centre = slots(t, seed)
            c = paint(phase, ring)
            for _ in range(i):
                c = step(n, c)
            orbit[t, seed] = c, centre
        for X0, X1, Y in itertools.product(range(q), range(g), range(V)):
            tables = []
            for seed in (0, 1):
                table = -np.ones((q, len(WORDS)), dtype=int)
                for t in range(q):
                    c, centre = orbit[t, seed]
                    d = np.roll(c, (-Y, -X1), (0, 1))
                    own = (t - X0) % q
                    a = []
                    for o in (-1, 0, 1):
                        y, b = read[(own + o) % q]
                        a.append(d[y, g * (centre + o) % d.shape[1]] ^ b)
                    ring = np.zeros(8 * len(WORDS), dtype=int)
                    site = 8 * np.arange(len(WORDS)) + 4 + own
                    for o in (-1, 0, 1):
                        ring[(site + o) % len(ring)] = a[o + 1]
                    want, good = paint(0, ring), np.ones(len(WORDS), dtype=bool)
                    for j in range(g):
                        good &= (want[:, (g * site + j) % want.shape[1]] == d[:, g * centre + j]).all(0)
                    table[t] = np.where(good, a[1], -1)
                tables.append(table)
            # Two random surroundings give the same table: the window is large enough.
            assert (tables[0] == tables[1]).all()
            yield (phase, i, X0, X1, Y), tables[0]


def prune(table, q):
    """Keep the windows that lie on a bi-infinite path."""
    edges = {(t, w): int(table[t, k]) for t in range(q) for k, w in enumerate(WORDS) if table[t, k] >= 0}
    while True:
        starts = {(t, w[:-1]) for t, w in edges}
        ends = {((t + 1) % q, w[1:]) for t, w in edges}
        keep = {(t, w): v for (t, w), v in edges.items()
                if ((t + 1) % q, w[1:]) in starts and (t, w[:-1]) in ends}
        if len(keep) == len(edges):
            return edges
        edges = keep


def analyse(n, g, q, V, paint, delay):
    """Count alignments, those with a solution, and those where a is no translate of c."""
    total = solved = unexplained = 0
    for _, table in alignments(n, g, q, V, paint, delay):
        total += 1
        edges = prune(table, q)
        if edges:
            solved += 1
            if not any(all(w[RADIUS + j] == v for (_, w), v in edges.items())
                       for j in range(-RADIUS, RADIUS + 1)):
                unexplained += 1
    return np.array([total, solved, unexplained])


def main():
    codes = list(encodings())
    numbers = [from_lean(n) for n, *_ in codes]
    assert len(set(numbers)) == 296
    more = list(further())
    assert [from_lean(n) for n, *_ in more] == [604, 1953, 2142, 2588]
    # They are not among the encodings of Theorem 3.3.
    a = np.random.default_rng(2).integers(0, 2, 24)
    old = {n: paint(0, a) for n, *_, paint in codes}
    assert all(not np.array_equal(old[n], paint(0, a)) for n, *_, paint in more)
    codes += more
    rng = np.random.default_rng(1)
    for n, g, q, V, paint in codes:
        for phase in (0, 1):
            a = rng.integers(0, 2, 48)
            c = paint(phase, a)
            for _ in range(g):
                c = step(n, c)
            assert (c == paint(1 - phase, rule54(a))).all(), n
    result = sum(analyse(n, g, q, V, paint, g) for n, g, q, V, paint in codes)
    print(f"{len(codes)} encodings, {result[0]} alignments, {result[1]} with a solution, "
          f"{result[2]} where a is not a translate of c")
    control = analyse(990, 1, 1, 1, lambda phase, row: row[None, :], 2)
    print(f"control, rule 766 and the square of Rule 54: {control[0]} alignments, "
          f"{control[2]} where a is not a translate of c")
    assert result[2] == 0 and control[2] > 0


if __name__ == "__main__":
    main()
