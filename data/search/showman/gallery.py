#!/usr/bin/env python3
"""Test of the gallery argument on rows of the automaton h(A, B) = (B, st A).

For two Turing machines, several inputs x and several sizes n the program
runs h on the start r(x, n) = (A_x, B_n) and collects every window of at
most four neighbouring cells that is ever shown, with both tracks. The
theorem says that for every width the collection is the same for all x and
all large n. The program prints the least tested n from which all inputs
tried give the same collection, checks that the collection grows with n,
and prints its size for two inputs and larger n. For the first machine n is
taken so large that it stops growing; for the second, whose long inputs are
listed late, it is still growing. Three controls: without the gallery, and with the
gallery but at even steps only (the orbit of f = h h), some windows occur
only for inputs on which the machine halts; and a literal simulation, which
applies the local rule of h to every cell, agrees with the fast one.

The program shares no code with the Lean proof. The argument is the number of
processes, 2 if there is none, and then the program takes about a minute:
    python3 -B gallery.py [processes]
"""
import sys
from concurrent.futures import ProcessPoolExecutor

WALL, HALT = '#', 'H'          # other cells are pairs (symbol, state or None)

class Machine:
    """delta: (state, symbol) -> (symbol, move, state) with move 1 or -1; undefined = halt."""
    def __init__(self, name, symbols, inputs, start, delta):
        self.name, self.symbols, self.start, self.delta = name, symbols, start, delta
        self.inputs = inputs             # the letters of the words that are listed
        self.blank = symbols[0]
        self.empty = (self.blank, None)

    def sent(self, cell, move):          # state that a head in this cell sends in this direction
        if cell in (WALL, HALT) or cell[1] is None: return None
        d = self.delta.get((cell[1], cell[0]))
        return d[2] if d and d[1] == move else None

    def local(self, l, o, r):            # one step of a track
        if o in (WALL, HALT): return o
        arriving = self.sent(l, 1)
        if arriving is None: arriving = self.sent(r, -1)
        if o[1] is None: return (o[0], arriving)
        d = self.delta.get((o[1], o[0]))
        return HALT if d is None else (d[0], arriving)

    def halts(self, word, limit):        # direct run on a one-way tape; None = undecided
        tape, q, p = dict(enumerate(word)), self.start, 0
        for _ in range(limit):
            d = self.delta.get((q, tape.get(p, self.blank)))
            if d is None: return True
            tape[p], p, q = d[0], p + d[1], d[2]
            if p < 0: return False
        return None

# Halts on a word of ones of even length followed by a blank; otherwise runs to the right for ever.
parity = Machine('parity', '_1', '_1', 'e', {
    ('e', '1'): ('1', 1, 'o'), ('o', '1'): ('1', 1, 'e'), ('o', '_'): ('_', 1, 'r'),
    ('r', '_'): ('_', 1, 'r'), ('r', '1'): ('1', 1, 'r')})
# Halts on 1^m if m is a power of two, after about m log m steps. Otherwise it goes
# back and forth for ever between the left end and a right end that moves away.
powers = Machine('powers of two', '_1x', '1', 's', {
    ('s', '1'): ('_', 1, 'a'), ('s', '_'): ('_', 1, 'w'), ('s', 'x'): ('x', 1, 'w'),
    ('a', 'x'): ('x', 1, 'a'), ('a', '1'): ('x', 1, 'b'),                    # (a, blank): one left, halt
    ('b', 'x'): ('x', 1, 'b'), ('b', '1'): ('1', 1, 'c'), ('b', '_'): ('_', -1, 'l'),
    ('c', 'x'): ('x', 1, 'c'), ('c', '1'): ('x', 1, 'b'), ('c', '_'): ('x', -1, 'z'),
    ('l', '1'): ('1', -1, 'l'), ('l', 'x'): ('x', -1, 'l'), ('l', '_'): ('_', 1, 'a'),
    ('z', '1'): ('1', -1, 'z'), ('z', 'x'): ('x', -1, 'z'), ('z', '_'): ('_', 1, 'w'),
    ('w', '1'): ('1', 1, 'w'), ('w', 'x'): ('x', 1, 'w'), ('w', '_'): ('x', -1, 'z')})

def listed(m, q):
    """Word number q: the digits of q in base |inputs| + 1, lowest first, up to the digit |inputs|."""
    b, out = len(m.inputs) + 1, ''
    while q and q % b < b - 1:
        out += m.inputs[q % b]; q //= b
    return out

def own(m, word):                        # A_x: wall at 0, the word with the head on its first cell
    t = {0: WALL}
    for i, s in enumerate(word): t[i + 1] = (s, None)
    t[1] = (word[0] if word else m.blank, m.start)
    return {p: c for p, c in t.items() if c != m.empty}

def gallery(m, n):                       # B_n: compartment q = 0..n-1 at -(q+1)(3n+3)
    t = {}
    for q in range(n):
        w, at = listed(m, q), -(q + 1) * (3 * n + 3)
        for p, c in own(m, w).items(): t[at + p] = c
        t[at + len(w) + q + 2] = WALL
    return t

def step(m, t):                          # returns the new track and the cells that changed
    near = {p + d for p, c in t.items() if c not in (WALL, HALT) and c[1] is not None for d in (-1, 0, 1)}
    e, new = m.empty, {}
    for p in near:
        c = m.local(t.get(p - 1, e), t.get(p, e), t.get(p + 1, e))
        if c != t.get(p, e): new[p] = c
    out = dict(t)
    for p, c in new.items():
        if c == e: out.pop(p, None)
        else: out[p] = c
    return out, set(new)

def windows(m, a, b, width, steps, even=False):
    """All windows of the h-orbit of (a, b) up to this step, and the last step that showed a new one."""
    e, seen, last = m.empty, set(), 0
    changed = [None, None]               # cells that differ from two steps ago, for both tracks
    for j in range(steps):
        cells = set(a) | set(b) if None in changed else changed[0] | changed[1]
        if not (even and j % 2):
            before = len(seen)
            seen.update(tuple((a.get(x + i, e), b.get(x + i, e)) for i in range(width))
                        for x in {p - i for p in cells for i in range(width)})
            seen.add(((e, e),) * width)
            if len(seen) > before: last = j
        c, diff = step(m, a)
        a, b, changed = b, c, [changed[1], diff]
        if j == 0: changed = [None, diff]
    return seen, last

def literal(m, word, n, steps):
    """Apply the local rule of h to every cell of an interval and compare with the track-wise steps."""
    lo, hi, e = -(n + 1) * (3 * n + 3), len(word) + steps + 3, m.empty
    a, b = own(m, word), gallery(m, n)
    row = [(a.get(x, e), b.get(x, e)) for x in range(lo, hi)]
    for _ in range(steps):
        ext = [(e, e)] + row + [(e, e)]
        row = [(o[1], m.local(l[0], o[0], r[0])) for l, o, r in zip(ext, ext[1:], ext[2:])]
        a, b = b, step(m, a)[0]
        if row != [(a.get(x, e), b.get(x, e)) for x in range(lo, hi)]: return False
    return True

def job(args):
    m, word, n, width, steps, mode = args
    m = {'parity': parity, 'powers of two': powers}[m]
    b = {} if mode == 'alone' else gallery(m, n)
    return windows(m, own(m, word), b, width, steps, mode == 'even')

def main():
    ok = True
    plan = [(parity, [1, 2, 3, 4, 7, 8], [4, 8, 16, 32, 64, 128], [240, 480, 729, 800, 900], 500),
            (powers, [1, 2, 3, 4, 5, 6], [4, 8, 16, 32, 64, 96, 128], [150, 200, 250, 300], 4000)]
    with ProcessPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 2) as pool:
        for m, lengths, small, large, steps in plan:
            words = ['1' * k for k in lengths]
            halting = [m.halts(w, steps) is True for w in words]
            print(f'{m.name}: halts on', [k for k, h in zip(lengths, halting) if h],
                  'not on', [k for k, h in zip(lengths, halting) if not h])
            good = all(literal(m, w, 5, 60) for w in words[:4])
            print('  literal simulation agrees:', good); ok &= good
            for width in (1, 2, 3, 4):
                def collect(pairs, mode='h'):
                    args = [(m.name, w, n, width, steps, mode) for w, n in pairs]
                    return dict(zip(pairs, pool.map(job, args)))
                res = collect([(w, n) for n in small for w in words] + [(words[i], n) for n in large for i in (1, 2)])
                tried = small + large
                shown = {n: {frozenset(s) for (w, k), (s, _) in res.items() if k == n} for n in tried}
                inputs = next((n for i, n in enumerate(tried) if all(len(shown[k]) == 1 for k in tried[i:])), None)
                chain = [res[words[1], n][0] for n in tried]
                grows = all(s <= t for s, t in zip(chain, chain[1:]))
                stable = next(n for n, s in zip(tried, chain) if s == chain[-1])
                settled = max(last for _, last in res.values())
                def only(mode):          # windows seen for every halting input and for no other
                    r = collect([(w, small[-1]) for w in words], mode)
                    sets = [r[w, small[-1]][0] for w in words]
                    yes = set.intersection(*[s for s, h in zip(sets, halting) if h])
                    return len(yes - set.union(*[s for s, h in zip(sets, halting) if not h]))
                alone, even = only('alone'), only('even')
                good = (inputs or 10**9) <= small[-1] and grows and alone > 0 and even > 0
                good &= m is not parity or stable < large[-1]
                ok &= good
                print(f'  width {width}: independent of the input from n = {inputs}; grows with n: {grows};'
                      f' windows for n = {small[-1]}, {", ".join(map(str, large))}:'
                      f' {", ".join(str(len(s)) for s in chain[len(small) - 1:])};'
                      f' last new one at step {settled} of {steps};'
                      f' telling windows without gallery {alone}, in the orbit of f {even}', flush=True)
    print('all as expected' if ok else 'FAILED')
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
