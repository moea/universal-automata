"""Four-tick obstruction for independent one-bit columns at unit speed.

At any time each row has a fixed label (output for source zero, output
for source one), independent of the horizontal coordinate and input.
Different times and different rows may have entirely different labels.
Run with python3 -B lean/Rule54/cones.py. This is a finite computation outside Lean.
"""
from itertools import product
from check_codes import classes, entry, F

LABELS = tuple(product(range(2), repeat=2))
TRIPLES = tuple(product(range(2), repeat=3))


def transitions(n):
    """Partial map on triples of consecutive row labels."""
    good = {}
    for up, mid, down in product(LABELS, repeat=3):
        def value(l, m, r):
            bit = entry(mid[m], up[m], mid[r], down[m], mid[l])
            return (n >> bit) & 1

        # 000 maps to 0, 001 to 1 in Rule 54.
        new = (value(0, 0, 0), value(0, 0, 1))
        if all(value(l, m, r) == new[m ^ (l | r)] for l, m, r in TRIPLES):
            good[up, mid, down] = new
    return good


def depth(n):
    trans = transitions(n)
    # Each word has length 2d+1 and maps to its one-step image of length 2d-1.
    # The tip at time d must distinguish both bits. This forces the centre
    # label to distinguish both bits at every previous tick.
    cones = {w: (v,) for w, v in trans.items() if v[0] != v[1]}
    for d in range(1, 4):
        if not cones:
            return d-1
        larger = {}
        for word, image in cones.items():
            for a, b in product(LABELS, repeat=2):
                first = trans.get((a,) + word[:2])
                last = trans.get(word[-2:] + (b,))
                if first is not None and last is not None:
                    nxt = (first,) + image + (last,)
                    if nxt in cones:
                        larger[(a,) + word + (b,)] = nxt
        cones = larger
    return 4 if cones else 3


def row_step(w):
    return tuple(m ^ (l | r) for l, m, r in zip(w, w[1:], w[2:]))


def main():
    # The full set of local triples still occurs on inputs to the fourth tick.
    for t in range(4):
        windows = product((0, 1), repeat=3 + 2*t)
        for _ in range(t):
            windows = map(row_step, windows)
        assert set(windows) == set(TRIPLES)
    survivors = {n: depth(n) for n in classes(range(4096))}
    print([sum(d >= k for d in survivors.values()) for k in range(5)])
    print('Failed on fourth tick', [n for n, d in survivors.items() if d == 3])
    assert {n for n, d in survivors.items() if d == 4} == classes(F[:-12])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    main()
