"""Certificate for the binary full-reconstruction lower bound in Appendix A.

A first cross update with at most four outputs must map binary D3 inputs
injectively to D2 records. We exhibit a collision for every such update.
The supplied masks describe only the inputs. The checker computes both
outputs directly using the Python 3 standard library.
"""
from itertools import permutations, product


def diamond(r):
    return [(x, y) for x in range(-r, r+1) for y in range(-r, r+1)
            if abs(x) + abs(y) <= r]

# Masks encode D3 in lexicographic coordinate order, first cell at bit 0.
# Each pair, and every rotation, reflection and complement, gives two inputs.
D3, D2 = diamond(3), diamond(2)
directions = [(1, 0), (0, 1), (-1, 0), (0, -1)]
outer_pairs = [(17, 514), (0, 531), (2173723, 9447424), (8194, 41227),
               (3440976, 8716362), (3408208, 8716362), (3408656, 8749328)]
full_pairs = [(592136, 1187858), (590112, 1179792), (160, 655360),
              (608264, 1188866), (43520, 655370), (606496, 1180816),
              (148480, 524448), (688196, 11872847), (149536, 533632)]


def tests(pairs, outer=False):
    """Return local input-index pairs whose colors must coincide for a collision."""
    for a, b in pairs:
        if a == b or min(a, b) < 0 or max(a, b) >= 2**25:
            raise ValueError('bad mask')
        for swap, sx, sy, flip in product([False, True], [-1, 1], [-1, 1], [0, 1]):
            def bit(m, x, y):
                if swap:
                    x, y = y, x
                return ((m >> D3.index((sx*x, sy*y))) & 1) ^ flip
            if outer:
                # Only change distance-three sites. The inner five outputs
                # coincide automatically. Fix all eight distance-two centers
                # to the same c and test its four-input slice F_c separately.
                if any(bit(a, x, y) != bit(b, x, y) for x, y in D2):
                    raise ValueError('not a ring pair')
                offsets = directions
                sites = [(x, y) for x, y in D2 if abs(x)+abs(y) == 2]
            else:
                offsets = directions + [(0, 0)]
                sites = D2
            def index(m, x, y):
                return sum(bit(m, x+u, y+v) << i for i, (u, v) in enumerate(offsets))
            yield [(index(a, x, y), index(b, x, y)) for x, y in sites]


def collision(f, cases):
    for row in cases:
        for i, j in row:
            if f[i] != f[j]:
                break
        else:
            return True
    return False


# A bit at an axial extremity of D3 reaches only one D2 site. Thus
# F_c must distinguish four-bit words that differ in exactly one place.
# In particular two distinct colors can be normalized to 0 and 1.
def colorings(prefix=(0, 1)):
    i = len(prefix)
    if i == 16:
        yield prefix
        return
    excluded = {prefix[i ^ b] for b in (1, 2, 4, 8) if i & b}
    for color in range(4):
        if color not in excluded:
            yield from colorings(prefix + (color,))


def main():
    outer = list(tests(outer_pairs, outer=True))
    full = list(tests(full_pairs))
    kept = []
    count = 0
    for count, f in enumerate(colorings(), start=1):
        if not collision(f, outer):
            kept.append(f)
    print(f'{count} normalized colorings, {len(kept)} pass the ring tests.')
    # A simultaneous relabeling of both slices preserves injectivity.
    # F_0 can remain normalized. Undo F_1's independent normalization
    # by considering every permutation. Duplicate tests do no harm.
    checked = 0
    for f0, f1, relabel in product(kept, kept, permutations(range(4))):
        f = f0 + tuple(relabel[y] for y in f1)
        if not collision(f, full):
            raise RuntimeError(f'No verified collision for {f}')
        checked += 1
    if (count, len(kept), checked) != (110155, 14, 4704):
        raise RuntimeError("The enumeration differs from the counts in Appendix A")
    print(f'Verified a collision in all {checked} remaining cases.')


if __name__ == '__main__':
    main()
