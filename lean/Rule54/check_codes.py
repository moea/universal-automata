"""Independent checks for the first 129 direct Rule 54 codes. Run with Python 3.10+.
The remaining staggered codes and all combined counts are checked by staggered.py.

The 5-bit window covers the entire one-step dependency of a radius-one row
label. Checking the two phases and every vertical residue suffices for induction.
For the finite strip we include one exterior row at each edge.
"""
from itertools import product


def entry(x, up, right, down, left):
    count = up + right + down + left
    index = (0, 1, 2 + (up == down), 4, 5)[count]
    return 6 * x + index


def exchange(n):
    out = 0
    for cross in product((0, 1), repeat=5):
        idx = entry(*(1 - x for x in cross))
        out |= (1 - (n >> idx & 1)) << entry(*cross)
    return out


DUAL = [exchange(n) for n in range(4096)]


def classes(rules):
    return {min(n, DUAL[n]) for n in rules}


def all_numbers(reps):
    return set(reps) | {DUAL[n] for n in reps}


A = [3312, 3320, 3728, 3736, 3760, 3768, 3792, 3800, 3824, 3832]
D = [81, 452, 1476, 1736, 1808, 1816, 1872, 1880, 1988, 3200, 3208, 3216, 3232,
     3240, 3248, 3264, 3272, 3280, 3296, 3304, 3712, 3720, 3744, 3776, 3784, 3808]
F = [n for n in range(4096) if n & 3595 == 522] + [
    2708, 2716, 2740, 2748, 2772, 2780, 2804, 2812, 3164, 2709, 2741, 2773,
    2805, 157, 189, 221, 253, 931, 398, 430, 462, 494, 898, 914, 930, 946,
    902, 934, 966, 998]


def code(word, inverted, u, v, w):
    lookup = {'0': 0, '1': 1, 'a': v, 'A': 1-v, 'b': w, 'B': 1-w, 'p': (1-v) & (u | w)}
    return [lookup[letter] ^ inverted for letter in word]


def matches(word, alternating=False, strip=False):
    # Record only rule entries which are forced by this code.
    required = {}
    for t, u, a, b, v, phase in product((0, 1), repeat=6):
        old = phase & alternating
        left = code(word, old, t, u, a)
        mid = code(word, old, u, a, b)
        right = code(word, old, a, b, v)
        target = code(word, old ^ alternating, u ^ (t | a), a ^ (u | b), b ^ (a | v))
        if strip:
            assert not alternating
            left, mid, right, target = [[0] + x + [0] for x in (left, mid, right, target)]
            required[0] = 0
        for i, x in enumerate(mid):
            j = entry(x, mid[i-1], right[i], mid[(i+1) % len(mid)], left[i])
            if required.setdefault(j, target[i]) != target[i]:
                return []
    return [n for n in range(4096) if all(n >> j & 1 == z for j, z in required.items())]


def totals(rules):
    return len(classes(rules)), len(all_numbers(rules))


def main():
    assert all(DUAL[DUAL[n]] == n for n in range(4096))
    assert len(classes(range(4096))) == 2080
    assert totals(A + F) == (104, 206) and totals(A + F + D) == (130, 258)
    observed = classes(A + F + D)
    added = []
    for word, alternating in [('ab', False), ('aabb', False), ('a0ab0b', False),
                              ('a1aB0B', False), ('a1aB0B', True), ('ap110', False)]:
        candidates = matches(word, alternating)
        new = []
        for n in candidates:
            rep = min(n, DUAL[n])
            if rep not in observed:
                observed.add(rep)
                new.append(n)
        print(word, 'alternating' if alternating else 'fixed', candidates, 'new', new)
        added.extend(new)
    assert matches('ap11', strip=True) == [3156]
    assert matches('a1a00') == F[64:72]
    assert matches('aA1100') == [3164]
    assert matches('aA1100', alternating=True) == [931]
    extended = classes(A + F + D + added)
    outer = [n for n in extended if all(n >> i & 1 == n >> (i+1) & 1 for i in (2, 8))]
    total = [n for n in outer if all(n >> i & 1 == n >> j & 1
                                    for i, j in [(1, 6), (2, 7), (4, 8), (5, 10)])]
    blinking = [n for n in extended if n & 1 and not n >> 11]
    assert len(outer) == 44 and total == [990] and len(blinking) == 9
    assert 81 in blinking and 81 in outer and DUAL[81] == 1887
    assert not extended & classes([1412, 1492, 1508, 1664, 1728, 1800, 1832,
                                   1864, 1896, 1956, 2020, 2500, 3224, 3288, 3460])
    print('New self-exchanges', sorted(n for n in added if n == DUAL[n]))
    print('Window classes, direct classes before staggering', totals(added), totals(F+added))
    assert totals(added) == (35, 66)
    assert totals(F+added) == (129, 252)
    assert totals(A+F+added) == (139, 272)
    assert totals(A+F+D+added) == (165, 324)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    main()
