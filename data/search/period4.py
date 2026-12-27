"""Search and check period-four Rule 54 codes. Python 3, no external dependencies.

Each vertical row has the same labelling function for every position x and
generation t. Its output may be flipped when q = floor((x+1)/2) + mode*t is
odd. The row alphabet is 01aAbB (a = current bit, b = next bit to the right,
uppercase denotes complementation). A trailing '*' means XOR with q.
"""
from collections import deque
from itertools import product

LABELS = tuple((letter, flip) for letter in '01aAbB' for flip in (0, 1))
EXCHANGE = (11, 10, 8, 9, 7, 6, 5, 4, 2, 3, 1, 0)


def exchange(n):
    return sum((1 - ((n >> j) & 1)) << i for i, j in enumerate(EXCHANGE))


def bit(label, x, t, a, b, mode):
    letter, flip = label
    v = {'0': 0, '1': 1, 'a': a, 'A': 1-a, 'b': b, 'B': 1-b}[letter]
    return v ^ (flip & ((x + 1) // 2 + mode*t))


def constraints(u, c, d, mode):
    """All source windows covering one output row. Return forced rule bits."""
    mask = value = 0
    for x, t, l, a, b, r in product(range(4), range(2), *([range(2)]*4)):
        m = bit(c, x, t, a, b, mode)
        left, right = bit(c, x-1, t, l, a, mode), bit(c, x+1, t, b, r, mode)
        k = left + right + bit(u, x, t, a, b, mode) + bit(d, x, t, a, b, mode)
        index = 6*m + k + (k > 2 or (k == 2 and left == right))
        target = bit(c, x, t+1, a ^ (l | b), b ^ (a | r), mode)
        if (mask >> index) & 1 and ((value >> index) & 1) != target:
            return None
        mask |= 1 << index
        value |= target << index
    return mask, value


def hosts(rows, mode):
    candidates = set(range(4096))
    for j, c in enumerate(rows):
        mask, value = constraints(rows[j-1], c, rows[(j+1) % len(rows)], mode)
        candidates = {n for n in candidates if n & mask == value}
    return sorted(candidates)


def search(mode):
    """An edge (u,c) -> (c,d) checks the middle row. Seek a data cycle."""
    triples = []
    for u, c, d in product(LABELS, repeat=3):
        test = constraints(u, c, d, mode)
        if test is not None:
            triples.append(((u, c), (c, d), *test))
    for n in range(4096):
        if n > exchange(n):
            continue
        edges = {}
        for start, end, mask, value in triples:
            if n & mask == value:
                edges.setdefault(start, []).append(end)
        best = None
        for start in edges:
            if start[0][0] not in 'aA':
                continue
            queue = deque([(start, [])])
            seen = {start}
            while queue:
                current, path = queue.popleft()
                path = path + [current[0]]
                if best and len(path) >= len(best):
                    break
                for end in edges.get(current, ()):
                    if end == start:
                        best = path
                        break
                    if end not in seen:
                        seen.add(end)
                        queue.append((end, path))
        if best:
            yield n, best


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # These six numbers have no overlap with the 304 prior classes.
    targets = {1030, 1062, 1094, 1126, 315, 3780}
    discovered = set()
    for mode in (0, 1):
        results = dict(search(mode))
        print('mode', mode, 'classes', len(results))
        for n in sorted(results.keys() & targets):
            print(n, ' '.join(letter + '*'*flip for letter, flip in results[n]))
            discovered.add(n)
    assert discovered == targets
    # Uniform short witnesses. In the first, q denotes 0* and Q denotes 1*.
    strip = [('A', 0), ('0', 1), ('0', 0), ('0', 1), ('1', 1), ('0', 0), ('1', 1)]
    mask = [(c, 1) for c in 'a1Ab0BA0aB1b']
    strip_hosts = hosts(strip, 1)
    assert strip_hosts == [1030,1062,1094,1126,1542,1574,1606,1638,
                           3078,3110,3142,3174,3590,3622,3654,3686]
    assert hosts(mask, 0) == [315] and hosts(mask, 1) == [3780]
    print('Strip hosts', strip_hosts)
    print('Target numbers with exchanges', sorted(targets | {exchange(n) for n in targets}))
