"""Least height of a two-column, two-tick Rule 110 strip in rule 1121.

Use the same pair of pictures everywhere, with no drift. Both exterior
half-planes are arbitrary at time zero. The whole strip must reset after
two ticks, with no condition at tick one. Run with Python 3.10+.
"""
from collections import deque
from itertools import product

from check_codes import entry

OUT = 16  # Interior rows are four-bit masks, two columns per picture.
# Truth tables for three source bits and up to eight exterior cells.
# Each radius-two diamond reaches at most four outside cells on each side.
MASK = (1 << (1 << 11)) - 1


def variable(i):
    """Bit k of the result is bit i of k, alternating runs of 2**i bits."""
    width = 1 << i
    return MASK // ((1 << width) + 1) << width


RIGHT, CENTRE, LEFT = map(variable, range(3))
TARGET = (CENTRE | RIGHT) & (MASK ^ (LEFT & CENTRE & RIGHT))


def step(c, l, r, u, d):
    # Rule 1121, B04/S03.
    none = MASK ^ (l | r | u | d)
    three = (l & r & (u ^ d)) | (u & d & (l ^ r))
    return none | ((MASK ^ c) & l & r & u & d) | (c & three)


def pixel(row, x, source):
    zero = row >> (x % 2) & 1
    one = row >> (2 + x % 2) & 1
    return (zero * (MASK ^ source)) | (one * source)


def restored(rows, x):
    def initial(i, j):
        row = rows[j + 2]
        if row == OUT:
            # Adjacent exterior rows use offsets -1, 0, 1. Only the
            # centre is reachable two rows away. Reuse a variable if
            # different paths through the diamond reach the same site.
            offset = 3 if abs(j) == 2 else i - x + 1
            return variable(3 + 4 * (j > 0) + offset)
        return pixel(row, i, (LEFT, CENTRE, RIGHT)[i // 2 + 1])

    def once(i, j):
        return step(initial(i, j), initial(i-1, j), initial(i+1, j),
                    initial(i, j-1), initial(i, j+1))

    after = step(once(x, 0), once(x-1, 0), once(x+1, 0), once(x, -1), once(x, 1))
    return after == pixel(rows[2], x, TARGET)


def different(row):
    return row != OUT and row % 4 != row // 4


def shortest():
    # Two sentinels on each side. Allow height one by taking b = OUT.
    queue = deque((OUT, OUT, a, b) for a, b in product(range(16), range(17)))
    seen = set()
    while queue:
        path = queue.popleft()
        tail = path[-4:]
        distinct = any(map(different, path))
        if (tail, distinct) in seen:
            continue
        seen.add((tail, distinct))
        if tail[-2:] == (OUT, OUT):
            if distinct:
                return path[2:-2]
            continue
        for row in ((OUT,) if tail[-1] == OUT else range(17)):
            window = tail + (row,)
            if restored(window, 0) and restored(window, 1):
                queue.append(path + (row,))
    raise ValueError('No distinct pair of pictures fits the constraints')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for c, l, r, u, d in product((0, 1), repeat=5):
        result = step(*(bit * MASK for bit in (c, l, r, u, d)))
        assert result == MASK * (1121 >> entry(c, u, r, d, l) & 1)
    assert TARGET & 255 == 110
    witness = shortest()
    print(len(witness), ''.join(format(x, 'x') for x in witness))
    mid = [11, 2, 0, 0, 10, 10, 5, 0, 15, 15, 0]
    paper = [OUT, OUT] + mid[:0:-1] + mid + [OUT, OUT]
    assert witness == tuple(paper[2:-2])
    assert all(restored(paper[i:i+5], x) for i in range(21) for x in (0, 1))
