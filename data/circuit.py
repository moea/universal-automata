"""How much can the single-use circuit in Theorem 1 of the Rule 110 note be simplified?

Python 3, standard library only. This finite calculation concerns a restricted
circuit model, not the size or timing of the cellular automata in the paper.

Use the left-to-right orientation of Theorem 1. Top boundary outputs in order are
r=c(j), R=A(r,m). Bottom boundary inputs in the same order are m=c(j+1),
L=A(m,l) from the next block. Sweep these terminals to the left and right.
Top-to-bottom ordered lists must transform (r, m, L) to (r, R, F), where F is
the new cell at j+1. A wire represents a Boolean function on all 8 triples.

Unit-cost operations are splitting one wire into two copies, or replacing
two adjacent wires by a veto in either direction or a disjoint OR. No other
operations, free inputs, unused outputs, or crossings. The search relaxes
delays, causality across blocks, and geometric constraints. A lower bound
in this model need not hold for other choices of terminals, multiple cells
per circuit, non-monotone routing in space, or other gate sets.
"""
if not __debug__:
    raise SystemExit('Run without -O')


R, M, ELL = 0xf0, 0xcc, 0xaa  # Entry 4*r + 2*m + l
F = (M | R) & ~(ELL & M & R)


def evaluate(mask, x, y):
    """Bit 2*x+y of mask gives A(x,y) for a single pair of input bits."""
    return sum(((mask >> (2*((x >> i) & 1) + ((y >> i) & 1))) & 1) << i
               for i in range(8))


def terminals(mask):
    return (R, M, evaluate(mask, M, ELL)), (R, evaluate(mask, R, M), F)


def successors(wires, allow_split):
    for i, x in enumerate(wires):
        if allow_split:
            yield wires[:i] + (x,) + wires[i:]
        if i:
            y = wires[i-1]
            prefix, suffix = wires[:i-1], wires[i+1:]
            yield prefix + (x & ~y,) + suffix
            yield prefix + (y & ~x,) + suffix
            if not x & y:
                yield prefix + (x | y,) + suffix


def search(mask, limit):
    initial, goal = terminals(mask)
    front = {initial}
    seen = set(front)
    for depth in range(limit + 1):
        if goal in front:
            return depth, len(seen)
        if depth == limit:
            break
        following = set()
        for state in front:
            # A split adds one wire. Each remaining step can remove at most one.
            allow_split = (len(state) + 1 - len(goal) <= limit - depth - 1)
            following.update(successors(state, allow_split))
        front = following.difference(seen)
        seen.update(front)
    return None, len(seen)


def paper_witness():
    # Verify the Rule 110 circuit by truth table, preserving the ordering of its wires.
    start, goal = terminals(8)  # A = AND
    r, m, left = start
    p = r & ~m
    q = p | m
    right = r & ~p
    x = q & ~right
    t = q & ~x
    y = t & ~left
    assert right == t == r & m and not (p & m) and not (x & y)
    path = [
        start,
        (r, r, m, left),
        (r, r, r, m, left),
        (r, r, r, m, m, left),
        (r, r, p, m, left),
        (r, r, p, p, m, left),
        (r, right, p, m, left),
        (r, right, q, left),
        (r, right, right, q, left),
        (r, right, right, q, q, left),
        (r, right, x, q, left),
        (r, right, x, x, q, left),
        (r, right, x, t, left),
        (r, right, x, y),
        (r, right, x | y),
    ]
    assert path[-1] == goal
    for a, b in zip(path, path[1:]):
        assert b in successors(a, True)
    return len(path)-1


if __name__ == '__main__':
    size = paper_witness()
    print(f'Rule 110 circuit witness uses {size} operations')
    # Equal input and output arities imply an even number of operations.
    # To beat 14 it suffices to try all paths of length at most 12.
    for a in range(16):
        if ((a >> 2) & 1) == ((a >> 3) & 1):
            # m = r = 1 forces F = NOT l. L has to distinguish both values of l.
            continue
        best, count = search(a, size-2)
        print(f'A mask {a:2d}, distinct states {count:6d}, solution <= 12: {best}')
        assert best is None
