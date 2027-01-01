"""Check both ordered Rule 54 circuits of census Theorem 4.7 on all eight triples.

The side message is XOR. The shorter circuit can also use a physical XOR
junction. The separate Lean certificates check the layouts and timing.
"""
if not __debug__:
    raise SystemExit('Run without -O')

from circuit import R as r, M as m, ELL as ell, successors

p, q, both = r & ~m, r | m, r & m
x, left = r ^ m, m ^ ell
y = left & ~p
z = p | y
answer = m ^ (r | ell)
assert not (p & m) and not (p & y) and z & ~both == answer
path = [
    (r, m, left),
    (r, r, m, left),
    (r, r, r, m, left),
    (r, r, r, m, m, left),
    (r, r, r, m, m, m, left),
    (r, r, p, m, m, left),
    (r, r, p, p, m, m, left),
    (r, both, p, m, m, left),
    (r, both, q, m, left),
    (r, both, q, q, m, left),
    (r, x, q, m, left),
    (r, x, x, q, m, left),
    (r, x, x, q, q, m, left),
    (r, x, both, q, m, left),
    (r, x, both, p, left),
    (r, x, both, p, p, left),
    (r, x, both, p, y),
    (r, x, both, z),
    (r, x, answer),
]
for a, b in zip(path, path[1:]):
    assert b in successors(a, True)
print(f'Rule 54 witness checked for all triples in {len(path)-1} operations')


def adjacent_xor(wires, i):
    return wires[:i] + (wires[i] ^ wires[i + 1],) + wires[i + 2:]


# With an XOR junction, recover r and ell on adjacent wires, then combine
# their disjoint contributions. Each entry after the first takes one gate.
short = [
    (r, m, left),
    (r, r, m, left),
    (r, r, m, m, left),
    (r, x, m, left),
    (r, x, x, m, left),
    (r, x, x, x, m, left),
    (r, x, x, x, m, m, left),
    (r, x, x, r, m, left),
    (r, x, x, r, ell),
    (r, x, x, ell & ~r),
    (r, x, answer),
]
assert short[0] == path[0] and short[-1] == path[-1]
xor_positions = {3: 1, 7: 3, 8: 4, 10: 2}
for step, (a, b) in enumerate(zip(short, short[1:]), 1):
    if step in xor_positions:
        assert adjacent_xor(a, xor_positions[step]) == b
    else:
        assert b in successors(a, True)
print(f'Rule 54 witness with XOR checked for all triples in {len(short)-1} operations')
