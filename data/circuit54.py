"""Run beside circuit.py. Abstract 18-operation Rule 54 circuit
in the ordered planar model. The side message is XOR instead of AND.
This is not a physical layout or timing certificate for a planar rule.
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
