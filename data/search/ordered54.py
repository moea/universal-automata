"""Breadth-first lower bounds for the two ordered Rule 54 circuits.

Run normally with Python 3. The witnesses are checked by data/circuit54.py.
Same terminals and restrictions as data/circuit.py, with the target changed.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from circuit import R, M, ELL, evaluate, successors


def expand(wires, split, xor):
    yield from successors(wires, split)
    if xor:
        for i, (x, y) in enumerate(zip(wires, wires[1:])):
            yield wires[:i] + (x ^ y,) + wires[i+2:]


def search(mask, xor, limit):
    initial = (R, M, evaluate(mask, M, ELL))
    target = (R, evaluate(mask, R, M), M ^ (R | ELL))
    front = {initial}
    seen = set(front)
    for depth in range(limit + 1):
        assert target not in front, (mask, xor, depth)
        if depth == limit:
            return len(seen)
        following = set()
        for state in front:
            # Every excess wire costs at least one further operation.
            split = len(state) + 1 - len(target) <= limit - depth - 1
            following.update(expand(state, split, xor))
        front = following - seen
        seen.update(front)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    for xor, limit in [(True, 8), (False, 16)]:
        for mask in range(16):
            # At r=0 both rows A(m,0), A(m,1) must distinguish the last bit.
            if any((mask >> shift) & 3 in (0, 3) for shift in (0, 2)):
                continue
            count = search(mask, xor, limit)
            print(f'XOR={xor}, mask={mask}, no solution through {limit}, '
                  f'{count:,} distinct states', flush=True)
