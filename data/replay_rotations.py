"""Scalar replay of Lemma 6.5 of the intrinsic simulation article, on 13 by 13 street squares.

Run from the repository root with Python 3.10 or later. Pass a path to
CrossingData.lean to check another data set. For each operation, this checks
both the supplied four orientations and a replacement obtained by rotating
only the supplied even-even triple. These two families can differ internally.
This checker uses Python integers as a file format only. Evolution is cellwise.
"""
from argparse import ArgumentParser
from ast import literal_eval
from itertools import product
from pathlib import Path
import re

OPERATIONS = {
    "cross": lambda a, b: (a, b),
    "forkA": lambda a, b: (a, a),
    "forkB": lambda a, b: (b, b),
    "andA": lambda a, b: (a & b, b),
    "andB": lambda a, b: (a, a & b),
    "joinA": lambda a, b: (a | b, 0),
    "joinB": lambda a, b: (0, a | b),
    "onlyA": lambda a, b: (a, 0),
    "onlyB": lambda a, b: (0, b),
    "turnA": lambda a, b: (b, 0),
    "turnB": lambda a, b: (0, a),
    "vetoA": lambda a, b: (a & (1 - b), b),
    "vetoB": lambda a, b: (a, b & (1 - a)),
}
# Clockwise quarter turns send (i, j) to (j, 1 - i).
ORIENTATIONS = [(0, 0), (0, 1), (1, 1), (1, 0)]
SITES = tuple(product(range(13), repeat=2))


def read(path, generators_only=False):
    text = path.read_text()
    rows = re.findall(r"\|\s*\.(\w+),\s*(false|true),\s*(false|true)\s*=>\s*(\([^()]+\))", text)
    masks = {}
    for op, i, j, triple in rows:
        if generators_only and (i, j) != ("false", "false"):
            continue
        key = (op, int(i == "true"), int(j == "true"))
        assert key not in masks, key
        masks[key] = literal_eval(triple)
        assert len(masks[key]) == 3 and all(0 <= n < (1 << 169) for n in masks[key])
    names = {op for op, _, _ in masks}
    assert names == set(OPERATIONS), names
    assert len(masks) == (1 if generators_only else 4) * len(names)
    return masks, list(OPERATIONS)


def rotate(kinds, horizontal, vertical):
    def clockwise(mask):
        return sum(1 << (13*x + 12-y) for x, y in SITES if mask >> (13*y+x) & 1)
    return clockwise(kinds), clockwise(vertical), clockwise(horizontal)


def check(masks, op, i, j):
    kinds, rest_h, rest_v = masks
    # The storage fork in the two-wave construction uses this north exit.
    if (i, j, op) == (1, 0, "forkA"):
        assert kinds >> 6 & 1

    def shown(p, q):
        east_west = p << (13*6 + (0 if j else 12))
        north_south = q << (13*(0 if i else 12) + 6)
        h = rest_h ^ east_west ^ (north_south if i != j else 0)
        v = rest_v ^ north_south ^ (east_west if i == j else 0)
        return h, v

    def exits(h, v, p, q):
        for line in range(13):
            col = 0 if (line+j) % 2 else 12
            row = 0 if (line+i) % 2 else 12
            assert h >> (13*line + col) & 1 == (p if line == 6 else 0)
            assert v >> (13*row + line) & 1 == (q if line == 6 else 0)

    for p, q, a, b in product((0, 1), repeat=4):
        h, v = shown(p, q)
        for tick in range(21):
            exits(h, v, p if tick == 0 else 0, q if tick == 0 else 0)
            old_h, old_v = h, v
            h = v = 0
            for x, y in SITES:
                px = x+1 if (y+j) % 2 else x-1
                py = y+1 if (x+i) % 2 else y-1
                row = old_h >> (13*y+px) & 1 if 0 <= px < 13 else (tick == 0 and y == 6 and a)
                col = old_v >> (13*py+x) & 1 if 0 <= py < 13 else (tick == 0 and x == 6 and b)
                main_row = (i+j+x+y) % 2 == 0
                if kinds >> (13*y+x) & 1:
                    row = col = (row and not col) if main_row else (col and not row)
                elif main_row:
                    row = 0
                else:
                    col = 0
                h |= row << (13*y+x)
                v |= col << (13*y+x)
        rule = OPERATIONS[op]
        bits = rule(a, b) if i == j else rule(b, a)[::-1]
        assert (h, v) == shown(*bits), (op, i, j, p, q, a, b, bits)
        exits(h, v, *bits)


def run(path, generators_only=False):
    if not __debug__:
        raise SystemExit("Run without -O so assertions are checked.")
    supplied, names = read(path, generators_only)
    rotated = {}
    for op in names:
        triple = supplied[op, 0, 0]
        for i, j in ORIENTATIONS:
            rotated[op, i, j] = triple
            triple = rotate(*triple)
        assert triple == supplied[op, 0, 0]
    if generators_only:
        # Rotation preserves distinctness, silence and reset. Check the extra
        # condition on the north exit of the rotated storage fork separately.
        assert rotated["forkA", 1, 0][0] >> 6 & 1
        families = [("even-even", supplied)]
        orientations = [(0, 0)]
    else:
        families = [("supplied", supplied), ("rotated", rotated)]
        orientations = ORIENTATIONS
    for title, cases in families:
        for i, j in orientations:
            assert len({cases[op, i, j][0] for op in names}) == len(names)
            for op in names:
                check(cases[op, i, j], op, i, j)
        print(f"{title}: {len(names)} operations, {len(cases)*16} runs passed, all kind masks distinct within each orientation")
    if not generators_only:
        print("Triples changed by rotation:", sum(supplied[key] != rotated[key] for key in supplied), "of", len(supplied))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, nargs="?", default=Path("lean/Universal/CrossingData.lean"))
    parser.add_argument("--generators-only", action="store_true",
                        help="check only the 13 even-even triples (208 runs) using quarter-turn symmetry")
    args = parser.parse_args()
    run(args.source, args.generators_only)
