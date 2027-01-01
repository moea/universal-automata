"""Check the tiles of the ten rules with wires from the plain data files alone.

Run `python3 -B data/replay_plain.py` from the repository root, with Python 3.10 or
later, NumPy and assertions enabled. The program reads only data/tiles/tiles_*.json
and data/tiles/seams.json, whose formats are described in data/README.md. For each
rule it carries out the 128 runs of Lemma 6.6 of the intrinsic simulation article:
two kinds of tile, four parities, two old output bits and two incoming bits.
"""
from itertools import product
import json
from pathlib import Path

import numpy as np

TILES = Path(__file__).resolve().parent / "tiles"
FILES = {3506: 3824, 3514: 3824, 3504: 3824, 3512: 3824, 3250: 3792, 3258: 3800,
         3256: 3736, 3248: 3728, 3474: 3312, 3482: 3312}
# The cases of a rule number from the least significant bit (Figure 1 of the article).
CASES = ("B0", "S0", "B1", "B2o", "S1", "S2o", "B2a", "B3", "B4", "S2a", "S3", "S4")
ORDER = ("0", "1", "2a", "2o", "3", "4")


def step(grid, table):
    """One step of a two-state isotropic rule. The border of the array is not used."""
    north, south, west, east = (np.roll(grid, *a) for a in ((1, 0), (-1, 0), (1, 1), (-1, 1)))
    count = north + south + west + east
    case = np.where(count < 2, count, np.where(count > 2, count + 1, np.where(north == south, 3, 2)))
    return table[6*grid + case]


def replay(rule, seams):
    data = json.loads((TILES / f"tiles_{FILES[rule]}.json").read_text())
    side, ticks, seams = data["W"], data["G"], seams[str(rule)]
    assert (seams["W"], seams["G"]) == (side, ticks)
    table = np.array([rule >> CASES.index(centre + case) & 1 for centre in "BS" for case in ORDER])

    def seam(direction, i, j, bit, t):
        entry = seams[direction][f"{i % 2}{j % 2}"]
        cells = np.zeros((2, side + 2), dtype=int)
        pictures = entry["pictures"]
        for place, which in pictures[t % len(pictures)] + entry[str(bit)].get(str(t), []):
            cells[which, place] ^= 1
        return cells[:, 1:-1]

    for i, j, kind in product((0, 1), (0, 1), ("pass", "gate")):
        tile = data["tiles"][f"{i}{j}"]
        rest = np.array([[int(c == "#") for c in row] for row in tile["rest"][kind]])

        def picture(h, v):
            grid = rest.copy()
            for row, column in h*tile["h"] + v*tile["v"]:
                grid[row, column] ^= 1
            return grid

        for h, v, a, b in product((0, 1), repeat=4):
            grid = np.zeros((side + 2, side + 2), dtype=int)
            grid[1:-1, 1:-1] = picture(h, v)
            for t in range(ticks + 1):
                # even rows run east and even columns south, so that a bit enters there
                west = seam("vertical", i, j, h if j else a, t)
                east = seam("vertical", i + 1, j, a if j else h, t)
                north = seam("horizontal", i, j, v if i else b, t)
                south = seam("horizontal", i, j + 1, b if i else v, t)
                assert (grid[1:-1, 1] == west[1]).all() and (grid[1:-1, -2] == east[0]).all()
                assert (grid[1, 1:-1] == north[1]).all() and (grid[-2, 1:-1] == south[0]).all()
                if t == ticks:
                    break
                grid[1:-1, 0], grid[1:-1, -1], grid[0, 1:-1], grid[-1, 1:-1] = west[0], east[1], north[0], south[1]
                grid[1:-1, 1:-1] = step(grid, table)[1:-1, 1:-1]
            main, other = (a, b) if i == j else (b, a)
            out = (main & 1 - other,)*2 if kind == "gate" else (0, other)
            assert (grid[1:-1, 1:-1] == picture(*(out if i == j else out[::-1]))).all()
    print(f"rule {rule}: 128 runs of {ticks} steps with side {side}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    histories = json.loads((TILES / "seams.json").read_text())
    for number in FILES:
        replay(number, histories)
