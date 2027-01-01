"""Write the seam histories of the tiles in a plain format, or compare the file with the Lean data.

Run from the repository root with Python 3.10 or later.
  python3 -B data/export_seams.py          writes data/tiles/seams.json
  python3 -B data/export_seams.py --check  compares it with lean/Universal/Tiles and
                                           lean/Theorem252/Data.lean
data/README.md describes the format.
"""
from argparse import ArgumentParser
from itertools import product
import json
from pathlib import Path

from replay_tiles import PARTICLE_RULES, read_certificate
import sys

sys.path.append("papers")
import wolfram  # noqa: E402

ROWS = {"vertical": "V", "horizontal": "U"}


def history(rule, size, ticks, tab, axis, i, j, signal):
    """The cells of one seam as an integer for each step, as in replay_tiles.replay."""
    stride = size + 2
    if rule == 252:
        phases, moves = tab[axis, "bg"], tab[axis, (i, j, signal)]
    elif rule in PARTICLE_RULES:
        full = sum(1 << p for p in cells(axis, size))
        phases, moves = [0, full], dict(enumerate(tab[axis + "1", (i, j)])) if signal else {}
    else:
        phases, moves = [tab[axis + "0", (i, j)]], dict(enumerate(tab[axis + "1", (i, j)])) if signal else {}
    assert all(0 <= t <= ticks for t in moves)
    return phases, {t: m for t, m in sorted(moves.items()) if m}, stride


def cells(axis, size):
    """Bit numbers of the seam: two columns or two rows of size + 2 cells, without the corners
    for the alternating backgrounds."""
    stride = size + 2
    if axis == "V":
        return [y*stride + x for y in range(1, size + 1) for x in (0, 1)]
    return [y*stride + x for y in (0, 1) for x in range(1, size + 1)]


def place(bits, axis, stride):
    """Pairs [position along the seam, side], both from zero, of the set bits."""
    out = []
    while bits:
        low = bits & -bits
        y, x = divmod(low.bit_length() - 1, stride)
        out.append([y, x] if axis == "V" else [x, y])
        bits -= low
    assert all(0 <= p < stride and side in (0, 1) for p, side in out)
    return sorted(out)


def export():
    files = sorted(Path("lean/Universal/Tiles").glob("T*.lean")) + [Path("lean/Theorem252/Data.lean")]
    assert len(files) == 13
    table = {}
    for file in files:
        rule, size, ticks, tab = read_certificate(file)
        entry = {"identifier": rule, "W": size, "G": ticks}
        for name, axis in ROWS.items():
            entry[name] = {}
            for i, j in product((False, True), repeat=2):
                seam = {}
                for signal in (False, True):
                    phases, moves, stride = history(rule, size, ticks, tab, axis, i, j, signal)
                    seam["pictures"] = [place(p, axis, stride) for p in phases]
                    seam[str(int(signal))] = {str(t): place(m, axis, stride) for t, m in moves.items()}
                entry[name][f"{int(i)}{int(j)}"] = seam
        table[str(wolfram.from_lean(rule))] = entry
    return table


def dump(table):
    parts = [f"{json.dumps(rule)}: {json.dumps(entry, separators=(',', ':'))}" for rule, entry in table.items()]
    return "{\n" + ",\n".join(parts) + "\n}\n"


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--check", action="store_true")
    target = Path("data/tiles/seams.json")
    text = dump(export())
    if parser.parse_args().check:
        if target.read_text() != text:
            raise SystemExit("seams.json differs from the Lean data")
        print("seams.json agrees with the Lean data")
    else:
        target.write_text(text)
        print(f"{target}: {len(text)} bytes")
