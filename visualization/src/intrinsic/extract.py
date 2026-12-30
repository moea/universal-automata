"""Export the literal witnesses for intrinsic universality. Run python3 -B visualization/src/intrinsic/extract.py.

The rules dictionary keeps the Lean identifiers for the recorded masks and seams.
The browser converts Wolfram numbers on input and evolves the selected case
directly. Column parity is the low bit of an orientation index.
"""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "data"))
from replay_rotations import read
from replay_tiles import read_certificate

UV = ROOT / "lean/Universal"
PARITIES = [(0, 0), (1, 0), (0, 1), (1, 1)]


def points(mask):
    """Sparse row-major offsets, using exactly the padded Lean stride W+2."""
    result = []
    while mask:
        first = mask & -mask
        result.append(first.bit_length() - 1)
        mask -= first
    return result


def hosts():
    rules, layouts = {}, []
    for file in sorted((UV / 'Tiles').glob('T*.lean')) + [ROOT / 'lean/Theorem252/Data.lean']:
        r, w, g, data = read_certificate(file)

        def seam(axis, i, j):
            # Differences from the empty, blinking or four-phase background.
            # Retain *both* lines to compare the interior to the prescribed seam.
            base = data.get((axis+'0', (i, j)), 0)
            if r == 252:
                signals = [data[axis, (i, j, a)] for a in (0, 1)]
            else:
                signals = [{}, dict(enumerate(data[axis+'1', (i, j)]))]
            return [points(base), *[{t: points(d ^ base) for t, d in s.items() if d}
                                    for s in signals]]

        layout = dict(w=w, g=g, pictures=[
            [points(data['rest', (i, j, 0)]), points(data['rest', (i, j, 1)]),
             points(data['hm', (i, j)]), points(data['vm', (i, j)])]
            for i, j in PARITIES
        ], seams=[seam(axis, i, j) for axis in 'VU' for i, j in PARITIES])
        if layout not in layouts:
            layouts.append(layout)
        rules[r] = layouts.index(layout)
    assert len(rules) == 13
    return rules, layouts


def export():
    masks, names = read(UV / 'CrossingData.lean')
    operations = {k: [[f'{b:043x}' for b in masks[k, i, j]] for i, j in PARITIES]
                  for k in names}
    rules, layouts = hosts()
    data = dict(operations=operations, rules=rules, layouts=layouts)
    return json.dumps(data, separators=(',', ':')) + '\n'


if __name__ == '__main__':
    target = HERE / 'witnesses.json'
    text = export()
    if '--check' in sys.argv:
        if target.read_text() != text:
            raise SystemExit('witnesses.json must be regenerated')
    else:
        target.write_text(text)
    print(f'Intrinsic universality witnesses, {len(text):,} bytes')
