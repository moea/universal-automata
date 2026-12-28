"""Replay Péter Naszvadi's 11 April 2021 Rule 110 stripe on the six-lane cylinder.
https://conwaylife.com/forums/viewtopic.php?p=128058#p128058

Optionally pass the original Rule 110 RLE file for exact comparison.
Use --export PATH to regenerate the finite Rule 54 cylinder for Golly.
Use --export-two PATH for the smaller Rule 54 layout with two added sites.
Both Rule 54 experiments use eight lanes and begin at time zero.
They check finite traces. The Lean construction uses the same marker, with
its first seam between X=3 and X=4, on an infinite half-plane.
"""
import argparse
from ast import literal_eval
from pathlib import Path
import re

DATA = Path(__file__).resolve().parent
FINITE = DATA.parent / "lean" / "Universal" / "Stripe81" / "Finite.lean"
TWO_FINITE = FINITE.with_name("TwoFinite.lean")
EXAMPLE = DATA / "stripe81-54.rle"

# Original 128-wide, 64-high component, indexed by y with x increasing right.
base = {
    0: [59], 1: [60, 75, 82], 2: [20, 74, 83, 90, 98],
    3: [9, 21, 29, 53, 89, 99, 109], 4: [8, 28, 54, 108],
    5: [67, 68, 76, 77], 6: [42, 43, 67, 68, 76, 77], 7: [42, 43],
    10: [54], 11: [35, 53], 12: [1, 2, 28, 34], 13: [1, 2, 12, 27],
    14: [13], 17: [20, 21, 34, 72, 99, 108], 18: [20, 21, 35, 71, 100, 107],
    23: [13, 20, 42], 24: [14, 21, 41], 29: [7, 11, 12], 30: [6, 11, 12],
    34: [6, 20], 35: [7, 21, 58], 36: [59], 38: [83, 89], 39: [84, 88],
}
# Rule 54 change, again keyed by y. The input marker is unchanged.
additions = {20: [49], 22: [30], 32: [40]}
BITS = (1, 0, 0, 0, 0, 0)
DE_BRUIJN = (0, 0, 0, 1, 0, 1, 1, 1)
PAD = 8  # Bit j in a packed physical row represents x = j - PAD.


def start(bits=BITS, use54=False):
    extra = additions if use54 else {}
    # Rule 110 reproduces the full posted pattern. For Rule 54 all six
    # readout cones fit in the first 31 components (X <= 772 + 3100).
    copies = 31 if use54 else 61
    component = [sum(1 << (PAD + 128*k + x)
                     for k in range(copies) for x in base.get(y, []) + extra.get(y, []))
                 for y in range(64)]
    rows = component * len(bits)
    for i, bit in enumerate(bits):
        # 2x3 marker in every lane, one extra pixel for a 1.
        for y in (2, 3, 4):
            rows[64*i + y] |= (3 + 4*(y == 3)*bit) << PAD
    return rows


def compare_layout():
    source = FINITE.read_text()
    assert re.search(r'^def host := Rule\.ofNat 81$', source, re.M)
    for name, tile in [('layout', base), ('additions', additions)]:
        rhs = re.search(rf'^def {name} : [^\n]+:=\s*(\[.*?\])\s*$', source, re.M | re.S)
        assert rhs and literal_eval(rhs[1]) == list(tile.items()), f"Different Lean {name}"
    two = re.search(r'Stripe.layout \+\+ \((\[.*?\]) : List', TWO_FINITE.read_text())
    assert two and literal_eval(two[1]) == [(y, xs) for y, xs in additions.items() if y != 32]
    print("Component and both sets of additions match Finite.lean and TwoFinite.lean.")


def rle54(rows, two=False):
    """Encode the Rule 54 example, wrapping only between complete RLE tokens."""
    header = """#C Rule 54 in planar rule 81. Eight lanes on a cylinder.
#C Based on Peter Naszvadi's Rule 110 stripe, 11 April 2021.
#C https://conwaylife.com/forums/viewtopic.php?p=128058#p128058
#C Added live sites per component (X,Y) = (30,22), (49,20), (40,32).
#C Input 00010111 from top to bottom. Golly QuickLife, start at t=0.
#C For k=0..6 at t=516*k+4, read X=128*k+4, Y=64*i+3, i=0..7.
#C Coordinates relative to the top left of the initial live bounds.
x = 3950, y = 488, rule = B03/S0V:T0,512
"""
    if two:
        header = header.replace(", (40,32).", ".")
    tokens = []
    previous = 0
    for y, row in enumerate(rows):
        if not row:
            continue
        if y > previous:
            tokens.append(('' if y-previous == 1 else str(y-previous)) + '$')
        previous = y
        bits = bin(row >> PAD)[2:][::-1]
        for run in re.findall(r'0+|1+', bits):
            tokens.append(('' if len(run) == 1 else str(len(run))) + 'bo'[int(run[0])])
    lines = []
    line = ''
    for token in tokens + ['!']:
        if len(line) + len(token) > 70:
            lines.append(line)
            line = ''
        line += token
    return header + '\n'.join(lines + [line]) + '\n'


def compare_rle(path, expected):
    # Accept a credit line above the header with or without a leading #C.
    lines = [line for line in path.read_text().splitlines() if not line.lstrip().startswith('#')]
    first = next(i for i, line in enumerate(lines) if re.match(r'\s*x\s*=', line, re.I))
    width = max(expected).bit_length() - PAD
    height = max(i for i, row in enumerate(expected) if row) + 1
    period = len(expected)
    header, data = ''.join(''.join(lines[first:]).split()).lower().split(f':t0,{period}', 1)
    assert header == f'x={width},y={height},rule=b03/s0v' and data.endswith('!')
    rows = [0] * period
    x = y = end = 0
    for token in re.finditer(r'(\d*)([ob$])', data[:-1]):
        assert token.start() == end
        end = token.end()
        n = int(token[1] or 1)
        assert n > 0
        if token[2] == '$':
            y += n
            x = 0
        else:
            assert y < height and x + n <= width
            if token[2] == 'o':
                rows[y] |= ((1 << n) - 1) << (PAD + x)
            x += n
    assert end == len(data) - 1 and rows == expected, "Different RLE content"
    print(f"All {width} x {height} input cells match {path.name}.")
    return rows


def advance(rows, phase, mask):
    # Radius one. Drop the rightmost column each tick to stay inside the
    # known past cone. On the left verify the alternating exterior inductively.
    out = []
    for y, c in enumerate(rows):
        assert c & 1 == phase
        w, e, n, s = (c << 1) | phase, c >> 1, rows[y-1], rows[(y+1) % len(rows)]
        three = ((w ^ e) & n & s) | ((n ^ s) & w & e)
        # B03/S0V: always live with no neighbours, otherwise only born with three.
        out.append((~(w | e | n | s) | (~c & three)) & mask)
    return out


def frames(initial, rounds):
    last = 516*rounds + 4
    mask = (1 << (PAD + 128*rounds + 5 + last)) - 1
    rows = [c & mask for c in initial]
    yield 0, rows
    for t in range(last):
        mask >>= 1
        rows = advance(rows, t % 2, mask)
        yield t + 1, rows


def neighborhoods(a):
    # Physical lane i represents ECA site -i, reversing left and right.
    return tuple(4*a[(i+1) % len(a)] + 2*a[i] + a[i-1] for i in range(len(a)))


def replay(rounds=6):
    hits = {}
    expected = BITS

    def read(x):
        return tuple((rows[64*i+3] >> (PAD + x)) & 1 for i in range(6))

    print('Rule 110, original stripe')
    print(' k    t1    X1     t2    X2  lanes at both probes')
    for t, rows in frames(start(), rounds):
        if t % 2 == 0:
            for k in range(1, rounds + 1):
                if k not in hits and any(read(128*k)):
                    hits[k] = t
        if t == 1024:
            assert read(256) == read(258) == (0,)*6
            assert expected == (1, 1, 1, 0, 0, 0)
            print('At t=1024, both X=256 and X=258 show 000000. Generation 2 requires 111000.')
        k, phase = divmod(t, 516)
        if phase in (0, 4):
            x = 128*k + (2 if phase == 0 else 4)
            got = read(x)
            assert got == expected, (k, t, x, got, expected)
        if phase == 4:
            print(f"{k:2} {t-4:5} {x-2:5}  {t:5} {x:5}  {''.join(map(str, got))}")
            expected = tuple((110 >> j) & 1 for j in neighborhoods(expected))

    assert hits == {k: 516*k - 4 for k in range(1, rounds + 1)}, hits
    print("First even hits at X=128k:", *hits.values())
    print("512 ticks to the first hit, then 516 apart, despite the reported period 512.")


def replay54(initial, rounds=6, two=False):
    expected = DE_BRUIJN
    assert sorted(neighborhoods(expected)) == list(range(8))
    print("Rule 54,", "two" if two else "three", "additions per component")
    print(" k   time     X  lanes")
    for t, rows in frames(initial, rounds):
        k, phase = divmod(t, 516)
        if phase == 4:
            x = 128*k + 4
            got = tuple((rows[64*i+3] >> (PAD + x)) & 1 for i in range(len(expected)))
            assert got == expected, (k, t, x, got, expected)
            print(f"{k:2} {t:5} {x:5}  {''.join(map(str, got))}")
            expected = tuple((54 >> j) & 1 for j in neighborhoods(expected))


def two_additions(initial):
    """Remove the third addition everywhere, retaining caps and markers."""
    # Remove that site in each copy of the component in the eight-lane RLE.
    trial = initial.copy()
    mask = sum(1 << (PAD + x) for x in range(40, max(initial).bit_length() - PAD, 128))
    for y in range(32, len(trial), 64):
        assert trial[y] & mask == mask
        trial[y] ^= mask
    return trial


def compare_seam(initial, trial):
    """The two valid layouts have different seams despite the same readout."""
    triples = neighborhoods(DE_BRUIJN)
    assert triples[7] == 0b011
    expected = tuple((54 >> j) & 1 for j in triples)
    # Use the cone for generation two so X=131 remains available at tick 521.
    for (t, full), (_, pair) in zip(frames(initial, 2), frames(trial, 2)):
        if t == 520:
            for rows in (full, pair):
                assert tuple((rows[64*i+3] >> (PAD+132)) & 1 for i in range(8)) == expected
        if t == 521:
            assert (full[451] >> (PAD+131)) & 1 == 1
            assert (pair[451] >> (PAD+131)) & 1 == 0
            print("Omitting (40,32) preserves the tick 520 readout but changes "
                  "the seam at (131,451) from 1 to 0 at tick 521.")
            return


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('rle', type=Path, nargs='?', help='optional original Rule 110 pattern')
    parser.add_argument('--export', type=Path, metavar='PATH', help='write the Rule 54 pattern')
    parser.add_argument('--export-two', type=Path, metavar='PATH',
                        help='write the Rule 54 pattern with two additions')
    parser.add_argument('--check-only', action='store_true', help='skip the simulations')
    args = parser.parse_args()
    if not __debug__:
        parser.error('Run with assertions enabled')
    compare_layout()
    if args.rle:
        compare_rle(args.rle, start())
    sample = start(DE_BRUIJN, use54=True)
    small = two_additions(sample)
    if args.export_two:
        args.export_two.write_text(rle54(small, two=True), encoding='ascii')
        small = compare_rle(args.export_two, small)
    if args.export:
        args.export.write_text(rle54(sample), encoding='ascii')
    decoded = compare_rle(args.export or EXAMPLE, sample)
    if not args.check_only:
        replay()
        replay54(decoded)
        replay54(small, two=True)
        compare_seam(decoded, small)
