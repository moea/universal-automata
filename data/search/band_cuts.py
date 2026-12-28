"""Test one band argument for all 43 direct finite-change constructions.

Uses the repository's step and finite-change fixtures. At a cut, require
both interface rows to be independent of the input at every physical tick.
This condition permits stacking independent bands with common phase.
"""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean/Rule54"))
from finite_changes import check, new_codes, pair, single, step


def window3156():
    # Row 1 is a function of three source bits. Five suffice for its update.
    boundary = {}
    for a in product(range(2), repeat=5):
        def picture(x, y):
            l, m, r = a[x+1:x+4]
            return (m, (1-m) & (l | r), 1, 1, 0)[y % 5]

        l, m, r = [a[i] ^ (a[i-1] | a[i+1]) for i in (1, 2, 3)]
        assert picture(0, 0) == a[2]
        for y, v in enumerate((m, (1-m) & (l | r), 1, 1, 0)):
            if y in (2, 3):
                assert boundary.setdefault(y, picture(0, y)) == picture(0, y)
            assert step(3156, picture, 0, y) == v


def main():
    if not __debug__:
        raise SystemExit('Run without -O')
    verified = {3156}
    window3156()
    for n, *args in new_codes():
        check(n, *args)
        verified.add(n)
    for n in (2708, 2716, 2740, 2748, 2772, 2780, 2804, 2812):
        check(n, 1, 5, 1, 3, False, single(["a1a00"], ["a1a00"]))
        verified.add(n)
    for n, other in [(3164, "aA1100"), (931, "Aa0011")]:
        check(n, 1, 6, 1, 4, False, single(["aA1100"], [other]))
        verified.add(n)
    assert len(verified) == 43
    print("All 43 direct band checks passed.")

    # One longer but more widely applicable code already in Table 3.
    p, q = "a111010", "a010111"
    column = single([p,p,q,q], [q,q,p,p])
    matching = set()
    for n in range(4096):
        try:
            check(n, 1, 7, 4, 2, False, column)
        except AssertionError:
            continue
        matching.add(n)
    assert matching == {n for n in range(4096) if (n & 3990) == 2708}
    assert len(matching) == 16 and matching <= verified
    print("PPQQ -> QQPP with cut 2 works for exactly", sorted(matching))

    # Verify an alternative shorter period for one member of a family.
    # Only test the dynamics and readout. No assertion of a cut at this height.
    for l, m, r in product(range(2), repeat=3):
        pixel = pair(["11111","00000"], ["01000","00000"])
        def plane(x, y):
            i, j = divmod(x, 2)
            return pixel(0, 0, (l,m,r)[i+1], j, y%5)
        def half(x, y):
            return step(966, plane, x, y)
        assert plane(0,0) == 1-m
        for j, y in product(range(2), range(5)):
            assert step(966, half, j, y) == pixel(0, 0, m ^ (l|r), j, y)
    print("966 also works with period five for the direct readout.")


if __name__ == '__main__':
    main()
