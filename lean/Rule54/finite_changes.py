"""Check 32 additional finite-change witnesses and their catalogue counts.

Run with Python 3 from anywhere in the checkout. Rows start at zero.
A cut after y separates y and y+1. Only the 32 additional classes are
replayed here. The original 50 use the layouts described in the paper.
"""
import csv
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
TRIPLES = list(product(range(2), repeat=3))


def step(n, bit, x, y):
    u, d = bit(x, y-1), bit(x, y+1)
    k = u + d + bit(x-1, y) + bit(x+1, y)
    index = 6 * bit(x, y) + k + (k > 2 or (k == 2 and u == d))
    return (n >> index) & 1


def check(n, w, h, period, cut, inverted, pixel):
    """Check every middle block, phase, source-column residue and input triple.

    One cell/block and one tick, or two cells/block and two ticks.
    The light cone of the middle block is contained in these three blocks.
    """
    assert w in (1, 2) and period in (1, 2, 4) and 0 <= cut < h-1
    boundaries = {}
    for phase, residue in product(range(2), range(period)):
        for l, m, r in TRIPLES:
            def initial(x, y):
                i, j = divmod(x, w)
                assert -1 <= i <= 1
                return pixel(phase, (residue+i) % period, (l, m, r)[i+1], j, y % h)

            def half(x, y):
                return step(n, initial, x, y)

            for j, y in product(range(w), range(h)):
                for tick, f in enumerate((initial, half)[:w]):
                    if y in (cut, cut+1):
                        key = phase, residue, j, y, tick
                        assert boundaries.setdefault(key, f(j, y)) == f(j, y), (n, key)
                value = step(n, initial if w == 1 else half, j, y)
                assert value == pixel(1-phase, residue, m ^ (l | r), j, y), (n, phase, residue, l, m, r, j, y)
            # The detector samples odd source columns in phase zero.
            if phase == 0 and residue in (1 % period, 3 % period):
                assert initial(0, 0) == m ^ inverted, (n, residue)


def single(even, odd):
    def pixel(phase, residue, bit, j, y):
        char = (even, odd)[phase][residue][y]
        return {"a": bit, "A": 1-bit, "0": 0, "1": 1}[char]
    return pixel


def pair(zero, one):
    return lambda p, x, bit, j, y: int((zero, one)[bit][j][y])


def spacer(p, x, bit, j, y):
    row = [27, 15, 30, 28, 28, 28, 15, 19, 19, 19][y]
    return (row >> (4 if j else 2*((p+x) % 2)+bit)) & 1


def new_codes():
    a, b = "a111010", "a010111"
    for hosts, cut, even, odd in [
        ([2709, 2741, 2773, 2805], 3, ["a1a010"], ["a1a010"]),
        ([678, 679, 2726], 2, ["1A00", "a011"], ["A100", "0a11"]),
        ([1368, 1369, 3416], 2, ["1A00", "a011"], ["a011", "1A00"]),
        ([1557, 1589, 1621], 2, ["0A10", "a110"], ["a110", "0A10"]),
        ([2442, 2474, 2506], 2, ["0A10", "a110"], ["A001", "1a01"]),
        ([2717, 2749, 2781, 2813], 2, [a, a, b, b], [b, b, a, a]),
        ([2254], 2, ["AA010", "aa101"], ["AA010", "aa101"]),
        ([1841], 2, ["AA010", "aa101"], ["aa101", "AA010"]),
    ]:
        for n in hosts:
            yield n, 1, len(even[0]), len(even), cut, False, single(even, odd)
    for n in [398, 430, 462, 494]:
        yield n, 2, 6, 1, 1, True, pair(["101010"]*2, ["001000"]*2)
    for n in [902, 934, 966, 998]:
        yield n, 2, 6, 1, 4, True, pair(["111111", "000000"], ["000011", "000000"])
    for n in [1205, 1269]:
        yield n, 2, 10, 2, 4, False, spacer


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    with (HERE / "aliases.csv").open() as f:
        catalogue = {int(row["host"]): row for row in csv.DictReader(f)}

    def counts(hosts):
        classes = {catalogue[n]["class"] for n in hosts}
        numbers = hosts | {int(catalogue[n]["exchange"]) for n in hosts}
        return len(classes), len(numbers)

    census = {n for n, c in catalogue.items() if c["weak_proof"] in ("F", "G")}
    assert counts(census) == (322, 624)
    original = {n for n, c in catalogue.items() if c["weak_proof"] in ("A", "G")}
    original.update([2708, 2716, 2740, 2748, 2772, 2780, 2804, 2812, 3164, 931, 3156])
    assert counts(original) == (50, 98)

    extra = set()
    for n, *code in new_codes():
        assert n not in extra and catalogue[n]["weak_proof"] == "F"
        check(n, *code)
        extra.add(n)
    assert len(extra) == 32 and counts(extra) == (32, 54)
    reps = original | extra
    assert len(reps) == 82 and counts(reps) == (82, 152)
    assert sum(catalogue[n]["strong_status"] == "excluded" for n in reps) == 42
    assert {n for n in reps if catalogue[n]["strong_status"] == "H"} == {453, 461}
    assert sum(catalogue[n]["strong_status"] == "unresolved" for n in reps) == 38
    print("32 additional band codes passed dynamics, readout and boundary checks.")
    print("82 classes and 152 numbered rules, including 42 classes covered by confinement.")


if __name__ == "__main__":
    main()
