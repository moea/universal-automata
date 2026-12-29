"""Finite tests for Logspace.md. Run from any directory with Python 3.10+.

This is a test of the proposed loader and the modified station bank.
It does not simulate the physical CA. Nothing is generated or overwritten.
"""
from collections import Counter, deque
from contextlib import redirect_stdout
from io import StringIO
from itertools import islice, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to check assertions.")

with redirect_stdout(StringIO()):
    source = run_path(str(Path(__file__).with_name("phase.py")))
ordinary = source["prod"]

# Reclaim 17 duplicate letters while retaining the marker at code 98.
FOLD = {18: 8, 19: 9, 20: 10, 39: 29, 40: 30, 46: 9, 47: 10,
        56: 49, 57: 50, 58: 48, 59: 49, 60: 50, 69: 26,
        70: 27, 78: 68, 79: 26, 80: 27}
H, J, V, U, L, W, A, C, Z, B, D, P, I, F, R, E, T = FOLD
LOAD = {
    H: [V, V], J: [0, 1], V: [H, J],
    U: [W, W], L: [2, 2], W: [U, L],
    A: [B, D], C: [D, B, Z], Z: [], B: [A, Z], D: [C, Z],
    P: [I, F], I: [P, Z], F: [P, Z, R, E],
    R: [T, T], E: [3, 3], T: [R, E, R, E],
}


def fold(i):
    return FOLD.get(i, i)


def rule(i):
    return LOAD[i] if i in LOAD else list(map(fold, ordinary(i)))


def check_table():
    for i in range(151):
        assert fold(i) not in LOAD
        assert rule(fold(i)) == list(map(fold, ordinary(i)))
        assert (i == 98) == (fold(i) == 98)
        assert len(rule(i)) <= 4 and all(0 <= j < 151 for j in rule(i))
    print("All 151 source productions commute with folding. Marker 98 is preserved.")


def stream(bits):
    return [x for b in bits for x in ((C if b else A), Z)]


def loading(x, y, left, right):
    return ([H, J] + [U, L] * left + [0, 0] + stream(x) + [P, Z] +
            [R, E] * right + stream(y))


def sweep(row):
    """Literal deletion of pairs, including a pair straddling the old tail."""
    q = deque(row)
    for _ in range((len(row) + 1) // 2):
        a = q.popleft()
        q.popleft()
        assert a != 98
        q.extend(rule(a))
    return list(q)


def prefix(bits):
    out = []
    running = 0
    for b in bits:
        running ^= b
        out.append(running)
    return out


def preload(bits):
    """Place big-endian output bits on the stream via the Pascal inverse."""
    n = len(bits)
    assert n > 0 and n & (n - 1) == 0
    return [sum(bits[-1-j] for j in range(k+1) if j & k == j) % 2
            for k in reversed(range(n))]


def check_start(bits, left):
    n = len(bits)
    x = preload(bits)
    vec = x + [1-b for b in x]
    row = loading(x, vec[n:], left, 0)
    right = 0
    for t, bit in enumerate(bits, 1):
        vec = prefix(vec)
        assert vec[n-1] == bit and vec[-1] == (t == n)
        right = 2*right + bit
        row = sweep(sweep(row))
        assert row == loading(vec[:n], vec[n:], left, right)[int(t == n):]
    assert sweep(row) == [1] + [2, 2]*left + [0, 0] + [3, 3]*right


def check_streams():
    for n in (1, 2, 4, 8):
        for bits in product((0, 1), repeat=n):
            for left in (0, 1, 3):
                check_start(bits, left)
    print("834 complete loader runs passed, with every intermediate pair of sweeps checked.")
    # Linearity allows a basis test without allocating exponential counters.
    for n in (16, 32, 64, 128):
        for i in range(n+1):
            bits = [int(i == j) for j in range(n)]
            x = preload(bits)
            vec = x + [1-b for b in x]
            for t, bit in enumerate(bits, 1):
                vec = prefix(vec)
                assert vec[n-1] == bit and vec[-1] == (t == n)
    print("Zero and basis-vector stream tests passed at widths 16, 32, 64 and 128.")


def emit(w):
    r = 1 + 23*(4-len(w))
    word = "".join("0"*x + "1" + "0"*(197-x) for x in w)
    word += ("1"*max(0, r-47)).zfill(198) + ("1"*min(47, r)).zfill(198)
    assert len(word) + 9*word.count("1") == 1233 and word[-1] == "1"
    return word


def stations(word):
    """Stream the subtractors, masks and terminators in encounter order."""
    d, low = 8, 1242
    for i, bit in enumerate(word):
        debit = low - (1 if bit == "0" else 4)
        assert debit == 0 or debit >= 3
        if debit:
            yield from ("c7c3f77777ef" for _ in range(debit//3 - 1))
            yield ("c7c3f77777ef", "c71f870eee1", "c71dc77ef")[debit % 3]
        yield "c7ee1f877e1" if bit == "0" else "f8" + "7"*18 + "e1"
        h = 2 if i+1 == len(word) else 6
        s = h+d
        yield "f" + "7"*(2*s-2) + "e1c7ef" if bit == "0" else "c" + "7"*(2*s-9) + "c7e1f70e1"
        d += 1 if bit == "0" else 10
        low = 1241 - h - d
    assert d == 1241


def check_program():
    for p in range(396):
        assert emit(ordinary(p)) == source["word"](p)
    # Save only the queried station and the possible offsets in the next phase.
    k = 106009
    counts, samples = [], []
    for p in range(396):
        bank = stations(emit(rule(p)))
        assert next(bank) == "c7c3f77777ef"
        sample = next(islice(bank, k-1, k), None)
        if sample is None:
            # The generator exhausted this batch. Recount from its beginning.
            counts.append(sum(1 for _ in stations(emit(rule(p)))))
        else:
            counts.append(k + 1 + sum(1 for _ in bank))
        samples.append(sample)
    for p, sample in enumerate(samples):
        if sample is None:
            delta = k - counts[p]
            samples[p] = next(islice(stations(emit(rule((p+1) % 396))), delta, delta+1))
    assert sum(counts) == 56933154 and sum(counts[:98]) == 20864914
    assert Counter(samples)["c7c3f77777ef"] == 393
    assert [p for p,w in enumerate(samples) if not (int(w[2], 16) & 4)] == [98]
    assert samples[98] == "c71dc77ef"
    print("Modified bank has", sum(counts), "slots. Phase 98 starts at", sum(counts[:98]))
    print("Exceptional stations at index", k, [(p,w) for p,w in enumerate(samples) if w != "c7c3f77777ef"])
    print("Only phase 98 has bit 9 clear.")

    # The compact seed also works with a short marker. Only one batch changes.
    combined = counts.copy()
    combined[98] = sum(1 for _ in stations(emit([4])))
    assert rule(98) == [99] and counts[98] == 165819 and combined[98] == 165534
    assert sum(combined) == 56932869 and sum(combined[:98]) == 20864914
    for p in range(396):
        batch = stations(emit([4] if p == 98 else rule(p)))
        marker = next(islice(batch, 2049, 2050))
        assert marker == ("c71f870eee1" if p == 98 else "c7c3f77777ef")
        assert (int(marker[2], 16) & 8 == 0) == (p == 98)
    print("Combined bank has", sum(combined), "slots. Only phase 98 has bit 8 clear at station 2049.")


if __name__ == "__main__":
    check_table()
    check_streams()
    check_program()
