"""Finite facts about the halting word of 304 cells, recomputed from the definitions.

The word shows the terminal for a one with parameter 18, two digits of background
and the train of five particles. This script checks, for the three programs with
the production 98 -> [4],
  * that only the appendant of phase 98 begins with 00001, and where its terminal is;
  * that the program of the interpreter has no single collision of its own at phase 98;
  * the four comparisons of cells that exclude the word during flights;
  * the two collisions of this terminal, step by step.
The absence of the word from all other collisions is not checked here. It is the
subject of interior/. Run:  python3 -B lean/Rule54/terminal.py
Python 3 standard library only.
"""
import contextlib
import io
import runpy
from pathlib import Path

HERE = Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
    compiled = runpy.run_path(str(HERE / "logspace.py"))
emit, stations, ordinary = compiled["emit"], compiled["stations"], compiled["ordinary"]

SHORT = "c" + "7" * 27 + "c7e1f70e1" + "dd" + "ddd".join(["11d11"] * 5)
PREFIX = 285


def cells(digits):
    return [int(b) for h in digits for b in format(int(h, 16), "04b")]


def step(row):
    return [m ^ (l | r) for l, m, r in zip(row, row[1:], row[2:])]


def debits(word):
    """The pairs (d, b) of the bits of an appendant."""
    d = 8
    for b in map(int, word):
        yield d, b
        d += 1 + 9 * b
    assert d == 1241


def check_programs():
    programs = {"interpreter": ordinary, "one counter": compiled["rule"], "two counters": compiled["rule2"]}
    for name, rule in programs.items():
        words = [emit([4] if p == 98 else rule(p)) for p in range(396)]
        assert [p for p, w in enumerate(words) if w.startswith("00001")] == [98]
        assert [p for p, w in enumerate(words) if (12, 1) in debits(w)] == [98]
        bank = [list(stations(w)) for w in words]
        terminal = SHORT[:37]
        found = [(p, k) for p, b in enumerate(bank) for k, s in enumerate(b) if s == terminal]
        assert found == [(98, 2051)]
        counts = [len(b) for b in bank]
        print(f"{name}: {sum(counts)} stations, {sum(counts[:98])} before phase 98. "
              "The terminal occurs once, at station 2051 of phase 98.")


def check_unchanged():
    for name in ("ordinary", "rule", "rule2"):
        rule = compiled[name]
        assert rule(98) == [99]
        pairs = [set(debits(emit(rule(p)))) for p in range(396)]
        assert all(pairs[p] == pairs[151] for p in range(151, 396))
        assert pairs[98] <= pairs[0] | pairs[92] | pairs[151]
        for other in (0, 92, 151):
            assert not pairs[98] <= set().union(*(pairs[p] for p in {0, 92, 151} - {other}))
    print("With 98 -> [99] each bit of phase 98 is also one of phase 0, of phase 92 or of every phase above 150.")


def check_flights():
    w = cells(SHORT)[:PREFIX]
    later = w
    for _ in range(4):
        later = step(later)
    later = [None] * 4 + later
    assert later[152] != w[152] and later[145] != w[149]
    assert later[149] != w[145] and later[157] != w[153]
    print("Flights: cell 152 is not at rest, cell 145 does not move west, cells 149 and 157 do not move east.")


def check_collision(amplitude):
    """All matches of the prefix and of the word before the last of 2048 ticks."""
    anchor, duration = 352, 2048
    incoming = "ddd".join(["11d11"] * amplitude)
    pad = 2 * duration + 80
    row = cells("d" * pad + SHORT[:37] + "d" * (anchor - 37) + incoming + "d" * pad)
    n, code = len(row), int("".join(map(str, row)), 2)
    word = cells(SHORT)
    found = {PREFIX: [], 304: []}
    for s in range(4 * duration):
        for size in found:
            places = (1 << (n - size + 1)) - 1
            for j, bit in enumerate(word[:size]):
                shifted = code >> (size - 1 - j)
                places &= shifted if bit else ~shifted
                if not places:
                    break
            while places:
                low = places & -places
                found[size].append((s, n - size - low.bit_length() + 1 + s - 4 * pad))
                places ^= low
        code = ((code >> 1) ^ (code | (code >> 2))) & ((1 << (n - 2)) - 1)
        n -= 2
    return found


if __name__ == "__main__":
    assert len(SHORT) == 76
    check_programs()
    check_unchanged()
    check_flights()
    assert check_collision(4) == {PREFIX: [], 304: []}
    assert check_collision(16) == {PREFIX: [(1252, 0)], 304: [(1252, 0)]}
    print("The train of 4 particles never shows the word. The train of 16 shows it once, "
          "after 1252 steps, at the first cell of the terminal.")
