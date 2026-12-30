"""Whole-picture tests for the two experimental tori in §12 of the intrinsic universality article.

Run with Python 3.10 or later. Rows occupy consecutive bits, low bit first.
The ring and Life examples each test one target generation, including reset.
"""
import json
from pathlib import Path
import re


DATA = Path(__file__).resolve().parent / "not-proved"


def pack(rows):
    return int("".join(rows)[::-1], 2)


def advance(rows, ticks, *, check_s0):
    """Evolve rule 3824, checking the entries in which other hosts differ.

    The ring also works for 3832 if B2o is never queried. For the Life block,
    3760 and 3768 additionally require that S0 is never queried.
    """
    w, h = len(rows[0]), len(rows)
    assert all(len(row) == w for row in rows)
    mask = (1 << (w * h)) - 1
    first = mask // ((1 << w) - 1)
    last = first << (w - 1)
    state = pack(rows)
    for tick in range(ticks):
        n = ((state << w) & mask) | (state >> (w * (h - 1)))
        s = (state >> w) | ((state & ((1 << w) - 1)) << (w * (h - 1)))
        e = ((state & (mask ^ first)) >> 1) | ((state & first) << (w - 1))
        west = ((state & (mask ^ last)) << 1) | ((state & last) >> (w - 1))
        ns, ew = n & s, e & west
        opposite = (ns & ~(e | west)) | (ew & ~(n | s))
        if opposite & ~state:
            raise ValueError(f"B2o used at tick {tick}")
        if check_s0 and state & ~(n | s | e | west):
            raise ValueError(f"S0 used at tick {tick}")
        adjacent = (n ^ s) & (e ^ west)
        three_or_more = (ns & (e | west)) | (ew & (n | s))
        state = (state & ~adjacent) | three_or_more
    return state


def life():
    data = json.loads((DATA / "life-block.json").read_text())
    side, ticks = data["W"], data["G"]
    assert (side, ticks) == (384, 5472)
    reg = data["register"]
    block = [list(row.replace(".", "0").replace("#", "1")) for row in data["grid"]]
    assert len(block) == side and all(len(row) == side for row in block)

    def picture(status):
        result = [row.copy() for row in block]
        for (row, col), dead, bit in zip(reg["cells"], reg["dead_cell"],
                                         reg[status + "_cell"], strict=True):
            assert int(block[row][col]) == dead
            result[row][col] = str(bit)
        return ["".join(row) for row in result]

    templates = [picture(s) for s in ("dead", "live")]

    def encode(pattern):
        return ["".join(templates[int(z)][i] for z in row)
                for row in pattern for i in range(side)]

    start = ["0100", "0010", "1110", "0000"]

    def update(x, y):
        count = sum(int(start[(y+j) % 4][(x+i) % 4])
                    for i in (-1, 0, 1) for j in (-1, 0, 1) if i or j)
        return "1" if count == 3 or (count == 2 and start[y][x] == "1") else "0"

    target = ["".join(update(x, y) for x in range(4)) for y in range(4)]
    result = advance(encode(start), ticks, check_s0=True)
    difference = (result ^ pack(encode(target))).bit_count()
    print(f"Life 4×4 {start} → {target}, mismatches after {ticks} ticks: {difference}")
    assert not difference


def ring():
    lines = (DATA / "ring110_20_3832.rle").read_text().splitlines()
    body = "".join(lines[4:])
    assert re.fullmatch(r"(?:[0-9]*[bo]|[$])+!", body)
    rows = ["".join(str(int(c == "o")) * int(n or "1")
                    for n, c in re.findall(r"([0-9]*)([bo])", row))
            for row in body[:-1].split("$")]
    assert len(rows) == 416 and all(len(row) == 20 * 471 for row in rows)
    # Recover zero and one from the two odd-indexed blocks at 1 and 13.
    templates = {bit: [row[471*i:471*(i+1)] for row in rows]
                 for bit, i in (("0", 1), ("1", 13))}
    assert templates["0"] != templates["1"]

    def encode(bits):
        blocks = [templates[z] if i % 2 else reversed(templates[z])
                  for i, z in enumerate(bits)]
        return ["".join(row) for row in zip(*blocks, strict=True)]

    start = "00000000000001000100"
    assert encode(start) == rows
    target = "".join(str((110 >> int(start[i-1] + start[i] + start[(i+1) % 20], 2)) & 1)
                     for i in range(20))
    result = advance(rows, 960, check_s0=False)
    difference = (result ^ pack(encode(target))).bit_count()
    print(f"Rule 110 {start} → {target}, mismatches after 960 ticks: {difference}", flush=True)
    assert not difference


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    ring()
    life()
