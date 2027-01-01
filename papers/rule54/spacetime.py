"""Space-time diagrams of two collisions in the article.

Section 4, collision.png.

The subtractor Q5 = c71dc77ef meets the train G14 on the background d.
After 256 steps of Rule 54 the subtractor is gone and G9 leaves to the west.
Section 5, terminal.png. The terminal for 1 with parameter 18 meets the train G16,
whose anchor is at digit 352 at step 0. The short halting word is the row of
304 cells from the first cell of the terminal after 1252 steps.
The pictures are filtered: a cell is black if it differs from the cell of the
pure background at the same place and time.
Run:  python3 -B papers/rule54/spacetime.py     (writes both files beside this one)
Python 3 standard library only.
"""
import struct
import zlib
from pathlib import Path

STEPS = 256
MARGIN = 128          # background digits on each side, as in the example
PAD = STEPS // 4 + 1  # further digits, so that the ends cannot influence the window
LEFT, RIGHT = -30, 130  # digits shown, relative to the first digit of Q5


def train(n):
    return "ddd".join(["11d11"] * n)


def cells(digits):
    return [int(b) for h in digits for b in format(int(h, 16), "04b")]


def step(row):
    return [m ^ (l | r) for l, m, r in zip(row, row[1:], row[2:])]


start = "d" * (PAD + MARGIN) + "c71dc77ef" + "dd" + train(14) + "d" * (MARGIN + PAD)
# Keep the row periodic outside by extending it with whole background digits.
row = cells("d" * STEPS + start + "d" * STEPS)
background = cells("d" * (len(row) // 4))
origin = 4 * (STEPS + PAD + MARGIN)          # cell of the first digit of Q5
rows = []
for t in range(STEPS + 1):
    a, b = origin - t + 4 * LEFT, origin - t + 4 * RIGHT   # a step removes one cell at each end
    rows.append([x ^ y for x, y in zip(row[a:b], background[a:b])])
    row, background = step(row), step(background)
row = cells("d" * STEPS + start + "d" * STEPS)
for _ in range(STEPS):
    row = step(row)
expected = cells("d" * 51 + train(9) + "d" * 128)
lo = origin - STEPS - 4 * 64
assert row[lo: lo + len(expected)] == expected, "the example of the article does not hold"


def chunk(kind, data):
    body = kind + data
    return struct.pack(">I", len(data)) + body + struct.pack(">I", zlib.crc32(body))


def write(name, rows):
    """A greyscale PNG, one pixel per cell, time downwards."""
    raw = b"".join(b"\x00" + bytes(r) for r in rows)
    png = (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", len(rows[0]), len(rows), 8, 0, 0, 0, 0))
           + chunk(b"IDAT", zlib.compress(raw, 9)) + chunk(b"IEND", b""))
    Path(__file__).with_name(name).write_bytes(png)


write("collision.png", [[0 if c else 255 for c in r] for r in rows])
print(f"collision.png: {len(rows[0])} by {len(rows)} cells; final row is d^51 G9 d^128 as stated")

# The short halting word.
FIRST, MATCH, LAST = 1100, 1252, 1612
WEST, EAST = -28, 132
terminal = "c" + "7" * 27 + "c7e1f70e1"
word = cells(terminal + "dd" + train(5))
pad = LAST // 4 + 40
row = cells("d" * pad + terminal + "d" * (352 - len(terminal)) + train(16) + "d" * pad)
background = cells("d" * (len(row) // 4))
rows = []
for t in range(LAST + 1):
    origin = 4 * pad - t
    if t == MATCH:
        assert row[origin: origin + 304] == word, "the short word is not at the stated place"
    if t >= FIRST:
        a, b = origin + 4 * WEST, origin + 4 * EAST
        rows.append([0 if x != y else 255 for x, y in zip(row[a:b], background[a:b])])
    row, background = step(row), step(background)
# Frame the 304 cells, with a margin of five rows and cells.
left, right, top, bottom = -4 * WEST - 6, -4 * WEST + 309, MATCH - FIRST - 6, MATCH - FIRST + 6
for y in range(top, bottom + 1):
    for x in range(left, right + 1):
        if y in (top, top + 1, bottom - 1, bottom) or x in (left, left + 1, right - 1, right):
            rows[y][x] = 140
write("terminal.png", rows)
print(f"terminal.png: {len(rows[0])} by {len(rows)} cells; the word of 304 cells is framed")
