"""Reconstruct data/tiles/453.txt from the gate, the pass and five paths.

A port is (time, anchor, frame). A frame is a signed permutation matrix
in row-major order. East and south are positive. Run with assertions on.
The sparse plane replay in ../replay461.cpp checks the joint trajectories.
"""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from rule461 import H, step


def picture(x, y, *rows):
    return {(x+i, y+j) for j, row in enumerate(rows)
            for i, cell in enumerate(row) if cell == '#'}


K = H - {(2, 3), (3, 4)}
J = H | {(4, 3), (4, 5), (5, 4), (5, 6)}
I, Y = (1, 0, 0, 1), (1, 0, 0, -1)
CW, CCW = (0, -1, 1, 0), (0, 1, -1, 0)
SWAP, ANTI = (0, 1, 1, 0), (0, -1, -1, 0)

# The occupied sites at rest. The top left of each picture is given first.
VETO = picture(-3, -3,
    "..#.#...",
    ".#.#.#..",
    "#.#.#.#.",
    ".#.#.#.#",
    "..#.#.#.",
    ".#.#.#..",
    "..#.#...",
)
SHORTEN = picture(-8, -6,
    ".......#.#.......",
    "......#.#.#......",
    ".....#.#.#.#.....",
    "....#.#.#.#.#....",
    "...#.#.#.#.#.#...",
    "....#.#.#.#.#.#..",
    ".....#.#.#.#.#.#.",
    ".#.#..#.#.#.#.#.#",
    "#.#.#.#.##.#.#.#.",
    ".#.#.#.#..#.#.#..",
    "..#.#.#.##.#.#...",
    "...#.#.#..#.#....",
    "....#.#.#..#.....",
    ".......#.........",
)
LENGTHEN = picture(-2, -2,
    ".#.#.",
    "#.#.#",
    ".#.#.",
    "..#.#",
    "...#.",
)
SPLIT = picture(-6, -5,
    "...#.#........",
    "..#.#.#.......",
    "...#.#........",
    "....#.#.......",
    ".....#..#.#...",
    ".......#.#.#..",
    ".#......#.#.#.",
    "#.#....#.#.#.#",
    ".#.#....#.#.#.",
    "#.#.#....#.#.#",
    ".#.#......#.#.",
)
U = picture(0, 0,
    "...#..",
    "..#.#.",
    ".#.#..",
    "#.#.#.",
    ".#.#.#",
    "..#.#.",
    ".#.#..",
    "..#...",
)
D = picture(0, 0,
    "...#.",
    "..#.#",
    ".#.#.",
    "#.#.#",
    ".#.#.",
)

# For each device, specify the rest picture, input shape and anchor,
# output shape, and one or two exit ports. The inbound frame is I.
SHORT = (SHORTEN, H, (-17, -16), K, (60, (12, -21), CCW))
LONG = (LENGTHEN, K, (-16, -19), H, (60, (12, -17), Y))
FORK = (SPLIT, K, (-17, -13), H, (80, (-27, -25), ANTI), (80, (-31, 25), CW))
BENDS = {
    'u': (U, H, (-13, -8), J, (48, (-11, 12), CW)),
    'd': (D, J, (-14, -15), H, (48, (8, -7), Y)),
    'h': (D, H, (-10, -11), H, (44, (10, -9), Y)),
}


def evolve(sites, ticks):
    for t in range(ticks):
        sites = step(sites, t, 453)
    return sites


def apply(m, p):
    a, b, c, d = m
    x, y = p
    return a*x+b*y, c*x+d*y


def compose(m, n):
    a, c = apply(m, n[::2])
    b, d = apply(m, n[1::2])
    return a, b, c, d


def offset(p, q, sign=1):
    return p[0] + sign*q[0], p[1] + sign*q[1]


def place(sites, anchor, frame):
    return {offset(anchor, apply(frame, p)) for p in sites}


def travel(port, steps):
    t, p, m = port
    return t + 2*steps, offset(p, apply(m, (steps, steps))), m


def attach(tile, port, device):
    """Match the incoming particle, then rewind the oscillator to tick zero."""
    t, p, m = port
    rest, _, entry, _, *exits = device
    origin = offset(p, apply(m, entry), -1)
    tile.update(place(evolve(rest, -t % 4), origin, m))
    return [(t+dt, offset(origin, apply(m, q)), compose(m, n))
            for dt, q, n in exits]


def check_devices():
    for rest, src, entry, dst, *exits in (SHORT, LONG, FORK, *BENDS.values()):
        assert evolve(rest, 4) == rest
        start = rest | place(src, entry, I)
        goal = rest.union(*(place(dst, p, m) for _, p, m in exits))
        assert evolve(start, exits[0][0]) == goal

    assert evolve(VETO, 4) == VETO
    for a, b in product(range(2), repeat=2):
        start = VETO.copy()
        if a:
            start.update(place(H, (-12, -12), I))
        if b:
            start.update(place(H, (-10, 6), Y))
        out = place(H, (10, -16), Y) if a and not b else set()
        assert evolve(start, 48) == VETO | out


def core():
    # Reflect the veto. Its output heads southeast. Adjacent tests
    # overlap on a free flight, so their times need no extra padding.
    rest = place(VETO, (0, 0), Y)
    a, b = (0, (-12, 12), Y), (0, (-10, -6), I)
    port = 48, (10, 16), I
    for device, overlap in ((SHORT, 14), (LONG, 22), (SHORT, 18)):
        port, = attach(rest, travel(port, -overlap), device)
    left, right = attach(rest, travel(port, -22), FORK)
    left, right = travel(left, -12), travel(right, -12)
    assert len(rest) == 217 and left[0] == right[0] == 132
    assert evolve(rest, 4) == rest
    for i, j in product(range(2), repeat=2):
        start = rest.copy()
        if i:
            start.update(place(H, *a[1:]))
        if j:
            start.update(place(H, *b[1:]))
        goal = rest.copy()
        if i and not j:
            goal.update(place(H, *left[1:]), place(H, *right[1:]))
        assert evolve(start, 132) == goal
    return rest, a, b, left, right


M, G = 140, 1128
# Each word lists turns. Its numbers count free diagonal steps before,
# between and after them. One step of flight takes two physical ticks.
PATHS = [
    ('udhudh', [22, 0, 65, 8, 17, 2, 0]),
    ('hududh', [35, 19, 21, 2, 6, 7, 24]),
    ('udud', [5, 16, 7, 79, 41]),
    ('hudhud', [20, 16, 5, 10, 1, 0, 52]),
    ('hudhhudhud', [57, 1, 46, 4, 12, 17, 54, 69, 5, 3, 64]),
]


def pictures():
    west, north = (0, (-M, 0), CCW), (0, (0, -M), SWAP)
    east, south = (G, (M, 0), Y), (G, (0, M), I)
    rest, a, b, left, right = core()
    origin = (-14, 18)
    gate = place(rest, origin, SWAP)

    def orient(port):
        t, p, m = port
        return t+508, offset(origin, apply(SWAP, p)), compose(SWAP, m)

    # The pass absorbs a single west input at the veto's second port.
    t, p, m = travel(west, M//3)
    frame = compose(m, Y)
    anchor = offset(p, apply(frame, (-10, 6)), -1)
    bypass = place(evolve(VETO, -t % 4), anchor, frame)
    pairs = [(west, orient(a)), (north, orient(b)), (orient(left), east),
             (orient(right), south), (north, south)]
    for i, ((word, lengths), (port, goal)) in enumerate(zip(PATHS, pairs)):
        shape = H
        for name, steps in zip(word, lengths):
            device = BENDS[name]
            assert shape == device[1]
            port, = attach(gate if i < 4 else bypass, travel(port, steps), device)
            shape = device[3]
        assert shape == H and travel(port, lengths[-1]) == goal
    return gate, bypass


if __name__ == '__main__':
    check_devices()
    print(M, G)
    for sites in pictures():
        print(len(sites))
        for x, y in sorted(sites):
            print(x, y)
