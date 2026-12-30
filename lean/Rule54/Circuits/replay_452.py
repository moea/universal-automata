"""Replay the Rule 452 example from the pattern occurrence paper using only Python 3.10+.

The two-line seams below are specified directly in the paper. The general
checker in data/check_circuit_occurrence.py tests them against the rule and
the initial pictures, without invoking the cylinder search or a compiler.
"""
from itertools import product
from pathlib import Path
from runpy import run_path

from generate import circuits


W, H, G, L = 400, 560, 1378, 1480


def position(x, y):
    return (y + 1) * (W + 2) + x + 1


def film(initial, flips):
    """Pack a starting seam and its successive cell flips."""
    bits = sum(1 << position(x, y) for x, y in initial)
    frames = [(0, bits)]
    for t, x, y in flips:
        bits ^= 1 << position(x, y)
        frames.append((t, bits))
    return frames


def side(r, m):
    flips = []
    for active, y, t in [(r, 527, 62), (r != m, 430, 569)]:
        if active:
            flips.extend([(t, 0, y), (t + 1, -1, y), (t + 2, 0, y)])
    return film([(-1, 431), (-1, 528), (0, 429), (0, 526)], flips)


def paths():
    bottom = [(9, -1), (11, 0)]
    return {
        "V": {f"{r}{m}": side(r, m) for r, m in product((0, 1), repeat=2)},
        "C": {"0": [(0, 0)], "1": [(0, 0)]},
        "D": {"0": film(bottom, []),
              "1": film(bottom, [(15, 10, 0), (16, 10, -1), (18, 10, -1)])},
    }


def main():
    if not __debug__:
        raise SystemExit("Run without -O so assertions are checked.")
    data = Path(__file__).resolve().parents[3] / "data"
    check = run_path(str(data / "check_circuit_occurrence.py"))
    host = next(c for c in circuits() if c["rule"] == 452)
    wire = check["Wire"](host, paths(), L)
    assert (wire.box.w, wire.box.h, wire.g, wire.delay, wire.px, wire.zero) == (W, H, G, 16, 10, 0)
    assert wire.caps[1] - wire.caps[0] == wire.caps[1] ^ wire.caps[0] == 1 << position(10, 15)
    assert wire.paths["V", "10"] == [wire.edges("010", t)[1] for t in range(L + 3)]
    assert wire.paths["V", "10"] == [wire.edges("100", t)[0] for t in range(L + 3)]
    print("The cap adds (10, 575). Blocks 010 and 100 share V10.")

    frames = {t: pic for t, pic in enumerate(check["histories"](wire, "010")) if t in (1397, 1399)}
    assert all(wire.edges("010", t) == wire.edges("010", 1397) for t in range(1397, L + 3))
    assert frames[1397] ^ frames[1399] == 7 << position(40, 352)
    print("At 1397 and 1399 the seams agree, but row 352 differs in columns 40 through 42.")

    [(dynamic, live)] = check["verify"](wire)
    candidates = [(x, y) for x in range(W) for y in range(H)
                  if dynamic >> position((x + 10) % W, (y + H - 1) % H) & 1]
    counts = [len(candidates)]
    for dx, dy in [(200, 48), (234, 54)]:
        candidates = [(x, y) for x, y in candidates
                      if live >> position((x + dx) % W, (y + dy) % H) & 1]
        counts.append(len(candidates))
    assert counts == [5089, 51, 1] and candidates == [(0, 0)]
    print("With zero, one and two guards", counts, "survivor", candidates[0])


if __name__ == "__main__":
    main()
