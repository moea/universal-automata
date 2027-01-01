"""Lengths, margins and one observed cell of the fourteen encounters.

The words, the anchors and the ranges of the parameters are those of Tables A.1,
A.2 and A.3 of the supplement. This script recomputes
  * the greatest length of a moving word in each row, for Lemma A.1;
  * the background between the moving word and the station on arrival and on
    departure, for Lemma A.3(b);
  * the third cells of the digits in the encounters with the first candidate of
    phase 98, for the detection of halting by one cell.
It evolves only the encounters of the last item. All encounters are replayed in
kernel/. Run:  python3 -B lean/Rule54/encounters.py
Python 3 standard library only.
"""


def train(k):
    return "11d11ddd" * (k - 1) + "11d11"


def raw(k):
    return "11d" + "1" * (4 * k - 2)


def uniform(k):
    return "1" * (4 * k)


def east(word):
    code = {"dd": "d", "d1": "c", "1d": "5", "11": "4"}
    row = "d" + word + "d"
    return "".join(code[row[i:i + 2]] for i in range(len(row) - 1))


def record(j):
    return "f8" + "7" * j + "e1"


COMMAND = "11ddd11d" + "1" * 4958
RECEIVER = "c38771df" + "7" * 2473
SUBTRACTOR = {3: "c7c3f77777ef", 4: "c71f870eee1", 5: "c71dc77ef"}
CANDIDATE = "c7ee1" + record(2)


def terminal(b, theta):
    if b:
        return "c" + "7" * (2 * theta - 9) + "c7e1f70e1"
    return "f" + "7" * (2 * theta - 2) + "e1c7ef"


def transport():
    """(row, station, incoming word, anchor, station left, outgoing word, anchor)."""
    t = 65536
    for j in (2, 18):
        s, y = record(j), j + 6
        assert y == len(s) + 2
        for k in range(1, 1251):
            for w in (train(k), raw(k), uniform(k)):
                yield 1, s, w, y, s, train(k), y + 1 - t
            yield 2, s, east(train(k)), -8 * k - 12, s, east(train(k)), t - 8 * k - 13
        yield 3, s, COMMAND, y, "", raw(1241 + j // 2), y + 1 - t
    for k in range(5, 1241):
        yield 4, RECEIVER, east(train(k)), 1 - 8 * k, "", uniform(1241 - k), 23 + 4 * k - t
    yield 5, RECEIVER, east(train(2)), -15, "", COMMAND, 19 - t
    yield 6, RECEIVER, east(train(1243)), 1 - 8 * 1243, "", east(train(2)), 1 - 8 * 1243 + t
    for c, s in SUBTRACTOR.items():
        y, t = len(s) + 2, 64 if c == 5 else 32
        for k in range(c + 1, 1251):
            yield 7, s, train(k), y, "", train(k - c), y + 8 * c - t


def writer():
    for b in (0, 1):
        for d in range(8, 1241):
            for g in (2, 6):
                if not (g == 6 and d + 1 + 9 * b <= 1231 or (g, b, d) == (2, 1, 1231)):
                    continue
                theta = g + d
                kappa = 16 * theta + 64
                t = 1
                while t < 4 * kappa:
                    t *= 2
                low = train(4) if b else "1"
                high = train(4 + d) if b else "1dddddd" + train(d)
                phi = uniform(theta)[2:] + ("ddd11" if b else "d" * 8 + "1d1")
                psi = "1" * (4 * theta + 38) + "d11" if b else "1" * (4 * theta - 10) + "ddd" + "1" * 12 + "d11"
                s, r = terminal(b, theta), record(2 + 16 * b)
                if not b:
                    yield 8, CANDIDATE, train(1), kappa, "ddddd" + record(2), low, kappa - t + 3
                    yield 9, CANDIDATE, train(1 + d), kappa, "ddddd" + record(2), high, kappa - t + 3
                yield 10, s, low, kappa, "", east(phi), t - kappa - (34 if b else 2)
                yield 11, s, high, kappa, "", east(uniform(g)), t - kappa - (37 if b else 2)
                yield 12, r, east(phi), -kappa, "", east(psi), t - kappa - (39 if b else 0)
                yield 13, r, east(uniform(g)), -kappa, r, east(train(g)), t - kappa - 4 * g + 2
                for j in (2, 18):
                    yield (14, record(j), east(psi), -kappa, record(j), east(train(theta + 1 + 9 * b)),
                           t - kappa - 4 * theta + (-37 if b else 2))


def free(station, word, anchor):
    """Digits of background between a word and the station at digit zero."""
    return anchor - len(station) if anchor > 0 else -(anchor + len(word))


def check_lengths_and_margins():
    longest, arrival, departure, spread, cases = {}, {}, {}, 0, {}
    for row, s, w, y, left, out, z in (*transport(), *writer()):
        cases[row] = cases.get(row, 0) + 1
        longest.setdefault(row, set()).update((len(w), len(out)))
        spread = max(spread, abs(y), abs(y + len(w) - 1))
        arrival[row] = min(arrival.get(row, 10**9), free(s, w, y))
        if left:
            departure[row] = min(departure.get(row, 10**9), free(left, out, z))
    assert sum(n for row, n in cases.items() if row != 7) == 28314
    print("row cases longest-word arrival departure")
    for row in range(1, 15):
        print(f"{row:3} {cases[row]:5} {max(longest[row]):6} {arrival[row]:4} {departure.get(row, '-'):>6}")
    # Row 2 covers the two words E_1249 and E_1250, which occur in no read.
    assert sorted(n for n in set().union(*longest.values()) if n > 9989) == [9990, 9997, 9998]
    assert len(east(train(1248))) == 9982 and len(train(1249)) == 9989 and len(train(1250)) == 9997
    assert spread <= 40000
    assert min(arrival.values()) == 1 and min(departure.values()) >= 2
    print(f"Incoming words lie within {spread} digits of the station.")
    return arrival, departure


def evolve(station, word, anchor, ticks):
    """Yield the digits -ticks .. on every tick, as a dictionary lookup on a finite window."""
    pad = 2 * ticks + 8
    low = min(0, anchor) - pad
    high = max(len(station), anchor + len(word)) + pad
    row = ["d"] * (high - low)
    row[-low:-low + len(station)] = station
    row[anchor - low:anchor - low + len(word)] = word
    n, x = 4 * len(row), int("".join(row), 16)
    for t in range(ticks + 1):
        # the t outer digits on either side are no longer determined
        digits = f"{x:0{n // 4}x}"
        yield t, lambda g: digits[g - low - t]
        for _ in range(4):
            x = ((x >> 1) ^ (x | (x >> 2))) & ((1 << (n - 2)) - 1)
            n -= 2


def check_one_cell():
    """First candidate of phase 98: d = 8, gamma = 6, so kappa = 288 and t = 2048."""
    theta, kappa, t = 14, 288, 2048
    phi = uniform(theta)[2:] + "d" * 8 + "1d1"
    runs = {8: (CANDIDATE, train(1), kappa), 9: (CANDIDATE, train(9), kappa),
            12: ("ddddd" + record(2), east(phi), 5 - kappa)}
    ones = {row: [] for row in runs}
    for row, (s, w, y) in runs.items():
        for tick, digit in evolve(s, w, y, t):
            if int(digit(11), 16) >> 1 & 1:
                ones[row].append(tick)
    assert not ones[8] and not ones[12] and ones[9]
    print("Third cell of digit 11 of the first candidate of phase 98: never one in rows 8 and 12, "
          f"one in row 9 at the ticks {ones[9]}.")


if __name__ == "__main__":
    check_lengths_and_margins()
    check_one_cell()
