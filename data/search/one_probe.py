"""Finite tests for a proposed one-cell Rule 54 detector, standard Python 3.9+.

Test cell 4*k*P - 6 at time 4*t, where k = -20829431 - 413 - 56897671*j.
This script checks the local claims only. It does not certify the infinite
itinerary or the queue compiler. Collision inputs are from Rule54Lean/
Manifest.lean at SpectralOP/rule54 commit 2be37e794e10230edf76c3546af7b595976b7c4c.
"""
from functools import cache, lru_cache
from random import Random

if not __debug__:
    raise SystemExit("Run without -O")

# Digits are hexadecimal, most significant bit first. The surrounding
# ether is d = 1101. Coordinates of fixtures below are in digits.
T2 = "f877e1"
T18 = "f8" + "7" * 18 + "e1"
V = "c38771df" + "7" * (2 * 1241 - 9)


def B(n):
    return "ddd".join(["11d11"] * n)


def east(w):
    return "".join(format(13 ^ (8 * (a == "1")) ^ (b == "1"), "x")
                   for a, b in zip("d" + w, w + "d"))


def step(row):
    return row ^ ((row << 1) | (row >> 1))


# A balanced tree over digits. The first sixteen identifiers are the digits.
# Interning is by exact tuples, with equality checked even on hash collisions.
children = [None] * 16


@cache
def join(a, b):
    children.append((a, b))
    return len(children) - 1


# Bound the string cache. Keep only subtree identifiers across fixtures.
@lru_cache(maxsize=1024)
def tree(w):
    if len(w) == 1:
        return int(w, 16)
    m = len(w) // 2
    return join(tree(w[:m]), tree(w[m:]))


def unpack(x):
    if x < 16:
        return format(x, "x")
    a, b = children[x]
    return unpack(a) + unpack(b)


@cache
def jump(x):
    """Given 4T digits, return the central 2T after T grouped ticks."""
    a, b = children[x]
    u, v = children[a]
    w, z = children[b]
    if u < 16:  # T = 1
        row = (u << 12) | (v << 8) | (w << 4) | z
        r = step(step(step(step(row))))
        return join((r >> 8) & 15, (r >> 4) & 15)
    m = jump(join(v, w))
    return join(jump(join(jump(a), m)), jump(join(m, jump(b))))


@cache
def hits(x):
    """For input digits [-2T,2T), test digit -2's twos bit at ticks [0,T)."""
    a, b = children[x]
    u, v = children[a]
    if u < 16:  # The four digits are at -2, -1, 0, 1.
        return bool(u & 2)
    # Recur on central half for first T/2 ticks.
    middle = join(v, children[b][0])
    if hits(middle):
        return True
    # For the next T/2 ticks use digits [-T,T) after T/2 ticks.
    # The three jumps yield [-3T/2,-T/2), [-T/2,T/2), [T/2,3T/2).
    m, n = children[jump(middle)]
    l = children[jump(a)][1]
    r = children[jump(b)][0]
    return hits(join(join(l, m), join(n, r)))


def literal(w):
    """Straight simulation of the same window, independent of tree recursion."""
    t = len(w) // 4
    row = int(w, 16)
    times = []
    for i in range(t):
        if (row >> (8*t + 5)) & 1:
            times.append(i)
        for _ in range(4):
            row = step(row)
    return times, (row >> (4*t)) & ((1 << (8*t)) - 1)


def check_tree():
    rng = Random(54)
    for h in range(10):
        for _ in range(16):
            w = "".join(rng.choice("0123456789abcdef") for _ in range(4 << h))
            x = tree(w)
            times, output = literal(w)
            assert hits(x) == bool(times)
            assert int(unpack(jump(x)), 16) == output
    print("160 cross-checks against direct evolution passed")


def check(name, word, origin, ticks=65536, expected=False, direct=False):
    """The slot origin is word[origin]. Pad the window with ether."""
    assert ticks > 0 and ticks & (ticks-1) == 0
    assert 0 <= origin <= 2*ticks and len(word) - origin <= 2*ticks
    w = "d" * (2*ticks - origin) + word + "d" * (2*ticks + origin - len(word))
    assert len(w) == 4*ticks
    x = tree(w)
    assert hits(x) == expected, name
    if direct:
        times, output = literal(w)
        assert bool(times) == expected and int(unpack(jump(x)), 16) == output
        print(name, times)
        return times


def check_candidate():
    # Manifest.writer 8 6 false. Westward contact then eastward return.
    a = 16*(8+6) + 64
    t = 1 << (4*a - 1).bit_length()
    assert (a, t) == (288, 2048)
    for accept in (False, True):
        candidate = "c7ee1" + T2
        west = candidate + "d"*(a-len(candidate)) + B(9 if accept else 1)
        check(("west", accept), west, 0, t, direct=True)
        reply = east("1"*24 if accept else "1"*54 + "d"*8 + "1d1")
        # The temporary T2 is five digits east of the slot origin.
        returning = reply + "d"*(a-len(reply)) + T2
        times = check(("east", accept), returning, a-5, t, accept, direct=True)
        if accept:
            assert times == [271,274,275,276,279,282,283,284,287,290,291,292]
            # For a literal two-probe test, cells -7 and -6 are both live.
            row = int("d"*t + returning + "d"*t, 16)
            for _ in range(4*271):
                row = step(row)
            origin_bit = 4*(len(returning) + t - (a-5)) - 1
            assert ((row >> (origin_bit+6)) & 3) == 3

    # Negative control. This encounter would give a false match. It can
    # occur only at the westernmost remaining record, hence at slot <= 1.
    erased = east("1"*46 + "ddd" + "1"*12 + "d11")
    check("excluded normalizer", erased + "d"*(a-len(erased)) + T2, a, t, True)


def check_positive_slots():
    count = 0
    for record in (T2, T18):
        command = "11ddd11d" + "1"*(4*1241-6)
        check("readHead", record + "dd" + command, 0)
        count += 1
    for n in (2, 1243):  # active, overflow
        check(("receiver", n), east(B(n)) + "d" + V, 8*n - 1)
        count += 1
    for n in range(1, 1251):
        e = east(B(n))
        for record in (T2, T18):
            check(("passEast", n), e + "d"*14 + record, 8*n + 12)
            count += 1
            for inc in (B(n), "1"*(4*n), "11d" + "1"*(4*n-2)):
                check(("passWest", n), record + "dd" + inc, 0)
                count += 1
        if 5 <= n < 1241:
            check(("passive", n), e + "d" + V, 8*n - 1)
            count += 1
    assert count == 11240
    print(count, "positive-slot collision cases passed")


if __name__ == "__main__":
    assert all((int(c, 16) & 2) == 0 for c in "d1c54")
    check_tree()
    check_candidate()
    check_positive_slots()
