"""Reproduce the finite design choices for the 19-cell Rule 54 observer.

This tests a particular proof strategy. The local searches give no lower
bound for arbitrary observers. The orbit and transfer proofs live in Lean.
"""
from itertools import combinations, islice, product

from logspace import emit, ordinary, stations


def cell(l, m, r):
    return m ^ (l | r)


def twice(a, b, c, d, e):
    return cell(cell(a, b, c), cell(b, c, d), cell(c, d, e))


def bit(word, i):
    digit = word[i//4] if 0 <= i//4 < len(word) else "d"
    return (int(digit, 16) >> (3-i%4)) & 1


def ether():
    row = (1, 1, 0, 1)
    for t in range(4):
        for j in range(4):
            yield (t, j), row[j:] + row[:j]
        row = tuple(cell(row[i-1], row[i], row[(i+1)%4]) for i in range(4))
    assert row == (1, 1, 0, 1)


def residues(test):
    return {(t, j) for (t, j), row in ether()
            if all(row[i%4] == b for i, b in test.items())}


def forced(test):
    """Bits forced two steps later, relative to X+2, including boundary cells."""
    out = {}
    for j in range(min(test)-2, max(test)+3):
        choices = [(test[i],) if i in test else (0, 1) for i in range(j-2, j+3)]
        images = {twice(*bits) for bits in product(*choices)}
        if len(images) == 1:
            out[j-2] = images.pop()
    return out


S3 = "c7c3f77777ef"
WORDS = (S3, "", "f877e1", "f8" + "7"*18 + "e1")


def matches(test):
    # Include origins to either side of every overlapping digit, so a
    # sample entirely on the ether is also represented.
    for w in WORDS:
        for k in range(-6, len(w)+3):
            if all(bit(w, i+4*k) == b for i, b in test.items()):
                yield w, k


def front(test):
    return (not residues(test) and list(matches(test)) == [(S3, 0)]
            and not any(matches(forced(test))))


def endpoint(test):
    # Leading or trailing 4's bit now and in the alternative alignment.
    return test.get(1) == 0 and forced(test).get(-3) == 0


def search(name, pool, wanted, accepts):
    chosen = {j: pool[j] for j in wanted}
    assert accepts(chosen)
    # All four tests are monotone under adding correct sample bits.
    for subset in combinations(pool, len(wanted)-1):
        assert not accepts({j: pool[j] for j in subset}), (name, subset)
    print(name, min(wanted), "".join(str(b) for b in chosen.values()), "minimum", len(wanted))
    return len(wanted)


def windows():
    n = search("front", {i: bit(S3, i) for i in range(18)}, range(3, 9), front)
    n += search("leading end", {i: bit("d11", i+4) for i in range(-3, 2)}, range(-3, 2),
                lambda t: not residues(t) and endpoint(t))
    n += search("trailing end", {i: bit("111", i+4) for i in range(-3, 2)}, range(-2, 2), endpoint)
    n += search("quiet clock", {i: bit("d", i) for i in range(4)}, range(3),
                lambda t: residues(t) == {(0, 0), (2, 2)})
    assert n+1 == 19  # one additional program bit


def bank(early):
    k, j = (2049, 8) if early else (106009, 9)

    def stream(p):
        return stations(emit([4] if early and p == 98 else ordinary(p)))

    def probe(p):
        yield from stream(p)
        yield from stream((p+1) % 396)

    if not early:
        # Every nearer station agrees for these two phases. This is a
        # restriction on prefix tests of the stationary program alone.
        assert next(i for i, (a, b) in enumerate(zip(stream(92), stream(98))) if a != b) == 106008
    hits = [p for p in range(396) if not bit(next(islice(probe(p), k, k+1)), j)]
    assert hits == [98]
    lo, hi = -4*k*2**24+j, 4*(2**23+9996)+1
    assert hi-lo+1 == (137539656746 if early else 7114177158185)
    print("Station", k, "bit", j, "clear only at phase 98. Span", hi-lo+1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check assertions.")
    windows()
    bank(False)
    bank(True)
