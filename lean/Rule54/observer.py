"""Reproduce the finite design choices for the 8- and 19-cell Rule 54 observers.

This tests a particular proof strategy. The local searches give no lower
bound for arbitrary observers. The orbit and transfer proofs live in Lean.
"""
from functools import lru_cache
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


def eight():
    """Section 8.5. Resolve the train ends, then locate the station."""
    @lru_cache(None)
    def sample(word, t, x):
        if t == 0:
            return bit(word, x)
        return cell(*(sample(word, t-1, y) for y in (x-1, x, x+1)))

    words = WORDS + tuple("ddddd" + w for w in WORDS[2:])
    assert sum(4*(len(w)+14) for w in words) == 648
    hits = []
    for s, expected in enumerate((0, 7, -2, 5)):
        # The last copy of 11d11 starts 16 cells before the last digit.
        offsets = [z for z in range(-3, 14)
                   if [sample("11d11", s, z+i) for i in (-4, 0, 9, 17)] == [1, 0, 1, 0]]
        assert offsets == [expected]
        for w in words:
            for j in range(-12, len(w)+2):
                x = 4*j-s
                if sample(w, s, x) == 1 and sample(w, s, x+12) == 0:
                    hits.append((w, s, x))
    counts = [sum(s == t for _, s, _ in hits) for t in range(4)]
    assert counts == [14, 5, 13, 6]
    # Keep the first two probes fixed. Try all positions of the aligned subtractor.
    unique = [i for i in range(4*len(S3))
              if [(w, s, x) for w, s, x in hits
                  if sample(w, s, x+i) == bit(S3, i)] == [(S3, 0, 0)]]
    assert unique == [43] and bit(S3, 43) == 0
    print("Eight probes: station counts", counts, "unique third offset", unique[0])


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


def staggered_guards(lo, hi, early):
    """Appendix C. Check all origins of XYYX in rules 909 and 3186.

    Measure x in the current phase, absorbing the two-column displacement
    of 3186. At an offset, a names that source bit and b the next one.
    """
    xcol, ycol = "a1Ab0BA0aB1b", "A0aB1ba1Ab0B"
    columns = (xcol, ycol, ycol, xcol)
    lead = 2 * 2**24
    marked = {lo: 0, 0: 1, 12: 0, 43: 0, lead-4: 1, lead: 0, hi-8: 1, hi: 0}
    data = [(i, 0, v ^ (i % 4 in (1, 2))) for i, v in marked.items()]
    # The original western guard at row four fails at the new marker.
    assert columns[lo % 4][4] == ("0" if early else "1")
    for guard in ((hi,) if early else (lo, hi)):
        tests = data + [(0, 4, 0), (guard, 4, 1)]
        matches = {}
        for x, y in product(range(4), range(12)):
            required = {}
            for i, j, value in tests:
                symbol = columns[(x+i) % 4][(y+j) % 12]
                if symbol in "01":
                    if int(symbol) != value:
                        break
                else:
                    site = i + (symbol.lower() == "b")
                    bit_required = value ^ symbol.isupper()
                    if required.setdefault(site, bit_required) != bit_required:
                        break
            else:
                # Compare all eight constraints at a single common shift.
                matches[x, y] = required
        right = {i+1: v for i, v in marked.items()}
        assert matches == {(0, 0): marked, (0, 3): right, (2, 6): marked, (2, 9): right}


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
    # Compare the entire station in each phase, including queries that
    # cross into the next batch. Several station types share the same bit.
    observed = [next(islice(probe(p), k, k+1)) for p in range(396)]
    exceptional = {98: "c71f870eee1"} if early else {
        41: "c7ee1f877e1", 92: "f8" + "7"*18 + "e1", 98: "c71dc77ef"
    }
    assert {p: word for p, word in enumerate(observed) if word != S3} == exceptional
    hits = [p for p, word in enumerate(observed) if not bit(word, j)]
    assert hits == [98]
    lo, hi = -4*k*2**24+j, 4*(2**23+9996)+1
    assert hi-lo+1 == (137539656746 if early else 7114177158185)
    staggered_guards(lo, hi, early)
    print("Station", k, "bit", j, "clear only at phase 98. Span", hi-lo+1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check assertions.")
    eight()
    windows()
    bank(False)
    bank(True)
    print("Rules 909 and 3186: checked all 48 alignments for each marker.")
