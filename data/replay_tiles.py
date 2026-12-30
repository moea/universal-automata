"""Run from the repository root with Python 3.10+ and assertions enabled.
Replay the crossing in §5.5 and the tile certificates in §6 of the intrinsic universality article using packed integers.
This is an independent diagnostic for the concrete inputs to the Lean proof.
"""
from ast import literal_eval
from functools import cache
from itertools import product
from pathlib import Path
import re


PARTICLE_RULES = {252, 453, 461}


def packed(s):
    return sum(1 << int(x) for x in s.split())


def timing_seams(source, tab):
    """Read the four phases and the short list of changes for either input."""
    for axis in 'VU':
        bg = source.split('def back' + axis)[1].split('def signal')[0]
        tab[axis, 'bg'] = [packed(x) for x in re.findall(r'packed% "([0-9 ]*)"', bg)]
        assert len(tab[axis, 'bg']) == 4
        body = source.split('def signal' + axis)[1].split('noncomputable def')[0]
        for branch in body.split('\n  | ')[1:]:
            args, rest = branch.split(', t =>')
            key = tuple(i == 'true' for i in args.split(', '))
            tab[axis, key] = {int(t): packed(x) for t, x in
                              re.findall(r'(\d+) => packed% "([0-9 ]*)"', rest)}


def crossing():
    """Even/even crossing, old outputs and arriving inputs both 11."""
    source = Path("lean/Universal/CrossingData.lean").read_text()
    kinds, h0, v0 = literal_eval(re.search(
        r"\.cross, false, false => (.*)", source).group(1))
    # At the east exit (12, 6) a gate also sets the vertical bit.
    east = 1 << (13 * 6 + 12)
    south = 1 << (13 * 12 + 6)
    h, v = h0 ^ east, v0 ^ east ^ south
    start = (h, v)
    print("crossing tick, H and V population, changed H and V bits from quiet")
    expected = {0: (1, 2), 1: (10, 12), 20: (10, 12), 21: (1, 2)}
    for t in range(22):
        if t in expected:
            changes = (h ^ h0).bit_count(), (v ^ v0).bit_count()
            assert changes == expected[t]
            print(t, h.bit_count(), v.bit_count(), *changes)
        for i in range(13):
            edge = 12 if i % 2 == 0 else 0
            on = i == 6 and t in (0, 21)
            assert (h >> (13*i + edge)) & 1 == on
            assert (v >> (13*edge + i)) & 1 == on
        if t == 21:
            assert (h, v) == start
            break
        new_h = new_v = 0
        for y, x in product(range(13), repeat=2):
            j = 13*y+x
            px = x + (1 if y % 2 else -1)
            py = y + (1 if x % 2 else -1)
            a = (h >> (13*y+px)) & 1 if 0 <= px < 13 else t == 0 and y == 6
            b = (v >> (13*py+x)) & 1 if 0 <= py < 13 else t == 0 and x == 6
            swap = (x+y) % 2
            if swap:
                a, b = b, a
            if (kinds >> j) & 1:
                a = b = a and not b
            else:
                a = 0
            if swap:
                a, b = b, a
            new_h |= a << j
            new_v |= b << j
        h, v = new_h, new_v


def read_certificate(file):
    source = file.read_text()
    rule = 252 if file.parent.name == "Theorem252" else int(file.stem[1:])
    size, ticks = map(int, re.search(r"W := (\d+)\s+G := (\d+)", source).groups())
    tab = {}
    name = "rest"
    for line in source.split("  rest\n")[1].split("  mark\n")[0].splitlines():
        if "=>" in line:
            args, data = line.split(" => ")
            key = tuple(i in ("true", ".gate") for i in args.strip("| ").split(", "))
            if rule == 252:
                tab[name, key] = packed(data.split('"')[1])
                continue
            tab[name, key] = (sum(1 << x for x in literal_eval(data[5:]))
                              if data.startswith("bits ") else literal_eval(data))
        else:
            name = line.strip()
    if rule == 252:
        timing_seams(source, tab)
        stride = size + 2
        tab['bg'] = sum(1 << ((y+1)*stride+1) for y in range(0,size,2)) * (((1 << size)-1)//3)
    elif rule in PARTICLE_RULES:
        for axis, field in [("V","cols"),("U","rows")]:
            body = source.split("def "+field+" : ")[1].split("\n\n")[0]
            for line in body.splitlines()[1:]:
                args, data = line.split(" => ")
                key = tuple(i=="true" for i in args.strip("| ").split(", "))
                tab[axis+"1",key] = [sum(1 << x for x in cells) for cells in literal_eval(data)]
    return rule, size, ticks, tab


def replay(file):
    rule, size, ticks, tab = read_certificate(file)
    # A one-cell frame supplies all four incoming boundary conditions.
    stride = size + 2
    row = (1 << size) - 1
    rep = sum(1 << (i * stride) for i in range(1, size + 1))
    inner, vert, horiz = (row << 1) * rep, rep * 3, (row << 1) * ((1 << stride) + 1)
    seen, reduced = set(), set()

    @cache
    def seam(axis, x, y, signal):
        if rule == 252:
            bg, diff = tab[axis, 'bg'], tab[axis, (x, y, signal)]
            return [bg[t % 4] ^ diff[t] if t in diff else bg[t % 4] for t in range(ticks+1)]
        base = tab.get((axis + '0', (x, y)), 0)
        moves = tab[axis + '1', (x, y)] if signal else []
        if rule in PARTICLE_RULES:
            mask = vert if axis == 'V' else horiz
            return [(mask if i%2 else 0) ^ (moves[i] if i < len(moves) else 0)
                    for i in range(ticks+1)]
        return [base ^ (moves[i] if i < len(moves) else 0) for i in range(ticks + 1)]

    def rest(x, y, k):
        return tab['rest', (x, y, k)]

    def points(x, y, k):
        if rule == 252:
            bits = rest(x, y, k)
            sites = set()
            while bits:
                p = bits & -bits
                v, u = divmod(p.bit_length()-1, stride)
                sites.add((u-1,v-1))
                bits -= p
            return sites
        return {(i, j) for i, j in product(range(size), repeat=2)
                if rest(x, y, k) >> ((j+1)*stride+i+1) & 1}

    if rule == 3824:
        history = seam('V', 0, 0, 1)
        print("3824 vertical seam 00, signal 1. Changes from the quiet seam:")
        changes = {}
        for t, frame in enumerate(history):
            delta = frame ^ tab['V0', (0, 0)]
            if delta:
                changes[t] = [(j, i) for j in range(size+2) for i in range(2)
                              if delta >> (j*stride+i) & 1]
                print(t, changes[t])
        assert changes == {2: [(26, 0)], 3: [(26, 1), (27, 0)], 4: [(27, 1)]}
        # Intrinsic universality, §6.1. Bit numbers include the one-cell frame.
        assert (size, stride, ticks) == (69, 71, 87)
        assert history[2] ^ tab['V0', (0, 0)] == 1 << 1846
        assert tab['hm', (0, 0)] == (1 << 3119) | (1 << 3191)
        assert tab['vm', (0, 0)] == (1 << 4729) | (1 << 4801)

    # Particle tiles rotate around a lattice site. Wire tiles rotate around the centre.
    last = size if rule in PARTICLE_RULES else size - 1
    diffs = []
    for k in (0, 1):
        pic = points(0, 0, k)
        for i, j in [(0, 1), (1, 1), (1, 0)]:
            pic = {(last - y, x) for x, y in pic}
            diffs.append(len(pic ^ points(i, j, k)))
    if rule == 3792:
        assert diffs[0] == 234

    if rule in PARTICLE_RULES:
        assert not any(diffs)

    count = 0
    pictures = {(i, j): set() for i, j in product((0, 1), repeat=2)}
    for i, j, k in product((0, 1), repeat=3):
        def picture(h, v):
            return tab.get('bg', 0) ^ rest(i, j, k) ^ (h * tab['hm', (i, j)]) ^ (v * tab['vm', (i, j)])

        pictures[i, j].update(picture(h, v) for h, v in product((0, 1), repeat=2))
        for h, v, a, b in product((0, 1), repeat=4):
            # For gates the two old bits agree. For passes the main bit
            # is zero. Its direction depends on the two parities.
            compact = (h == v) if k else (h == 0 if i == j else v == 0)
            count += compact
            lr = seam('V', i, j, h if j else a), seam('V', 1-i, j, a if j else h)
            ud = seam('U', i, j, v if i else b), seam('U', i, 1-j, b if i else v)
            old = picture(h, v)
            for t, (l, r, u, d) in enumerate(zip(*lr, *ud)):
                frame = l | (r << size) | u | (d << (size * stride))
                grid = old | (frame & ~inner)
                assert (grid & vert, grid >> size & vert, grid & horiz,
                        grid >> (size*stride) & horiz) == (l, r, u, d)
                if t == ticks:
                    break
                n, s, w, e = grid << stride, grid >> stride, grid << 1, grid >> 1
                ns, we = n | s, w | e
                # Once every rule entry has occurred in the smaller test,
                # only the update and checks are left. Rule 252 flips at ≥2.
                if rule == 252 and len(reduced) == 12:
                    old = (grid ^ ((n & s) | (w & e) | (ns & we))) & inner
                    continue
                # Class order is 0, 1, adjacent pair, opposite pair, 3, 4.
                categories = (
                    ~(ns | we),
                    ((n ^ s) & ~we) | ((w ^ e) & ~ns),
                    (n ^ s) & (w ^ e),
                    (n & s & ~we) | (w & e & ~ns),
                    (n & s & (w ^ e)) | (w & e & (n ^ s)),
                    n & s & w & e,
                )
                old = 0
                for center, mask in [(0, inner & ~grid), (6, inner & grid)]:
                    for index, cells in enumerate(categories):
                        active = mask & cells
                        if active:
                            bit = center + index
                            seen.add(bit)
                            if compact:
                                reduced.add(bit)
                            if (rule >> bit) & 1:
                                old |= active
            main, other = (a, b) if i == j else (b, a)
            g = main & (1-other)
            outputs = (g, g) if k else (0, other)
            assert old == picture(*(outputs if i == j else outputs[::-1]))
            if rule == 3824 and (i, j, k, h, v, a, b) == (0, 0, 1, 0, 0, 1, 0):
                delta = old ^ rest(0, 0, 1)
                flips = [bit for bit in range(delta.bit_length()) if delta >> bit & 1]
                assert flips == [3119, 3191, 4729, 4801]
                print(f"3824 even-even gate 00 with inputs 10 at step {ticks}, changed bits {flips}")
    assert count == 64
    assert all(len(patterns) == 8 for patterns in pictures.values())

    def free(entries):
        return ' '.join(('B' if bit < 6 else 'S') + ('0', '1', '2a', '2o', '3', '4')[bit % 6]
                        for bit in range(12) if bit not in entries) or 'none'

    expected = {3824: 'B2o S0', 3832: 'B2o S0', 3760: 'B2o S0',
                3768: 'B2o S0', 3312: 'B2o', 3320: 'B2o'}
    assert free(seen) == free(reduced) == expected.get(rule, 'none')
    print(f"{rule}  128 free {free(seen):10}   64 free {free(reduced):10}   "
          f"rotation differences [pass, gate] {diffs[:3]} {diffs[3:]}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit('Run without -O')
    crossing()
    files = sorted(Path('lean/Universal/Tiles').glob('T*.lean'))
    files.append(Path('lean/Theorem252/Data.lean'))
    assert len(files) == 13
    for file in files:
        replay(file)
