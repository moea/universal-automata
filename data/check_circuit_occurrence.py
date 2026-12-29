"""Finite tests for transferring unrestricted Rule 54 occurrence to the 26 circuits.

Run from anywhere with Python 3.10+ and a C++17 compiler. See
search/unrestricted-circuits.md for the conditional transfer argument.
The tests concern finite planar pictures, independently of the Rule 54
machine simulation. The infinite-orbit justification uses the tower proofs.
"""
import argparse
from itertools import product
from pathlib import Path
from runpy import run_path
import subprocess
from tempfile import TemporaryDirectory

# Each triple is (x, y, colour) in a copy of the idle block one row
# above the data. There are no other alignment samples.
GUARDS = {
    81: ((57, 71, 0), (54, 42, 1), (43, 36, 0), (28, 2, 1)),
    452: ((200, 48, 1), (234, 54, 1)),
    1476: ((140, 10, 1), (324, 47, 1)),
    1736: ((322, 50, 1), (252, 4, 1)),
    1808: ((198, 280, 1), (108, 26, 1)),
    1816: ((197, 283, 1), (108, 10, 1)),
    1872: ((192, 283, 1), (109, 9, 1)),
    1880: ((152, 29, 1), (107, 8, 1)),
    1988: ((170, 25, 1), (13, 8, 1)),
    3200: ((160, 47, 1), (12, 51, 1)),
    3208: ((238, 810, 1), (211, 45, 1)),
    3216: ((17, 47, 1), (190, 51, 1)),
    3232: ((17, 47, 1), (190, 51, 1)),
    3240: ((238, 810, 1), (211, 45, 1)),
    3248: ((17, 47, 1), (190, 51, 1)),
    3264: ((162, 48, 1), (197, 46, 1)),
    3272: ((242, 850, 1), (169, 44, 1)),
    3280: ((17, 47, 1), (190, 51, 1)),
    3296: ((17, 47, 1), (190, 51, 1)),
    3304: ((242, 850, 1), (169, 44, 1)),
    3712: ((126, 30, 1), (103, 9, 1)),
    3720: ((162, 27, 1), (228, 4, 1)),
    3744: ((126, 30, 1), (103, 9, 1)),
    3776: ((126, 30, 1), (103, 9, 1)),
    3784: ((282, 530, 1), (245, 4, 1)),
    3808: ((126, 30, 1), (103, 9, 1)),
}

HERE = Path(__file__).resolve().parent
CIRCUITS = HERE.parent / "lean/Rule54/Circuits"


def update(a, stride, rule, inner):
    """One cross-neighbourhood step on all interior bits at once."""
    l, r, u, d = a << 1, a >> 1, a << stride, a >> stride
    lr, ud = l ^ r, u ^ d
    h, v = l | r, u | d
    hh, vv = l & r, u & d
    cases = (~(h | v), (lr & ~v) | (ud & ~h), lr & ud,
             (hh & ~v) | (vv & ~h), (lr & vv) | (ud & hh), hh & vv)

    def select(bits):
        out = 0
        for j, mask in enumerate(cases):
            if bits >> j & 1:
                out |= mask
        return out

    return ((select(rule) & ~a) | (select(rule >> 6) & a)) & inner


def check_update(rule):
    """Compare the packed formula with all 32 elementary cases of this host."""
    for c, n, e, s, w in product((0, 1), repeat=5):
        a = (c << 12) | (n << 7) | (e << 13) | (s << 17) | (w << 11)
        k = n + e + s + w
        if k > 2 or (k == 2 and e == w):
            k += 1
        assert update(a, 5, rule, 1 << 12) == ((rule >> (6 * c + k)) & 1) << 12


class Box:
    """Packed blocks with the one-cell border of Universal/Blocks.lean."""

    def __init__(self, w, h):
        self.w, self.h, self.stride = w, h, w + 2
        self.down = h * self.stride
        self.row = (1 << w) - 1
        self.column = ((1 << self.down) - 1) // ((1 << self.stride) - 1)
        self.inner = self.column * self.row << (self.stride + 1)
        self.vertical = 3 * self.column << self.stride
        self.horizontal = (self.row << 1) | (self.row << (self.stride + 1))

    def pack(self, rows):
        s = "".join(line + ".." for line in rows).replace(".", "0").replace("#", "1")
        return int(s[::-1], 2) << (self.stride + 1)

    def frame(self, interior, edges):
        l, r, u, d = edges
        a = interior | ((l | (r << self.w) | u | (d << self.down)) & ~self.inner)
        assert a & self.vertical == l and (a >> self.w) & self.vertical == r
        assert a & self.horizontal == u and (a >> self.down) & self.horizontal == d
        return a


class Wire:
    """One still-wire certificate. The cap is padded to a whole block."""

    def __init__(self, c, paths, limit):
        self.rule, self.g, self.delay = c["rule"], c["steps"], c["delay"]
        self.px, self.zero = c["px"], int(c["zero"])
        self.box = Box(c["width"], c["height"])
        self.rest = self.box.pack(c["block"])
        self.caps = [self.box.pack(c["foot"])]
        foot = [list(line) for line in c["foot"]]
        for y, x, bit in c["signal"]:
            foot[y - self.box.h][x] = ".#"[bit]
        self.caps.append(self.box.pack(["".join(line) for line in foot]))
        self.limit, self.period = limit, 2
        self.paths = {}
        end = limit + self.period + 1
        for seam, alternatives in paths.items():
            for key, changes in alternatives.items():
                assert changes[0][0] == 0
                assert changes[-1][0] <= limit - (self.g if seam == "D" else 0)
                film = []
                for i, (tick, value) in enumerate(changes):
                    stop = changes[i + 1][0] if i + 1 < len(changes) else end
                    film.extend([value] * (stop - tick))
                self.paths[seam, key] = film
        assert self.paths["C", "0"] == self.paths["C", "1"]

    def edges(self, kind, t):
        p = self.paths
        if len(kind) == 1:
            side = p["C", kind][t]
            return side, side, p["D", kind][t], 0
        r, m, l = kind
        b = str(int(m) ^ (int(r) | int(l)))
        return (p["V", r + m][t], p["V", m + l][t],
                p["D", b][max(0, t - self.g)], p["D", r][t])

    def input_bit(self, kind):
        return int(kind[0])


class Stripe:
    """Three-addition Rule 54 stripe. See Universal/Stripe81/Finite.lean."""

    rule, g, delay, px, zero = 81, 516, 4, 19, 0
    limit, period = 528, 6

    def __init__(self):
        self.box = Box(64, 128)
        src = run_path(str(HERE / "stripe81.py"))
        src["compare_layout"]()
        self.rest = sum(1 << ((128 - (x + 124) % 128) * 66 + y + 17)
                        for name in ("base", "additions")
                        for y, xs in src[name].items() for x in xs)
        self.caps = [(7 << (4 * 66 + 19)) | (7 << (3 * 66 + 19)) | (m << (2 * 66 + 20))
                     | (3 << (3 * 66 + 29)) | (3 << (2 * 66 + 29)) for m in (0, 1)]

    def edges(self, kind, t):
        def trail(s, arrival, center, wide):
            if s < arrival:
                return 0
            return center if not s % 2 or s == arrival else wide

        def wire(arrival, row):
            center = 1 << (66 * row)
            return trail(t, arrival, center, (center >> 66) | center | (center << 66))

        quiet_v, quiet_h = (self.box.vertical, self.box.horizontal) if t % 2 else (0, 0)
        if not kind:
            return quiet_v, quiet_v, quiet_h, quiet_h

        def side(r, m):
            a = (wire(65, 112) << 1) | wire(67, 112) if m else 0
            b = wire(183, 73) | (wire(185, 73) << 1) if r ^ m else 0
            return quiet_v ^ a ^ b

        def port(m, s):
            v = quiet_h ^ (3 << (66 + 29)) if s % 2 else 0
            if m:
                a = 1 << 20
                b = 7 << 19
                v ^= (trail(s, 1, a, b) << 66) | trail(s, 3, a, b)
            return v

        if len(kind) == 1:
            return quiet_v, quiet_v, port(int(kind), t), quiet_h
        l, m, r = map(int, kind)
        return side(r, m), side(m, l), port(m ^ (l | r), t - 516), port(m, t)

    def input_bit(self, kind):
        return int(kind[1])


def histories(c, kind):
    """Check all four seams through recurrence and every input at the readout."""
    b = c.box
    a = c.rest if len(kind) == 3 else c.caps[int(kind)] if kind else 0
    assert a & b.inner == a
    for t in range(c.limit + c.period + 1):
        s = b.frame(a, c.edges(kind, t))
        if t == 0 and len(kind) == 3 and c.rule != 81:
            assert update(s, b.stride, c.rule, b.inner) == c.rest
        if c.rule == 81 and kind == "000" and t == 2:
            assert a == c.rest
        if t == c.limit:
            repeat = s
        if t == c.limit + c.period:
            assert s == repeat
            return
        yield a
        a = update(s, b.stride, c.rule, b.inner)


def check_shifts(c, phase, block, cap):
    """Overapproximate possible simultaneous matches by independent site tests.

    Each list records where 0 and 1 occur at least once, over all inputs
    and clocks of this phase. A data row with both colours must have both
    possible in one type of block. Each guard can see any type separately.
    """
    b, guards = c.box, GUARDS[c.rule]
    dynamic = (block[0] & block[1]) | (cap[0] & cap[1])
    possible = [block[i] | cap[i] for i in range(2)]
    possible[phase] |= b.inner  # uniform exterior

    # Convert each packed mask into an array indexed by x,y. Keep the frame
    # in the indexing to agree with the original mask convention.
    def unpack(pic):
        return format(pic, f"0{b.stride*(b.h+2)}b")[::-1]

    def index(x, y):
        return (y % b.h + 1) * b.stride + x % b.w + 1

    dyn = unpack(dynamic)
    can = list(map(unpack, possible))
    for x, y, value in guards:
        assert 0 <= x < b.w and 0 <= y < b.h
        assert (c.rest >> index(x, y)) & 1 == value

    hits = []
    for dy in range(b.h):
        for dx in range(b.w):
            if dyn[index(c.px + dx, b.h - 1 + dy)] == "0":
                continue
            if all(can[value][index(x + dx, y + dy)] == "1" for x, y, value in guards):
                hits.append((dx, dy))
    assert hits == ([(0, 0)] if phase == 0 else []), (c.rule, phase, hits[:10])
    # The uniform exterior makes the other colour mask full.
    return dynamic, possible[1 - phase]


def literal(n):
    """A balanced expression avoids parsing a single huge Lean numeral."""
    if n.bit_length() <= 8192:
        return hex(n)
    k = n.bit_length() // 2
    return f"(Nat.lor (Nat.shiftLeft {literal(n >> k)} {k}) {literal(n % (1 << k))})"


PREAMBLE = """
-- Generated by data/check_circuit_occurrence.py.
namespace CA.Weak.CircuitOccurrence
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 0
"""

END = "end CA.Weak.CircuitOccurrence\n"


def alignment_lemma(c, masks):
    """Only the masks' implication for translations is checked by this lemma."""
    guards = ", ".join(f"({x}, {y}, {str(bool(b)).lower()})" for x, y, b in GUARDS[c.rule])
    drift = 0 if c.rule == 81 else -1
    result = f"""
namespace Host{c.rule}
def chart : Chart := ⟨{c.box.w}, {c.box.h}, {c.g}, {c.delay}, {c.px}, {len(masks)},
   {drift}, {str(bool(c.zero)).lower()}, [{guards}]⟩
def full := 2^((chart.W+2)*(chart.H+2))-1
"""
    for q, (dynamic, rare) in enumerate(masks):
        result += f"def dyn{q} : Nat := {literal(dynamic)}\ndef rare{q} : Nat := {literal(rare)}\n"
    if c.rule == 81:
        result += """def masks : PackedMasks where
  dynamic q := if q == 0 then dyn0 else dyn1
  possible q b := if q == 0 then (if b then rare0 else full) else (if b then full else rare1)
"""
    else:
        result += """def masks : PackedMasks where
  dynamic _ := dyn0
  possible _ b := if b then rare0 else full
"""
    return result + f"""theorem aligned : Aligned chart (masks.view chart) := by
  apply PackedMasks.aligned
  decide +kernel
#print axioms aligned
end Host{c.rule}
"""


def wire_proof(c, masks):
    """Kernel proofs of coverage, readout and alignment for one wire tower."""
    def cases(name, test, count):
        rows = "(rowsOver tower.first tower.K)"
        return "\n".join([
            *(f"theorem {name}_{i} : {test} ({rows}.getD {i} fun _ => 0) = true := by decide +kernel"
              for i in range(count)),
            f"theorem {name} : {rows}.all ({test}) = true := all_of_getD _ _ fun i h => match i, h with",
            *(f"  | {i}, _ => {name}_{i}" for i in range(count)),
            *(f"  | {i}, _ => Wire.sameCap (w := {rows}.getD {i} fun _ => 0) "
              f"{name}_{i % count} rfl rfl" for i in range(count, 8)),
            "  | n + 8, h => absurd (show n + 8 < 8 from h) (by omega)",
        ])

    r = c.rule
    stop = " ∧ n < tower.d+2" if r in (452, 1476) else ""
    source = f"import CircuitWire\nimport Circuits.R{r}\n" + PREAMBLE + alignment_lemma(c, masks)
    return source + f"""
namespace Host{r}
open CA.Circuit{r}

def on (n : Nat) := decide (tower.d ≤ n{stop})
def host := Rule.ofNat {r}

theorem valid : tower.Valid host local54 :=
  ⟨by decide, CA.Shape.box_ok _ _ (by decide) (by decide), near, caps, blocks, blocks⟩

-- The two caps depend only on the first bit of the enumerated row.
{cases("coveredCaps", "Wire.checkCap tower masks host", 2)}

{cases("coveredBlocks", "Wire.checkBlock tower masks host on", 8)}

theorem model : Model chart (masks.view chart) host tower.plane :=
  Wire.model (g := chart.guards) valid
    (Wire.verified (m := masks) (on := on) valid.shape (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) coveredCaps coveredBlocks coveredBlocks)

theorem halting (z : Instance) :
    z.halts ↔ chart.hit (Rule.ofNat {r}) (tower.plane (queueWords
      (Detector.input z.machine (z.state,z.tape))).read) :=
  CircuitOccurrence.halting model aligned z

end Host{r}
""" + END


def verify(c):
    # The stripe has even generation time, so local and global parity
    # agree everywhere. For a wire tower take all times together.
    stripe = c.rule == 81
    phases = 2 if stripe else 1
    check_update(c.rule)
    assert 0 < c.delay < c.g and c.g % phases == c.delay % phases == 0
    assert c.delay + 2 < c.limit and c.period % phases == 0
    blocks = [[0, 0] for _ in range(phases)]
    caps = [[0, 0] for _ in range(phases)]
    pictures = {0: c.rest}
    b = c.box
    if stripe:
        for t, pic in enumerate(histories(c, "")):
            assert pic == (b.inner if t % 2 else 0)
    else:
        assert update(0, b.stride, c.rule, b.inner) == 0
    for size in (3, 1):
        for bits in product("01", repeat=size):
            kind = "".join(bits)
            for t, pic in enumerate(histories(c, kind)):
                phase = t % phases
                seen = (blocks if size == 3 else caps)[phase]
                seen[0] |= b.inner ^ pic
                seen[1] |= pic
                sample = pic >> (b.down + c.px + 1) & 1
                if size == 1:
                    assert sample == phase
                elif phase == 0:
                    if t == c.delay:
                        # A contiguous source word even gives a fixed rectangle.
                        assert pictures.setdefault(c.input_bit(kind), pic) == pic
                    # In 452 and 1476 the pulse lasts two steps. The other
                    # admissible readouts stay valid even in the eventual cycle.
                    on = t >= c.delay and (c.rule not in (452, 1476) or t < c.delay + 2)
                    assert sample == (c.zero ^ (on and c.input_bit(kind))), (c.rule, t, kind)
    masks = [check_shifts(c, q, blocks[q], caps[q]) for q in range(phases)]
    changes = (pictures[0] ^ pictures[1]).bit_count()
    assert changes in (1, 2)
    print(f"{c.rule:4}  {b.w:3} x {b.h:3}   {phases*b.w*b.h:6} cases   "
          f"{len(GUARDS[c.rule])} guards   {changes} differing site(s)   only aligned reads", flush=True)
    return masks


def main():
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rules", type=int, nargs="*", help="representatives to check (default all)")
    parser.add_argument("--lean", type=Path, help="write the optional Lean mask alignment checks to this file")
    parser.add_argument("--wire-proofs", type=Path, help="write complete Lean proofs for wires to this directory")
    args = parser.parse_args()
    selected = set(args.rules) if args.rules else set(GUARDS)
    if not selected <= GUARDS.keys():
        parser.error(f"Unknown circuit hosts {sorted(selected - GUARDS.keys())}")
    codes = run_path(str(CIRCUITS / "generate.py"))
    wires = list(codes["circuits"]())
    assert [81] + [c["rule"] for c in wires] == list(GUARDS)
    certs = []
    if args.wire_proofs:
        args.wire_proofs.mkdir(parents=True, exist_ok=True)

    def check(c):
        masks = verify(c)
        if args.lean:
            certs.append(alignment_lemma(c, masks))
        if args.wire_proofs and c.rule != 81:
            path = args.wire_proofs / f"R{c.rule}.lean"
            path.write_text(wire_proof(c, masks))

    if 81 in selected:
        check(Stripe())
    if selected - {81}:
        with TemporaryDirectory() as temp:
            sim = Path(temp) / "films"
            subprocess.run(["c++", "-O3", "-std=c++17", CIRCUITS / "films.cpp", "-o", sim], check=True)
            for c in wires:
                if c["rule"] in selected:
                    check(Wire(c, *codes["films"](sim, c)))
    if args.lean:
        args.lean.write_text("import CircuitMasks\n" + PREAMBLE + "".join(certs) + END)
    print(f"Verified the finite alignment and readout conditions for {len(selected)} hosts.")


if __name__ == "__main__":
    main()
