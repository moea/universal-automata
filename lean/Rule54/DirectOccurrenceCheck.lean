import Direct54

/-! Finite checks for lifting an unrestricted Rule 54 pattern through
all 296 direct codes. A match must agree on every row of one vertical
period. Two adjacent source bits, 01, force any surviving alignment to
decode every observed column correctly. The two-tick codes also check
the intermediate state and matches shifted by a single physical column. -/
namespace CA.Weak.Occurrence
open Detector Staggered

/-- A source cell occupies g columns and lasts g physical ticks.
At time g*t+u, column g*x+j depends on the parity of t, the position
and the source triple at x. For g=2 we also need j=2, the first column
of the following cell, to check matches starting between cells. -/
structure View where
  w : Nat
  g : Nat
  h : Nat
  cell : Bool → Nat → Int → Int → Bool → Bool → Bool → Nat → Bool

namespace View

variable (v : View)

/-- Compare the intended block to one candidate interpretation.
p is the source phase, u the elapsed physical time in that round,
d the horizontal subcolumn offset, and x and y the unknown residues. -/
def agrees (p : Bool) (u d x y : Nat) (i : Int) (l a b l' a' b' : Bool) : Prop :=
  ∀ j ∈ List.range v.g, ∀ k ∈ List.range v.h,
    v.cell false 0 i k l a b j =
    v.cell p u (x+i) ((y : Int)+k) l' a' b' (d+j)

instance (p : Bool) (u d x y : Nat) (i : Int) (l a b l' a' b' : Bool) :
    Decidable (v.agrees p u d x y i l a b l' a' b') := by unfold agrees; infer_instance

/-- The source triples 001 and 011 overlap. The actual triples
admitting the two matching blocks have to overlap too. -/
def front (p : Bool) (u d x y : Nat) : Prop :=
  ∃ a b : Bool, (∃ l, v.agrees p u d x y 4 false false true l a b) ∧
    ∃ c, v.agrees p u d x y 5 false true true a b c

instance (p : Bool) (u d x y : Nat) : Decidable (v.front p u d x y) := by
  unfold front; infer_instance

def decodes (p : Bool) (u d x y : Nat) : Prop :=
  ∀ i ∈ List.range v.w, ∀ l a b l' b' : Bool,
    ¬ v.agrees p u d x y i l a b l' (!a) b'

instance (p : Bool) (u d x y : Nat) : Decidable (v.decodes p u d x y) := by
  unfold decodes; infer_instance

def valid : Prop :=
  v.g * v.h ≤ 24 ∧
  ∀ p : Bool, ∀ u ∈ List.range v.g, ∀ d ∈ List.range v.g,
  ∀ x ∈ List.range v.w, ∀ y ∈ List.range v.h, v.front p u d x y → v.decodes p u d x y

instance : Decidable v.valid := by unfold valid; infer_instance

end View

def single (s : Staggered.Code) : View :=
  ⟨s.w, 1, s.h, fun p _ x y l a b _ => pixel s p x y l a b⟩

def pair (s : PairTile.Tile) (n : Nat) : View :=
  ⟨1, 2, s.h, fun _ u _ y l a b j =>
    if u = 0 then PairTile.pix s (if j = 2 then b else a) (j == 1) y
    else if j = 0 then PairTile.half s n l a false y
    else PairTile.half s n a b (j == 1) y⟩

def spacer (s : Double.Tile) (n : Nat) : View :=
  ⟨2, 2, s.rows.length, fun p u x y _ a b j =>
    let q := Double.upper p x
    if u = 0 then
      if j = 0 then Double.data s q a y
      else if j = 1 then Double.spacer s y else Double.data s (!q) b y
    else if j = 0 then Double.first s (Rule.ofNat n) q a y
    else if j = 1 then Double.between s (Rule.ofNat n) q a b y
    else Double.first s (Rule.ofNat n) (!q) b y⟩

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Many rules have exactly the same column assignment. Test each
-- distinct one-step code once and check coverage against the source lists.
deriving instance DecidableEq for CA.Weak.Staggered.Code
private def columns := ((translated ++ cert).map Prod.snd).eraseDups
private theorem covered : ∀ z ∈ translated ++ cert, z.2 ∈ columns := by decide +kernel
private theorem good_columns : ∀ s ∈ columns, (s.w:Int) ∣ 4 ∧ (single s).valid := by decide +kernel
theorem singles : ∀ z ∈ translated ++ cert, (z.2.w : Int) ∣ 4 ∧ (single z.2).valid :=
  fun z h => good_columns z.2 (covered z h)

theorem pairs : ∀ z ∈ Pairs.cert, (pair z.2 z.1).valid := by decide +kernel

theorem spacers : ∀ z ∈ Double.cert, (spacer z.2 z.1).valid := by decide +kernel
end
end CA.Weak.Occurrence
