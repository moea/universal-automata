import SparseModel
import ShortDetector

/-! Finite obligations for a sparse unrestricted observer. Eight source
bits and four additional alignment bits suffice to force each probe at
the intended position. Test every phase and shift against local triples.
Any surviving interpretation must recover all eight source bits. -/
namespace CA.Weak.Occurrence.Sparse
open Detector.Unrestricted

/-- The eight sites alone imply halting. At the intended alignment we
also know the two overlapping triples 001 and 011 around offsets 4 and 5. -/
def required : List Int := Short.probes.map Prod.fst
def available : List Int := required ++ [3,4,5,6]

def bit (i : Int) : Bool :=
  [0,4*Detector.Unrestricted.gap-4,4*Detector.Unrestricted.gap+39984-7,5,6].contains i

def admissible (i : Int) (b : Bool) : Prop := i ∈ available → b = bit i
instance (i b) : Decidable (admissible i b) := by unfold admissible; infer_instance

/-- Test the heights of all probes, including those at the two edges. -/
def inside (v : View) (cut : Option Int) (y : Int) : Prop :=
  match cut with
  | none => True
  | some c => c+1-(v.h : Int) ≤ y ∧ y ≤ c
instance (v cut y) : Decidable (inside v cut y) := by cases cut <;> unfold inside <;> infer_instance

def forced (v : View) (cut : Option Int) (q : Probe) : Prop :=
  q.j < v.g ∧ inside v cut q.y ∧ q.i ∈ available ∧
  ∀ l b : Bool, admissible (q.i-1) l → admissible (q.i+1) b →
    sample v cut false 0 q.i q.y l (bit q.i) b q.j = q.b
instance (v cut q) : Decidable (forced v cut q) := by unfold forced; infer_instance

/-- At a given time, subcolumn offset and two spatial shifts,
which source triples agree with all samples at offset i? -/
def fits (v : View) (cut : Option Int) (ps : List Probe)
    (p : Bool) (u d x : Nat) (y i : Int) (l a b : Bool) : Prop :=
  ∀ q ∈ ps.filter (fun q => q.i == i),
    sample v cut p u (x+i) (y+q.y) l a b (d+q.j) = q.b
instance (v cut ps p u d x y i l a b) : Decidable (fits v cut ps p u d x y i l a b) := by
  unfold fits; infer_instance

/-- Adjacent offsets 4 and 5 have two common bits. Every other position
only needs a separately compatible triple. For a feasible alignment the
eight bits must all be at the centres or all at the right neighbours.
The choice of source origin is shared by the entire pattern. -/
def decodes (v : View) (cut : Option Int) (ps : List Probe)
    (p : Bool) (u d x : Nat) (y : Int) : Prop :=
  let ok := fits v cut ps p u d x y
  (∃ a b : Bool, (∃ l, ok 4 l a b) ∧ ∃ c, ok 5 a b c) →
  -- Try decoding first. In that case no further feasibility test is needed.
  ((∀ i ∈ required, ∀ l b, ¬ok i l (!(bit i)) b) ∨
   (∀ i ∈ required, ∀ l a, ¬ok i l a (!(bit i)))) ∨
  ¬(∀ i ∈ available, ∃ l a b, ok i l a b)
instance (v cut ps p u d x y) : Decidable (decodes v cut ps p u d x y) := by
  unfold decodes; dsimp only; infer_instance

/-- The possible overlapping translations of one band and one copy of
each exterior residue suffice. A periodic orbit has only h cases. -/
def shifts (v : View) (cut : Option Int) : List Int :=
  match cut with
  | none => (List.range v.h).map Int.ofNat
  | some _ => (List.range (3*v.h-1)).map (fun k : Nat => (k : Int)+1-v.h)

def physical (v : View) (q : Probe) : Int × Int × Bool :=
  (v.g*q.i + q.j, q.y, q.b)

/-- Count distinct physical positions, without regard to colour. -/
def valid (v : View) (cut : Option Int) (ps : List Probe) : Prop :=
  (ps.length ≤ 12 ∧ ((ps.map (physical v)).map fun p => (p.1,p.2.1)).Nodup) ∧
  (∀ q ∈ ps, forced v cut q) ∧
  ∀ p : Bool, ∀ u ∈ List.range v.g, ∀ d ∈ List.range v.g, ∀ x ∈ List.range v.w,
    ∀ y ∈ shifts v cut, decodes v cut ps p u d x y

instance (v cut ps) : Decidable (valid v cut ps) := by unfold valid; infer_instance

end CA.Weak.Occurrence.Sparse
