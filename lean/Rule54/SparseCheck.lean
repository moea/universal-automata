import SparseModel
import PlanarSource

/-! Finite obligations for a sparse unrestricted observer.
At the intended alignment each probe is forced by its source bit alone.
At other alignments allow an independent source triple per offset.
Every feasible alignment must recover all eight bits at a common origin. -/
namespace CA.Weak.Occurrence.Sparse

abbrev required := PlanarSource.required
abbrev bit := PlanarSource.bit

/-- Test the heights of all probes, including those at the two edges. -/
def inside (v : View) (cut : Option Int) (y : Int) : Prop :=
  match cut with
  | none => True
  | some c => c+1-(v.h : Int) ≤ y ∧ y ≤ c
instance (v cut y) : Decidable (inside v cut y) := by cases cut <;> unfold inside <;> infer_instance

def forced (v : View) (cut : Option Int) (q : Probe) : Prop :=
  q.j < v.g ∧ inside v cut q.y ∧ q.i ∈ required ∧
  ∀ l b : Bool,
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

/-- For a feasible alignment the eight bits must all be at the centres
or all at the right neighbours.
The choice of source origin is shared by the entire pattern. -/
def decodes (v : View) (cut : Option Int) (ps : List Probe)
    (p : Bool) (u d x : Nat) (y : Int) : Prop :=
  let ok := fits v cut ps p u d x y
  -- Try decoding first. In that case no further feasibility test is needed.
  ((∀ i ∈ required, ∀ l b, ¬ok i l (!(bit i)) b) ∨
   (∀ i ∈ required, ∀ l a, ¬ok i l a (!(bit i)))) ∨
  ¬(∀ i ∈ required, ∃ l a b, ok i l a b)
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
  (ps.length ≤ 10 ∧ ((ps.map (physical v)).map fun p => (p.1,p.2.1)).Nodup) ∧
  (∀ q ∈ ps, forced v cut q) ∧
  ∀ p : Bool, ∀ u ∈ List.range v.g, ∀ d ∈ List.range v.g, ∀ x ∈ List.range v.w,
    ∀ y ∈ shifts v cut, decodes v cut ps p u d x y

instance (v cut ps) : Decidable (valid v cut ps) := by unfold valid; infer_instance

end CA.Weak.Occurrence.Sparse
