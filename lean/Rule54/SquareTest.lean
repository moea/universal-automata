import FreeWord
import PlanarGrid

/-! Filled squares on the actual inputs of the planar tests. Only values
inside the indicated finite square are prescribed. The compact loader
fixes a whole source interval in the forward direction. The converse
can still use the eight distinguished bits. -/
namespace CA.Weak

def SquareHit (r : Rule) (c : Config Bool) (N : Int) (H : Config Bool) : Prop :=
  ∃ (t : Nat) (X Y : Int), ∀ i j : Int, 0 ≤ i → i < N → 0 ≤ j → j < N →
    iter r.ca.step t c (X+i) (Y+j) = H i j

namespace PlanarSource
open Detector.Unrestricted

def Valid (v : Rule54.Row) : Prop := ∀ i ∈ available, v i = bit i

def Display (v a : Rule54.Row) (P : Prop) : Prop :=
  P → ∃ (t : Nat) (X : Int), ∀ i : Int, lo-2 ≤ i → i ≤ hi+1 →
    Rule54.steps (4*t) a (4*X+i) = v i

end PlanarSource

def SquareReads (v : Rule54.Row) (r : Rule) (f : Rule54.Row → Config Bool) : Prop :=
  ∃ (N : Int) (H : Config Bool), 0 < N ∧ ∀ a P, PlanarSource.Ready a P →
    PlanarSource.Display v a P → (P ↔ SquareHit r (f a) N H)

end CA.Weak
