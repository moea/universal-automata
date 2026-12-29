import FreeWord

/-! An eight-site observer on the original Rule 54 row.
The matching time and origin are arbitrary. -/
namespace Detector.Unrestricted.Short
open Rule54 Rule54Lean Manifest Program

def station (r : Row) (X : Int) : Prop :=
  r X = true ∧ r (X+12) = false ∧ r (X+43) = false

def ends (r : Row) (X : Int) : Prop :=
  r (X-4) = true ∧ r X = false ∧ r (X+39984-7) = true ∧ r (X+39984+1) = false

instance (r X) : Decidable (station r X) := by unfold station; infer_instance
instance (r X) : Decidable (ends r X) := by unfold ends; infer_instance

structure Hit (r : Row) (X : Int) : Prop where
  marker : r (X-4*reach+9) = false
  front : station r X
  train : ends r (X+4*gap)

theorem cone (s : Nat) (r t : Row) (i j : Int)
    (h : ∀ d : Int, -(s:Int) ≤ d → d ≤ s → r (i+d) = t (j+d)) :
    steps s r i = steps s t j := by
  induction s generalizing i j with
  | zero => simpa using h 0 (by decide) (by decide)
  | succ s ih =>
    have eq (k : Int) (lo : -1 ≤ k) (hi : k ≤ 1) :
        steps s r (i+k) = steps s t (j+k) := by
      apply ih
      intro d a b
      rw [Int.add_assoc,Int.add_assoc]
      exact h _ (by omega) (by omega)
    rw [steps,steps,step,step,Int.sub_eq_add_neg,Int.sub_eq_add_neg,
        eq (-1) (by decide) (by decide),eq 1 (by decide) (by decide)]
    have m := eq 0 (by decide) (by decide)
    simp only [Int.add_zero] at m
    rw [m]

end Detector.Unrestricted.Short
