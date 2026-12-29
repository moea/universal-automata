import StrongPair
import OneState
namespace CA.Strong.Example
open Gate

/-- The observer fires on the marked input. -/
theorem fires :
    ∃ t, run 453 (2*t) (draw (AnyTick.sites search (initial true))) 0 0 = true :=
  (rule453 _ _).mp marked

/-- On the empty tape the same cell stays dark at every sampling time. -/
theorem silent (t : Nat) :
    run 453 (2*t) (draw (AnyTick.sites search (initial false))) 0 0 = false := by
  apply Bool.eq_false_iff.mpr
  exact fun h => forever ((rule453 _ _).mpr ⟨t,h⟩)

/-- The fixed physical observation distinguishes the two finite starts. -/
theorem different : AnyTick.sites search (initial true) ≠ AnyTick.sites search (initial false) := by
  intro eq
  obtain ⟨t,h⟩ := fires
  rw [eq,silent] at h
  exact Bool.false_ne_true h

#print axioms fires
#print axioms silent
#print axioms different
end CA.Strong.Example
