/-
Common clock construction for intrinsic universality. Compiled.bound proves the cost of the clock layout for any scheduled
circuit. Logic checks auxiliary facts about building schedules from local rules.
The unconditional proof of Theorem C is in Universal.Crossing.
-/
import Universal.Clock.Logic

namespace CA.Clock

/-- Common clock comparison in Section 10. h counts layers before the return to the register bank. -/
theorem Compiled.binary_budget {B : Automaton (Fin 2)} {n : Int} {h : Nat}
    (C : Compiled B n h) (labels : n ≤ 560) (layers : h + 1 ≤ 17) :
    ∃ W T, W ≤ (23296000 : Int) ∧ T ≤ (5117952000 : Nat) ∧
      Runs (Street Planar.out).step B.step W T := by
  refine ⟨_, _, ?_, ?_, C.bound⟩
  · omega
  · have k : 537600 * n.toNat ≤ 537600 * 560 := by omega
    exact Nat.mul_le_mul k layers

#print axioms Compiled.binary_budget
end CA.Clock
