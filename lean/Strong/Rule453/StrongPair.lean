import GateStrong
import SeedList

/-! Definition 2 with a one-cell observation at the origin, at precisely
the nonnegative even times. Both finite starts use the same list of
sites, with opposite assignments of the two symbols. -/
namespace CA.Strong
open Rule54Lean Tag SourceMachine Gate.Node.System
variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

theorem rule453 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 453).ca.step (2*t) (Gate.draw (sites M z)) 0 0 = true := by
  rw [draw_sites]
  exact (strong M z).symm

theorem rule1739 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 1739).ca.step (2*t) (neg (Gate.draw (sites M z))) 0 0 = false := by
  rw [draw_sites]
  exact (strong1739 M z).symm

#print axioms rule453
#print axioms rule1739
end CA.Strong
