import GateStrong
import SeedList

/-! Definition 2 with a one-cell observation at the origin, at precisely
the nonnegative even times. Both finite starts use the same list of
sites, with opposite assignments of the two symbols. -/
namespace CA.Strong
open Rule54Lean Tag SourceMachine Gate.Node.System
variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

theorem rule461 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 461).ca.step (2*t) (Gate.draw (sites M z)) 0 0 = true := by
  rw [draw_sites]
  exact (strong M z).symm

theorem rule1227 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 1227).ca.step (2*t) (neg (Gate.draw (sites M z))) 0 0 = false := by
  rw [draw_sites]
  exact (strong1227 M z).symm

#print axioms rule461
#print axioms rule1227
end CA.Strong
