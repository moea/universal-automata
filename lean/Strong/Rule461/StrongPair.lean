import AnyTick

/-! Two fixed-site reductions. The absorbing terminal uses the even ticks.
The replacement terminal uses every tick and a different list of sites.
Each exchanged rule uses the same list as its host, with opposite colours. -/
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

theorem anyTick461 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 461).ca.step t (Gate.draw (AnyTick.sites M z)) 0 0 = true :=
  AnyTick.rule M z

theorem anyTick1227 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 1227).ca.step t (neg (Gate.draw (AnyTick.sites M z))) 0 0 = false :=
  AnyTick.dual M z

#print axioms anyTick461
#print axioms anyTick1227
#print axioms rule461
#print axioms rule1227
end CA.Strong
