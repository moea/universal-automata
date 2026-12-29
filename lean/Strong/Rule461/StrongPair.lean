import FirstHit

/-! One finite list per host works for both observation schedules.
Each exchanged rule uses the same list with opposite colours. -/
namespace CA.Strong
open Rule54Lean Tag SourceMachine Gate.Node.System
variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

theorem rule461 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 461).ca.step (2*t) (Gate.draw (AnyTick.sites M z)) 0 0 = true :=
  AnyTick.common_even M z

theorem rule1227 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 1227).ca.step (2*t) (neg (Gate.draw (AnyTick.sites M z))) 0 0 = false :=
  AnyTick.common_even_dual M z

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
