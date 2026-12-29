import FirstHit

/-! One finite list per host works for both observation schedules.
Each exchanged rule uses the same list with opposite colours. -/
namespace CA.Strong
open Rule54Lean Tag SourceMachine Gate.Node.System
variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

theorem rule453 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 453).ca.step (2*t) (Gate.draw (AnyTick.sites M z)) 0 0 = true :=
  AnyTick.common_even M z

theorem rule1739 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 1739).ca.step (2*t) (neg (Gate.draw (AnyTick.sites M z))) 0 0 = false :=
  AnyTick.common_even_dual M z

theorem anyTick453 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 453).ca.step t (Gate.draw (AnyTick.sites M z)) 0 0 = true :=
  AnyTick.rule M z

theorem anyTick1739 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 1739).ca.step t (neg (Gate.draw (AnyTick.sites M z))) 0 0 = false :=
  AnyTick.dual M z

#print axioms anyTick453
#print axioms anyTick1739
#print axioms rule453
#print axioms rule1739
end CA.Strong
