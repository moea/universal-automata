import MarkerReduction
import Lean.Elab.Command

/-! The single-diagonal reductions with explicit rule numbers.
Each exchanged rule uses the same list with opposite colours. -/
namespace CA.SerialLine
open Rule54Lean Tag SourceMachine Gate.Node.System
variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

theorem rule453 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 453).ca.step (2*t) (Gate.draw (Planar.anySites M z)) 0 0 = true :=
  Planar.even M z

theorem rule1739 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 1739).ca.step (2*t) (neg (Gate.draw (Planar.anySites M z))) 0 0 = false :=
  Planar.even_dual M z

theorem anyTick453 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 453).ca.step t (Gate.draw (Planar.anySites M z)) 0 0 = true :=
  Planar.any_tick M z

theorem anyTick1739 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 1739).ca.step t (neg (Gate.draw (Planar.anySites M z))) 0 0 = false :=
  Planar.any_tick_dual M z

def pairRoots : Array Lean.Name :=
  #[``CA.SerialLine.rule453, ``CA.SerialLine.rule1739, ``CA.SerialLine.anyTick453, ``CA.SerialLine.anyTick1739,
    ``CA.SerialLine.Planar.marker_family]

#print axioms anyTick453
#print axioms anyTick1739
#print axioms rule453
#print axioms rule1739
end CA.SerialLine
