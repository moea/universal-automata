import MarkerReduction
import Lean.Elab.Command

/-! The single-diagonal reductions with explicit rule numbers.
Each exchanged rule uses the same list with opposite colours. -/
namespace CA.SerialLine
open Rule54Lean Tag SourceMachine Gate.Node.System
variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

theorem rule461 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 461).ca.step (2*t) (Gate.draw (Planar.anySites M z)) 0 0 = true :=
  Planar.even M z

theorem rule1227 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 1227).ca.step (2*t) (neg (Gate.draw (Planar.anySites M z))) 0 0 = false :=
  Planar.even_dual M z

theorem anyTick461 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 461).ca.step t (Gate.draw (Planar.anySites M z)) 0 0 = true :=
  Planar.any_tick M z

theorem anyTick1227 :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ t, iter (Rule.ofNat 1227).ca.step t (neg (Gate.draw (Planar.anySites M z))) 0 0 = false :=
  Planar.any_tick_dual M z

def pairRoots : Array Lean.Name :=
  #[``CA.SerialLine.rule461, ``CA.SerialLine.rule1227, ``CA.SerialLine.anyTick461, ``CA.SerialLine.anyTick1227,
    ``CA.SerialLine.Planar.marker_family]

#print axioms anyTick461
#print axioms anyTick1227
#print axioms rule461
#print axioms rule1227
end CA.SerialLine
