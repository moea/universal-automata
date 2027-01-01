import ZoneMarkerReduction
import ZoneTime
import Lean.Elab.Command

/-! The results of the zone installation with explicit rule numbers. Each
exchanged rule uses the same list with opposite colours. `N` is the number of
states of the source machine, `size z.2` the number of tape cells beside the
scanned one and `t` the number of steps before the stop. -/
namespace CA.ZoneLine
set_option exponentiation.threshold 400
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

/-- The first hit comes at a polynomial tick. -/
theorem polynomial461 (t : Nat) (stop : StopsIn (U15Universal.sourceStep M) t z) :
    ∃ n, n < 2^269*(N^6*(t+1)^4*(RadiusLower.size z.2+t+3)^8) ∧
      iter (Rule.ofNat 461).ca.step n (Gate.draw (Planar.anySites M z)) 0 0 = true ∧
      ∀ k, k < n → iter (Rule.ofNat 461).ca.step k (Gate.draw (Planar.anySites M z)) 0 0 = false :=
  Planar.polynomial_hit M z t stop

theorem polynomial1227 (t : Nat) (stop : StopsIn (U15Universal.sourceStep M) t z) :
    ∃ n, n < 2^269*(N^6*(t+1)^4*(RadiusLower.size z.2+t+3)^8) ∧
      iter (Rule.ofNat 1227).ca.step n (neg (Gate.draw (Planar.anySites M z))) 0 0 = false ∧
      ∀ k, k < n → iter (Rule.ofNat 1227).ca.step k (neg (Gate.draw (Planar.anySites M z))) 0 0 = true :=
  Planar.polynomial_hit_dual M z t stop

def pairRoots : Array Lean.Name :=
  #[``CA.ZoneLine.rule461, ``CA.ZoneLine.rule1227, ``CA.ZoneLine.anyTick461, ``CA.ZoneLine.anyTick1227,
    ``CA.ZoneLine.polynomial461, ``CA.ZoneLine.polynomial1227,
    ``CA.ZoneLine.Planar.marker_family]

#print axioms polynomial461
#print axioms polynomial1227
#print axioms anyTick461
#print axioms anyTick1227
#print axioms rule461
#print axioms rule1227
end CA.ZoneLine
