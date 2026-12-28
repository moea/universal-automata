import GateUniversal
import GateWorld
import ZoneProof

/-! Autonomous simulation with finite support and a fixed observer.
The initial scene, radius and readout need no timing or layout certificate
from the caller. -/
namespace CA.Gate.Node.System
open Rule54Lean Tag SourceMachine
open Fabric.Path

theorem distinct : Distinct := Zones.distinct

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

theorem strong :
    (∃ t, run 453 (2*t) (encode M z) 0 0 = true) ↔
      ∃ k, StopsIn (U15Universal.sourceStep M) k z :=
  observe M z (matching _) (isolated distinct _)

theorem strong1739 :
    (∃ t, run 1739 (2*t) (neg (encode M z)) 0 0 = false) ↔
      ∃ k, StopsIn (U15Universal.sourceStep M) k z :=
  (conjugate _).trans (strong M z)

#print axioms distinct
#print axioms strong
#print axioms strong1739
end CA.Gate.Node.System
