import Host
import GateProgram
import PhysicalSeed

/-! Reduction to a finite physical starting picture depending only on
the finite binary machine and its input. The second host is obtained
by exchanging the states. -/
namespace CA.Gate.Node.System
open Rule54Lean Tag SourceMachine Stream15
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

def encode : Scene := physical (word M z)
def extent : Nat := radius (word M z)

theorem exterior (x y : Int) (far : extent M z < dist x y) :
    encode M z x y = false := outside _ _ _ far

theorem starts : installed M z = encode M z :=
  seed_eq (program M z).run (program M z).traffic (word M z)
    (program M z).clock_mark (program M z).start_blank

theorem observe (links : Matches (program M z).run.s)
    (clear : independent (program M z).run.s) :
    (∃ t, run hostRule (2*t) (encode M z) 0 0 = true) ↔
      ∃ k, StopsIn (U15Universal.sourceStep M) k z := by
  rw [←starts]
  exact (simulation _ _ links clear).2

theorem exchange : Rule.ofNat dualRule = (Rule.ofNat hostRule).exch := by
  have b : ∀ i, (Rule.ofNat dualRule).born i = (Rule.ofNat hostRule).exch.born i := by decide +kernel
  have s : ∀ i, (Rule.ofNat dualRule).surv i = (Rule.ofNat hostRule).exch.surv i := by decide +kernel
  exact congr (congrArg Rule.mk (funext b)) (funext s)

theorem conjugate (x : Scene) :
    (∃ t, run dualRule (2*t) (neg x) 0 0 = false) ↔
      ∃ t, run hostRule (2*t) x 0 0 = true := by
  apply exists_congr
  intro t
  unfold run
  rw [exchange,Rule.iter_exch]
  simp [neg]

#print axioms encode
#print axioms extent
#print axioms exterior
#print axioms starts
#print axioms observe
#print axioms conjugate
end CA.Gate.Node.System
