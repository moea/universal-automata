import Host
import GateReality
import ProgramWiring
import Reduction

/-! The observer reads the halt line of a simulation of an arbitrary
finite binary machine. Shape, location and sampling period are fixed. -/
namespace CA.Gate.Node.System
open Rule54Lean Tag SourceMachine Stream15
open Echo.Port.Cross.Layout (setup)
open Board.Program
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

def program := prepare (setup hostRule (by decide)) M z

def word := Loader.ofFrame (Hardware.delay (Stream15.input M z).row.length)
    (Stream15.input M z) (Loader.width_pos M z)

theorem train : (program M z).train = (word M z).train := rfl

def installed := seed (program M z).run (program M z).traffic (word M z).train

theorem simulation (links : Matches (program M z).run.s)
    (clear : independent (program M z).run.s) :
    Assembly.Bounded (installed M z) ∧
    ((∃ t, Gate.run hostRule (2*t) (installed M z) 0 0 = true) ↔
      ∃ k, StopsIn (U15Universal.sourceStep M) k z) := by
  let p := program M z
  have writes : p.CorrectWrites := consistent (setup hostRule (by decide)) M z
  have realized := autonomous p.run p.traffic p.train
      (p.alignment writes) p.clock_mark links clear
  have detected : (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
      ∃ q, Board.out_halt (p.run.e q) = true := reduction (setup hostRule (by decide)) M z
  exact ⟨realized.1,realized.2.2.trans detected.symm⟩

#print axioms word
#print axioms simulation
end CA.Gate.Node.System
