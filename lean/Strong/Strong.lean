import Strong.Nine453
import Strong.Nine461
import Strong.Serial453
import Strong.Serial461
import InstanceBinary

/-! # Finite starts for both hosts and both memory layouts

`CA.Strong.correct layout host M z` gives both observation schedules and
their colour exchanges on a single list of sites. Time zero is included.
The first hit, when there is one, occurs at an even time. -/
namespace CA.Strong
open Rule54Lean Tag SourceMachine Gate

inductive Layout where
  | nine
  | serial

inductive Host where
  | r453
  | r461

def Host.number : Host → Nat
  | .r453 => 453
  | .r461 => 461

def Host.exchange : Host → Nat
  | .r453 => 1739
  | .r461 => 1227

variable {N : Nat}

/-- The list for a given machine and input depends on the host and layout,
but neither the sampling schedule nor the polarity of the observer. -/
noncomputable def sites (layout : Layout) (host : Host) (M : Machine (Fin N)) (z : Fin N × Tape) :
    Sites :=
  match layout, host with
  | .nine,   .r453 => _root_.Strong.Nine453.CA.AnyTick.sites M z
  | .nine,   .r461 => _root_.Strong.Nine461.CA.AnyTick.sites M z
  | .serial, .r453 => _root_.Strong.Serial453.CA.SerialLine.Planar.anySites M z
  | .serial, .r461 => _root_.Strong.Serial461.CA.SerialLine.Planar.anySites M z

/-- Theorem H′ and its even-sampling consequence H on the same list. -/
structure Reduction (r d : Nat) (s : Sites) (halts : Prop) : Prop where
  even : halts ↔ ∃ t, run r (2*t) (draw s) 0 0 = true
  anyTick : halts ↔ ∃ t, run r t (draw s) 0 0 = true
  evenDual : halts ↔ ∃ t, run d (2*t) (neg (draw s)) 0 0 = false
  anyTickDual : halts ↔ ∃ t, run d t (neg (draw s)) 0 0 = false
  firstEven : halts ↔ ∃ t, run r (2*t) (draw s) 0 0 = true ∧
    ∀ j, j < 2*t → run r j (draw s) 0 0 = false

theorem correct (layout : Layout) (host : Host) (M : Machine (Fin N)) (z : Fin N × Tape) :
    Reduction host.number host.exchange (sites layout host M z)
      (∃ k, StopsIn (U15Universal.sourceStep M) k z) := by
  cases layout <;> cases host
  · exact ⟨_root_.Strong.Nine453.CA.Strong.rule453 M z,
           _root_.Strong.Nine453.CA.Strong.anyTick453 M z,
           _root_.Strong.Nine453.CA.Strong.rule1739 M z,
           _root_.Strong.Nine453.CA.Strong.anyTick1739 M z,
           _root_.Strong.Nine453.CA.AnyTick.first_even M z⟩
  · exact ⟨_root_.Strong.Nine461.CA.Strong.rule461 M z,
           _root_.Strong.Nine461.CA.Strong.anyTick461 M z,
           _root_.Strong.Nine461.CA.Strong.rule1227 M z,
           _root_.Strong.Nine461.CA.Strong.anyTick1227 M z,
           _root_.Strong.Nine461.CA.AnyTick.first_even M z⟩
  · exact ⟨_root_.Strong.Serial453.CA.SerialLine.rule453 M z,
           _root_.Strong.Serial453.CA.SerialLine.anyTick453 M z,
           _root_.Strong.Serial453.CA.SerialLine.rule1739 M z,
           _root_.Strong.Serial453.CA.SerialLine.anyTick1739 M z,
           _root_.Strong.Serial453.CA.SerialLine.Planar.first_even M z⟩
  · exact ⟨_root_.Strong.Serial461.CA.SerialLine.rule461 M z,
           _root_.Strong.Serial461.CA.SerialLine.anyTick461 M z,
           _root_.Strong.Serial461.CA.SerialLine.rule1227 M z,
           _root_.Strong.Serial461.CA.SerialLine.anyTick1227 M z,
           _root_.Strong.Serial461.CA.SerialLine.Planar.first_even M z⟩

open Weak.InstanceBinary (Bits haltingCode read_halts)

/-- The same construction on arbitrary strings in the format of Paper III,
Appendix D. A malformed string selects a nonhalting source machine. -/
noncomputable def binarySites (layout : Layout) (host : Host) (bits : Bits) : Sites :=
  let z := Weak.InstanceBinary.read bits
  sites layout host z.machine (z.state,z.tape)

theorem binary (layout : Layout) (host : Host) (bits : Bits) :
    Reduction host.number host.exchange (binarySites layout host bits) (haltingCode bits) := by
  rw [← read_halts]
  let z := Weak.InstanceBinary.read bits
  exact correct layout host z.machine (z.state,z.tape)

end CA.Strong
