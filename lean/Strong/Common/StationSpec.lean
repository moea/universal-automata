import GateCell

/-! A station number is a physical position. Signal numbers additionally
reserve a block of external inputs between registers and veto gates.
The layout supplies the wiring functions. The proofs below use only the
local signal equations, for every slot of an unbounded run. -/
namespace CA.Gate.Node.Row
open Assembly Fabric

structure StationSpec where
  regEnd : Nat
  gateEnd : Nat
  inputs : Nat
  alarm : Nat
  driver : Nat → Nat
  legs : Nat → Nat × Nat

namespace StationSpec
variable (p : StationSpec)

/-- Stations 0 and 1 generate the clock and receive the alarm.
Registers occupy [2, regEnd), combinational gates [regEnd, gateEnd).
All remaining stations duplicate one signal. -/
structure Laws (s : Streams) : Prop where
  zero : ∀ q, s 0 q = false
  one : ∀ q, s 1 q = true
  start : ∀ i, 2 ≤ i → i < p.regEnd → s i 0 = false
  tick : ∀ q i, 2 ≤ i → i < p.regEnd → s i (q+1) = s (p.driver i) q
  gates : ∀ q i, p.regEnd ≤ i → i < p.gateEnd →
    let j := i + p.inputs
    s j q = (s (p.legs j).2 q && !s (p.legs j).1 q)

def model (i d f : Nat) : Cell :=
  if i=0 then ⟨i,d,.fork,.clock,.clock,1⟩
  else if i=1 then ⟨i,d,.veto,.line p.alarm,.line 0,0⟩
  else if i < p.regEnd then ⟨i,d,.veto,.line 0,.hold (p.driver i),i⟩
  else if i < p.gateEnd then
    ⟨i,d,.veto,.line (p.legs (i+p.inputs)).1,.line (p.legs (i+p.inputs)).2,i+p.inputs⟩
  else ⟨i,d,.fork,.line f,.line 0,f⟩

theorem location (i d f : Nat) :
    (p.model i d f).i = i ∧ (p.model i d f).slot = d := by
  unfold model
  repeat' first | exact ⟨rfl, rfl⟩ | split

theorem model_valid (i d f : Nat) (h : if i=0 then d=0 else 30720<d ∧ d<38912) :
    (p.model i d f).valid := by
  unfold model
  split
  · rename_i hi
    simp [hi] at h
    simp [Cell.valid,Cell.d,h,Tap.ok,Tap.clock,Node.Q]
  · rename_i hi
    simp [hi] at h
    have low : 112 ≤ d*Trunk.pitch := by unfold Trunk.pitch; omega
    have high : d*Trunk.pitch + 256 < Node.Q := by unfold Trunk.pitch Node.Q; omega
    split
    · simp [Cell.valid,Cell.d,Tap.ok,Tap.line,low,high]
    split
    · simp [Cell.valid,Cell.d,Tap.ok,Tap.line,Tap.hold,low,high]
    split <;> simp [Cell.valid,Cell.d,Tap.ok,Tap.line,low,high]

theorem model_law {s : Streams} (a : p.Laws s) (i d f : Nat) : (p.model i d f).equation s := by
  intro q
  unfold model
  split
  · change s 1 q = Tap.clock.value s q
    simp [Tap.clock,Tap.value,a.one]
  split
  · change s 0 q = (s 0 q && !s p.alarm q)
    simp [a.zero]
  split
  · rename_i hi
    change s i q = ((Tap.hold (p.driver i)).value s q && !s 0 q)
    have lo : 2 ≤ i := by omega
    rw [a.zero]
    cases q with
    | zero => simp [Tap.value,Tap.hold,a.start i lo hi]
    | succ q => simp [Tap.value,Tap.hold,a.tick q i lo hi]
  split
  · exact a.gates q i (by omega) (by assumption)
  · rfl

end StationSpec
end CA.Gate.Node.Row
