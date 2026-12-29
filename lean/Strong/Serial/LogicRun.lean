import LogicLatch
import LogicRaw

namespace CA.SerialLine.Logic
open Rule54Lean Tag SourceMachine
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

variable (r m : Nat) (x : Stream15.Frame)

def chip : Nat → Chip
  | 0 => {}
  | q+1 => (chip q).next (decide (q=enable m)) (reads r m x q)

theorem timer (q : Nat) :
    (chip r m x q).timer = Stream15.Serial.driver (fun k => decide (k=enable m)) q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [chip, Stream15.Serial.driver]
    exact congrArg (fun t : Stream15.Serial.Timer => t.next (decide (q=enable m))) ih

theorem packed_state (q : Nat) : state r m x q = packed (chip r m x q) := by
  induction q with
  | zero => rw [state, chip]; apply Bits.ext <;> decide +kernel
  | succ q ih =>
    rw [state, ih, chip]
    have next := latched (chip r m x q) (decide (q=enable m)) (inputWrites m x (q+1))
      (if q = 0 then false else reads r m x q)
    -- At reset the timer is disarmed and the sample gate is closed.
    cases q with
    | zero =>
      have unused (e u v : Bool) : ({} : Chip).next e u = ({} : Chip).next e v := by
        cases u <;> cases v <;> rfl
      exact next.trans (congrArg packed (unused (decide (0=enable m)) false (reads r m x 0)))
    | succ q => exact next

theorem pins (q : Nat) :
    wires r m x 36 q = decide (q=enable m) ∧
    wires r m x 37 q = inputWrites m x (q+1) ∧
    wires r m x 38 q = (if q = 0 then false else reads r m x q) ∧
    wires r m x 49 q = Together.query (q+1) ∧
    wires r m x 92 q = (chip r m x q).halt (reads r m x q) ∧
    wires r m x 390 q = (inputWrites m x (q+1) || (chip r m x q).ahead) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  unfold wires trace ports
  rw [packed_state]
  let a := chip r m x q
  let e := decide (q=enable m)
  let l := inputWrites m x (q+1)
  let v := if q = 0 then false else reads r m x q
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩ := ring_ok a e l v
  obtain ⟨g,_,_,w⟩ := edges a e l v
  have t := (Stream15.Serial.timer (enable m) (reads r m x) (q+1)).1
  rw [Stream15.Serial.driver, ←timer r m x] at t
  refine ⟨h.trans t,?_,w⟩
  refine g.trans ?_
  cases q with
  | zero =>
    have unused (u v : Bool) : ({} : Chip).halt u = ({} : Chip).halt v := by
      cases u <;> cases v <;> rfl
    exact unused false (reads r m x 0)
  | succ q => rfl

#print axioms pins
end CA.SerialLine.Logic
