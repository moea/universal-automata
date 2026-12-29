import LogicRaw
import GateRow

/-! Every physical station has the required inputs and outputs, for
    every clock slot. This proof uses only the equations of the circuit. -/
namespace CA.SerialLine.Logic
open Gate.Node
set_option maxHeartbeats 2000000

variable (r m : Nat) (x : Stream15.Frame)

theorem register_at (i : Nat) (lo : 2 ≤ i) (hi : i < 29) :
    wires r m x i 0 = false ∧
    ∀ q, wires r m x i (q+1) = wires r m x (Row.driver i) q := by
  have h := registers r m x ⟨(i-2)%27, Nat.mod_lt _ (by decide)⟩
  have e : (⟨(i-2)%27,Nat.mod_lt _ (by decide)⟩ : Fin 27).val+2=i := by
    change (i-2)%27+2=i
    omega
  rw [e] at h
  exact h

def board : Row.Run where
  s := wires r m x
  zero q := (constants r m x q).1
  one q := (constants r m x q).2
  start i lo hi := (register_at r m x i lo hi).1
  tick q i lo hi := (register_at r m x i lo hi).2 q
  gates q i lo hi := by
    have h := gates r m x ⟨(i-32)%314,Nat.mod_lt _ (by decide)⟩ q
    have e : (⟨(i-32)%314,Nat.mod_lt _ (by decide)⟩ : Fin 314).val+32=i := by
      change (i-32)%314+32=i
      omega
    rw [e] at h
    exact h

#print axioms board
end CA.SerialLine.Logic
