import LogicRaw
import GateRow

/-! Every physical station has the required inputs and outputs, for
    every clock slot. This proof uses only the equations of the circuit. -/
namespace CA.SerialLine.Logic
open Gate.Node
set_option maxHeartbeats 2000000

variable (r m : Nat) (x : Stream15.Frame)

theorem register_at (i : Nat) (lo : 2 ≤ i) (hi : i < 36) :
    wires r m x i 0 = false ∧
    ∀ q, wires r m x i (q+1) = wires r m x (Row.driver i) q := by
  have h := registers r m x ⟨(i-2)%34, Nat.mod_lt _ (by decide)⟩
  have e : (⟨(i-2)%34,Nat.mod_lt _ (by decide)⟩ : Fin 34).val+2=i := by
    change (i-2)%34+2=i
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
    have h := gates r m x ⟨(i-39)%352,Nat.mod_lt _ (by decide)⟩ q
    have e : (⟨(i-39)%352,Nat.mod_lt _ (by decide)⟩ : Fin 352).val+39=i := by
      change (i-39)%352+39=i
      omega
    rw [e] at h
    exact h

#print axioms board
end CA.SerialLine.Logic
