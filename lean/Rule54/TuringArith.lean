import TuringSim
import TuringCmd

/-! A result may temporarily be as large as twice the register limit.
Saturation uses a comparison and a copy. Subtraction first rules out
underflow. Both routines allow the result to alias either operand. -/
namespace Detector.TM
open Tracks

variable {w : List Bool} {n K d x y m B : Nat} {v : Regs}

/-- Write an ordinary register, retaining the six reserved tracks. -/
theorem writeReg {o : Op} {r : Nat}
    (hd : d+6 < n) (ho : o.bound < n) (hv : o.valid (store v m B 0))
    (eq : o.eval (store v m B 0) = r) (cap : r < 2^K) :
    Sim w K (assign n (d+6) o) (store v m B 0) 0 [] (store (put v d r) m B 0) 0 := by
  have h := Sim.op (w:=w) (i:=0) (v:=store v m B 0) hd ho hv (eq.symm ▸ cap)
  rw [eq,put_reg] at h
  exact h

def add (n d x y : Nat) : Code n :=
  Prog.seq (assign n (d+6) (.add (x+6) (y+6)))
    (less 4 (d+6) (assign n (d+6) (.copy 4)) Prog.skip)

theorem add_sim (hd : d+6 < n) (hx : x+6 < n) (hy : y+6 < n)
    (hb : ∀ i, v i ≤ B) (cap : 2*B+1 < 2^K) :
    Sim w K (add n d x y) (store v m B 0) 0 []
      (store (put v d (min B (v x+v y))) m B 0) 0 := by
  let t := v x + v y
  have a : t < 2^K := by unfold t; have := hb x; have := hb y; omega
  apply (writeReg (r:=t) (o:=.add (x+6) (y+6)) hd (by simp [Op.bound]; omega)
    trivial rfl a).thenDo
  have val : store (put v d t) m B 0 (d+6) = t := by simp [put,store]
  by_cases large : B < t
  · rw [Nat.min_eq_left (Nat.le_of_lt large)]
    apply Sim.yes (by omega) hd (by omega) rfl (by rw [val]; exact large)
    have e : put (put v d t) d B = put v d B := by
      funext j
      by_cases h : j = d <;> simp [put,h]
    rw [← e]
    exact writeReg hd (show Op.bound (.copy 4) < n from (by simp [Op.bound]; omega))
      trivial rfl (by omega)
  · rw [Nat.min_eq_right (Nat.le_of_not_gt large)]
    exact Sim.no (by omega) hd rfl (by rw [val]; exact large) Sim.skip

def sub (n d x y : Nat) : Code n :=
  less (x+6) (y+6) (assign n (d+6) .zero) (assign n (d+6) (.sub (x+6) (y+6)))

theorem sub_sim (hd : d+6 < n) (hx : x+6 < n) (hy : y+6 < n)
    (hb : ∀ i, v i ≤ B) (cap : 2*B+1 < 2^K) :
    Sim w K (sub n d x y) (store v m B 0) 0 []
      (store (put v d (v x-v y)) m B 0) 0 := by
  by_cases lt : v x < v y
  · apply Sim.yes hx hy (by omega) rfl lt
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)]
    exact writeReg hd (by simp [Op.bound]; omega) trivial rfl (Nat.two_pow_pos _)
  · apply Sim.no hx hy rfl lt
    exact writeReg hd (by simp [Op.bound]; omega) (Nat.le_of_not_gt lt) rfl
      (by have := hb x; omega)

/-- Only the numeral one emits a true bit. -/
def emit (n x : Nat) : Code n :=
  less (x+6) 2 (Prog.io .stay (some false))
    (less 2 (x+6) (Prog.io .stay (some false)) (Prog.io .stay (some true)))

theorem emit_sim (hx : x+6 < n) (cap : 1 < 2^K) :
    Sim w K (emit n x) (store v m B 0) 0 [v x == 1] (store v m B 0) 0 := by
  by_cases lt : v x < 1
  · rw [show (v x == 1) = false by simp; omega]
    exact Sim.yes hx (by omega) cap rfl lt (Sim.write _)
  apply Sim.no hx (by omega) rfl lt
  by_cases gt : 1 < v x
  · rw [show (v x == 1) = false by simp; omega]
    exact Sim.yes (by omega) hx cap rfl gt (Sim.write _)
  · rw [show (v x == 1) = true by simp; omega]
    exact Sim.no (by omega) hx rfl gt (Sim.write _)

end Detector.TM
