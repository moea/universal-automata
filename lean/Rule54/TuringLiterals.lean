import TuringSim
import TuringCmd

/-! Literal natural numbers and constant tables are part of finite
control. Only one scratch register is used, even if the literal or the
table is much larger than the space available on a short input. -/
namespace Detector.TM
open Tracks

variable {n K d x B s : Nat} {w : List Bool} {v : Regs}

/-- Append a constant binary digit to register 5 and saturate at B. -/
private def appendBit (n : Nat) (b : Bool) : Code n :=
  Prog.seq (assign n 5 (.add 5 5))
    (Prog.seq (if b then assign n 5 (.add 5 2) else Prog.skip)
      (less 4 5 (assign n 5 (.copy 4)) Prog.skip))

private def digits (n : Nat) (k : Nat) : Code n :=
  if k = 0 then Prog.skip else
    Prog.seq (digits n (k/2)) (appendBit n (decide (k%2 = 1)))
termination_by k
decreasing_by omega

def literal (n d k : Nat) : Code n :=
  Prog.seq (digits n k)
    (Prog.seq (assign n (d+6) (.copy 5)) (assign n 5 .zero))

private theorem temp {o : Op} {r : Nat} (hn : 5 < n) (ho : o.bound < n)
    (hv : o.valid (store v w.length B s)) (he : o.eval (store v w.length B s) = r)
    (cap : r < 2^K) :
    Sim w K (assign n 5 o) (store v w.length B s) 0 [] (store v w.length B r) 0 := by
  simpa only [put_tmp,he] using
    Sim.op (w:=w) (K:=K) (i:=0) hn ho hv (by rw [he]; exact cap)

private theorem writeReg {o : Op} {r : Nat} (hd : d+6 < n) (ho : o.bound < n)
    (hv : o.valid (store v w.length B s)) (he : o.eval (store v w.length B s) = r)
    (cap : r < 2^K) :
    Sim w K (assign n (d+6) o) (store v w.length B s) 0 []
      (store (put v d r) w.length B s) 0 := by
  simpa only [put_reg,he] using
    Sim.op (w:=w) (K:=K) (i:=0) hd ho hv (by rw [he]; exact cap)

private theorem clamp (hn : 5 < n) (cap : 2*B+1 < 2^K) :
    Sim w K (less 4 5 (assign n 5 (.copy 4)) Prog.skip)
      (store v w.length B s) 0 [] (store v w.length B (min B s)) 0 := by
  by_cases h : B < s
  · rw [Nat.min_eq_left (by omega)]
    apply Sim.yes (by omega) hn (by omega) rfl h
    exact temp hn (by simp [Op.bound]; omega) trivial rfl (by omega)
  · rw [Nat.min_eq_right (by omega)]
    exact Sim.no (by omega) hn rfl h Sim.skip

private theorem appendBit_sim (b : Bool) (hn : 5 < n) (hs : s ≤ B) (cap : 2*B+1 < 2^K) :
    Sim w K (appendBit n b) (store v w.length B s) 0 []
      (store v w.length B (min B (s+s+b.toNat))) 0 := by
  unfold appendBit
  apply Sim.thenDo (temp (o:=.add 5 5) (s:=s) (r:=s+s) hn (by simp [Op.bound,hn]) trivial rfl (by omega))
  cases b with
  | false => exact Sim.skip.thenDo (clamp hn cap)
  | true =>
    apply Sim.thenDo (temp (o:=.add 5 2) (s:=s+s) (r:=s+s+1) hn (by simp [Op.bound]; omega) trivial rfl (by omega))
    exact clamp hn cap

private theorem digits_sim (k : Nat) (hn : 5 < n) (cap : 2*B+1 < 2^K) :
    Sim w K (digits n k) (store v w.length B 0) 0 []
      (store v w.length B (min B k)) 0 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [digits]
    split
    · subst k
      rw [Nat.min_zero]
      exact Sim.skip
    · let s := min B (k/2)
      have eq : min B k = min B (s+s+(decide (k%2 = 1)).toNat) := by
        unfold s
        by_cases h : k%2 = 1 <;> simp [h] <;> omega
      rw [eq]
      exact (ih (k/2) (by omega)).thenDo (appendBit_sim _ hn (Nat.min_le_left _ _) cap)

theorem literal_sim (k : Nat) (hd : d+6 < n) (cap : 2*B+1 < 2^K) :
    Sim w K (literal n d k) (store v w.length B 0) 0 []
      (store (put v d (min B k)) w.length B 0) 0 := by
  unfold literal
  have hn : 5 < n := by omega
  apply Sim.thenDo (digits_sim k hn cap)
  apply Sim.thenDo (writeReg (o:=.copy 5) (s:=min B k) (r:=min B k) hd hn trivial rfl (by omega))
  exact temp hn (by simp [Op.bound]; omega) trivial rfl (by omega)

/-- Each table entry gives a branch in the control graph. Read the
entry at zero or move to the next entry with the index decremented. -/
private def tableBody (n d : Nat) : List Bool → Code n
  | [] => Prog.seq (assign n 5 .zero) (assign n (d+6) .zero)
  | b::t => less 1 5
      (Prog.seq (assign n 5 (.sub 5 2)) (tableBody n d t))
      (assign n (d+6) (if b then .one else .zero))

def lookupTable (n d x : Nat) (t : List Bool) : Code n :=
  Prog.seq (assign n 5 (.copy (x+6))) (tableBody n d t)

private theorem tableBody_sim (t : List Bool) (hd : d+6 < n) (hs : s ≤ B)
    (cap : 2*B+1 < 2^K) :
    Sim w K (tableBody n d t) (store v w.length B s) 0 []
      (store (put v d (Loader.digit t s).toNat) w.length B 0) 0 := by
  have hn : 5 < n := by omega
  have hz : 0 < n := by omega
  induction t generalizing s with
  | nil =>
    rw [tableBody]
    apply Sim.thenDo (temp (o:=.zero) (r:=0) hn hz trivial rfl (by omega))
    simp only [Loader.digit,List.getElem?_nil,Option.getD_none,Bool.toNat_false]
    exact writeReg hd hz trivial rfl (by omega)
  | cons b t ih =>
    rw [tableBody]
    cases s with
    | zero =>
      apply Sim.no (by omega) hn rfl (show ¬0 < 0 by omega)
      cases b with
      | false => exact writeReg (r:=0) hd hz trivial rfl (by omega)
      | true => exact writeReg (r:=1) hd hz trivial rfl (by omega)
    | succ s =>
      apply Sim.yes (by omega) hn (by omega) rfl (show 0 < s+1 by omega)
      apply Sim.thenDo (temp (o:=.sub 5 2) (s:=s+1) (r:=s) hn
        (by simp [Op.bound]; omega) (show 1 ≤ s+1 by omega) rfl (by omega))
      exact ih (by omega)

theorem lookupTable_sim (t : List Bool) (hd : d+6 < n) (hx : x+6 < n)
    (hb : ∀ i, v i ≤ B) (cap : 2*B+1 < 2^K) :
    Sim w K (lookupTable n d x t) (store v w.length B 0) 0 []
      (store (put v d (Loader.digit t (v x)).toNat) w.length B 0) 0 := by
  have hs := hb x
  unfold lookupTable
  apply Sim.thenDo (temp (o:=.copy (x+6)) (v:=v) (r:=v x)
    (by omega : 5 < n) hx trivial rfl (by omega))
  exact tableBody_sim t hd hs cap

end Detector.TM
