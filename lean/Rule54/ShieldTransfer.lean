import Shield
import CookTransfer

/-! The fixed Cook detector using only a horizontal 21-row strip of
nonuniform cells. The source still supplies the two periodic tails. -/
namespace CA.Weak
open Direct110 Direct110.Shield

def strip110 : Stamp :=
  ⟨2,21,by decide,by decide,false,.strip,1,by decide,fun _ b _ _ x y =>
    if y.val < 21 then pix panel b (decide (x.val = 1)) (y.val-6) else false⟩

theorem strip110_outside (row : Int → Bool) (x y : Int)
    (hy : y < 0 ∨ 21 ≤ y) : strip110.paint row x y = false := by
  simp only [Stamp.paint,strip110,level]
  split
  · omega
  · rfl

private def raise (c : Config Bool) : Config Bool := fun x y => c x (y+6)

private theorem translate (r : Rule) (n : Nat) (c : Config Bool) :
    iter r.ca.step n (raise c) = raise (iter r.ca.step n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have step : r.ca.step (raise c) = raise (r.ca.step c) := by
      funext x y
      unfold raise
      rw [Rule.step_eq,Rule.step_eq]
      simp only [show y - 1 + 6 = y + 6 - 1 by omega,show y + 1 + 6 = y + 6 + 1 by omega]
    rw [iter,step,ih]
    rfl

theorem strip110_read (row : Int → Bool) (t : Nat) (i : Int) :
    iter (Rule.ofNat 1121).ca.step (2*t) (strip110.paint row) (2*i) 10 =
      !(iter rule110 t row i) := by
  have base : Agree (raise (strip110.paint row)) (layout panel row) := by
    intro x y lo hi
    simp only [raise,Stamp.paint,strip110,level,residue,Bool.false_eq_true,ite_false,layout]
    split
    · rw [if_pos (show y+6 < (21:Int) by omega),Int.add_sub_cancel]
    · omega
  have h := Shield.sample base t i
  rw [translate] at h
  exact h

def stripTest110 : Test :=
  ⟨0,10,2,0,0,2,0,by decide,14,fun j => 2*(j.val : Int),fun j => !word j⟩

theorem strip110_universal (cook : Cook) : Universal (Rule.ofNat 1121) := by
  apply of_cook cook strip110 stripTest110
  intro row
  unfold Test.hit occurs
  have pos (i : Int) (j : Fin 14) : 2*i+2*(j.val : Int) = 2*(i+j.val) := by omega
  simp [stripTest110,Nat.add_zero,Int.zero_mul,Int.zero_add,Int.add_zero,pos,strip110_read]

end CA.Weak
