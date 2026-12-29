import LogspaceRegisters

/-!
Implement the transducer primitives using bounded counters and a read-only
head. A suffix of the input denotes the current head position. The recursive
calls pass that suffix directly. Arithmetic in loop invariants, including
powers and products, is only used in proofs.
-/
namespace Detector.Loader

/-- Seek from the left end, stopping at the end marker if necessary. -/
def readReg : List Bool → Nat → Bool
  | [], _ => false
  | b::_, 0 => b
  | _::w, i+1 => readReg w i

theorem readReg_eq (w : List Bool) (i : Nat) : readReg w i = digit w i := by
  induction w generalizing i with
  | nil => simp [readReg,digit]
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- Test remaining capacity before adding to avoid an overflowing sum. -/
def addReg (B x y : Nat) := if B-y ≤ x then B else x+y

theorem addReg_eq (B x y : Nat) : addReg B x y = min B (x+y) := by
  unfold addReg
  split <;> omega

private abbrev Cell (B : Nat) := Fin (B+1)

private def load (B x : Nat) : Cell B := ⟨min B x,by omega⟩

private theorem load_val (B x : Nat) : (load B x).val = min B x := rfl

private def plus {B : Nat} (x y : Cell B) : Cell B :=
  ⟨addReg B x.val y.val,by rw [addReg_eq]; omega⟩

private theorem plus_val {B : Nat} (x y : Cell B) :
    (plus x y).val = min B (x.val+y.val) := addReg_eq _ _ _

private def sizeLoop {B : Nat} : List Bool → Cell B → Cell B
  | [], a => a
  | _::w, a => if a.val < B then sizeLoop w (plus a (load B 1)) else a

private theorem size_inv {B : Nat} (w : List Bool) (a : Cell B) :
    (sizeLoop w a).val = min B (a.val+w.length) := by
  induction w generalizing a with
  | nil => rw [sizeLoop,List.length_nil]; omega
  | cons _ w ih =>
    rw [sizeLoop,List.length_cons]
    split
    · rw [ih,plus_val,load_val]; omega
    · omega

def sizeReg (B : Nat) (w : List Bool) := (sizeLoop w (load B 0)).val

theorem sizeReg_eq (B : Nat) (w : List Bool) : sizeReg B w = min B w.length := by
  rw [sizeReg,size_inv,load_val]; omega

private def roundLoop {B : Nat} (n : Cell B) : Nat → Cell B → Cell B
  | 0, a => a
  | j+1, a => if a.val < n.val then roundLoop n j (plus a a) else a

private def exponent (n : Nat) := if n ≤ 1 then 0 else (n-1).log2+1

private theorem ceiling (n k : Nat) : n ≤ 2^k ↔ exponent n ≤ k := by
  unfold exponent
  split
  · have := Nat.two_pow_pos k
    omega
  · have := Nat.log2_lt (n:=n-1) (k:=k) (by omega)
    omega

/-- The stored power is saturated. The exponent is a proof index.
Until the threshold is reached, doubling advances by at least one. -/
private theorem round_inv {B : Nat} (n : Cell B) (fuel k : Nat)
    (hf : n.val ≤ 2^k + fuel) (hk : k ≤ exponent n.val) :
    (roundLoop n fuel (load B (2^k))).val = min B (roundUp n.val) := by
  induction fuel generalizing k with
  | zero =>
    rw [roundLoop,load_val,Nat.le_antisymm hk ((ceiling _ _).mp (by omega))]
    rfl
  | succ fuel ih =>
    rw [roundLoop]
    split
    · rename_i h
      rw [load_val] at h
      have lt : 2^k < n.val := by omega
      have next : k+1 ≤ exponent n.val := Nat.lt_of_not_ge
        (fun e => Nat.not_le.mpr lt ((ceiling _ _).mpr e))
      have dbl : plus (load B (2^k)) (load B (2^k)) = load B (2^(k+1)) := by
        apply Fin.ext
        rw [plus_val,load_val,load_val,Nat.pow_succ]
        omega
      rw [dbl]
      exact ih (k+1) (by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega) next
    · rename_i h
      rw [load_val] at h
      rw [load_val,Nat.le_antisymm hk ((ceiling _ _).mp (by omega))]
      rfl

def roundReg (B n : Nat) := (roundLoop (load B n) B (load B 1)).val

theorem roundReg_eq {B n : Nat} (hn : n ≤ B) : roundReg B n = min B (roundUp n) := by
  have h := round_inv (load B n) B 0 (by omega) (Nat.zero_le _)
  rw [load_val B n,Nat.min_eq_right hn] at h
  exact h

private def halve {B : Nat} (x : Cell B) : Cell B := ⟨x.val/2,by omega⟩

/-- Add the current place value exactly when both remainders are one. -/
private def collect {B : Nat} (x y p a : Cell B) : Cell B :=
  if x.val%2 = 1 ∧ y.val%2 = 1 then plus a p else a

private def andLoop {B : Nat} : Nat → Cell B → Cell B → Cell B → Cell B → Cell B
  | 0, _, _, _, a => a
  | j+1, x, y, p, a =>
    if x.val = 0 then a else
      andLoop j (halve x) (halve y) (plus p p) (collect x y p a)

private theorem low_digit (x y : Nat) :
    (x &&& y)%2 = if x%2 = 1 ∧ y%2 = 1 then 1 else 0 := by
  have h : (x &&& y)%2 = x%2 &&& y%2 := Nat.and_mod_two_pow (n:=1)
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one y with g|g <;> rw [h,g] <;> decide

/-- The accumulator plus the remaining contribution is unchanged.
If doubling the place value saturates, no higher digit can contribute. -/
private theorem and_step {B : Nat} (x y p a : Cell B)
    (hb : a.val + p.val*(x.val &&& y.val) ≤ B) :
    (collect x y p a).val + (plus p p).val * ((halve x).val &&& (halve y).val) =
      a.val + p.val*(x.val &&& y.val) := by
  let h := x.val/2 &&& y.val/2
  have div : (x.val &&& y.val)/2 = h := Nat.and_div_two_pow (n:=1)
  have e : a.val + p.val*(x.val &&& y.val) =
      (a.val + p.val*((x.val &&& y.val)%2)) + (p.val+p.val)*h := by
    have split := Nat.mod_add_div (x.val &&& y.val) 2
    rw [div] at split
    conv => lhs; rw [←split]
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_two,Nat.add_assoc]
  rw [e] at hb ⊢
  have small : (collect x y p a).val = a.val + p.val*((x.val &&& y.val)%2) := by
    rw [collect,low_digit]
    split
    · rename_i b
      rw [low_digit,if_pos b,Nat.mul_one] at hb
      rw [plus_val,Nat.mul_one]
      omega
    · rw [Nat.mul_zero]; rfl
  rw [small,plus_val]
  change _ + min B (p.val+p.val) * h = _
  by_cases z : h = 0
  · rw [z,Nat.mul_zero,Nat.mul_zero]
  · have hle := Nat.mul_le_mul_left (p.val+p.val) (show 1 ≤ h by omega)
    rw [Nat.mul_one] at hle
    rw [Nat.min_eq_right (by omega)]

private theorem and_inv {B : Nat} (fuel : Nat) (x y p a : Cell B)
    (hf : x.val ≤ fuel) (hb : a.val + p.val*(x.val &&& y.val) ≤ B) :
    (andLoop fuel x y p a).val = a.val + p.val*(x.val &&& y.val) := by
  induction fuel generalizing x y p a with
  | zero => rw [andLoop,show x.val = 0 by omega,Nat.zero_and,Nat.mul_zero]; rfl
  | succ fuel ih =>
    rw [andLoop]
    split
    · rename_i h
      rw [h,Nat.zero_and,Nat.mul_zero]; rfl
    · have e := and_step x y p a hb
      rw [ih _ _ _ _ (by unfold halve; dsimp; omega) (by rw [e]; exact hb),e]

def bandReg (B x y : Nat) :=
  (andLoop B (load B x) (load B y) (load B 1) (load B 0)).val

theorem bandReg_eq {B x y : Nat} (hx : x ≤ B) (hy : y ≤ B) : bandReg B x y = x &&& y := by
  have le : x &&& y ≤ B := Nat.le_trans Nat.and_le_left hx
  have init : (load B 0).val + (load B 1).val * ((load B x).val &&& (load B y).val) = x &&& y := by
    simp only [load_val,Nat.min_eq_right hx,Nat.min_eq_right hy]
    by_cases h : B = 0
    · rw [show x=0 by omega,Nat.zero_and,Nat.mul_zero]; omega
    · rw [Nat.min_eq_right (show 1 ≤ B by omega),Nat.one_mul]; omega
  exact (and_inv B (load B x) (load B y) (load B 1) (load B 0)
    (by rw [load_val]; omega) (by rw [init]; exact le)).trans init

end Detector.Loader
