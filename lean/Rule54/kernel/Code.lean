import Jump

/-! A digit is the four-bit difference from the ether. Encode the first cell in the least significant four bits. The encoding is injective at fixed length. -/
namespace Replay
open Rule54 Rule54.HashLife
def digit (v : Nibble) := (v ^^^ 13).toNat
def glue (n a b : Nat) := Nat.add a (Nat.shiftLeft b (Nat.mul 4 n))
theorem glue_eq (n a b : Nat) : glue n a b = a + 16^n * b := by
  change a + (b <<< (4*n)) = _
  rw [Nat.shiftLeft_eq,Nat.pow_mul,Nat.mul_comm b]

def packed : (k : Nat) → Word Nibble k → Nat
 | 0, a => digit a
 | k+1, p => glue (HashLife.ticks k) (packed k p.1) (packed k p.2)

def value : Nat → Tree → Nat :=
  Nat.rec (motive:=fun _ => Tree → Nat)
    (fun t => match t with
      | .leaf a => Nat.xor (Nat.mod a 16) 13
      | .fork _ _ => digit (0 : Nibble))
    (fun k f t => match t with
      | .fork a b => glue (Nat.shiftLeft 1 k) (f a) (f b)
      | _ => glue (Nat.shiftLeft 1 k) (f t) (f t))

theorem value_eq (k : Nat) (t : Tree) : value k t = packed k (read k t) := by
  induction k generalizing t with
  | zero => cases t <;> rfl
  | succ k ih =>
    have h : Nat.shiftLeft 1 k = HashLife.ticks k := by
      change 1 <<< k = HashLife.ticks k
      rw [Nat.shiftLeft_eq,Nat.one_mul,ticks_pow]
    cases t <;> simp only [value,packed,read,h,← ih] <;> rfl

theorem packed_lt (k : Nat) (x : Word Nibble k) : packed k x < 16^HashLife.ticks k := by
  induction k with
  | zero => exact (show Nibble from (show Nibble from x) ^^^ 13).isLt
  | succ k ih =>
    rw [packed,glue_eq,HashLife.ticks,Nat.pow_add]
    have h := Nat.mul_le_mul_left (16^HashLife.ticks k) (ih x.2)
    rw [Nat.mul_succ] at h
    exact Nat.lt_of_lt_of_le (by rw [Nat.add_comm]; exact Nat.add_lt_add_left (ih x.1) _) h

theorem packed_inj (k : Nat) (x y : Word Nibble k) (h : packed k x = packed k y) : x = y := by
  induction k with
  | zero =>
    have inj : ∀ a b : Nibble, digit a = digit b → a = b := by decide +kernel
    exact inj x y h
  | succ k ih =>
    rw [packed,packed,glue_eq,glue_eq] at h
    have he := congrArg (· % 16^HashLife.ticks k) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (packed_lt k _)] at he
    rw [he] at h
    exact Prod.ext (ih _ _ he) (ih _ _ (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (Nat.add_left_cancel h)))

def total (f : Int → Nat) (lo : Int) : Nat → Nat
  | 0 => 0
  | n+1 => f lo + 16*total f (lo+1) n

theorem tadd (f : Int → Nat) (lo : Int) (m n : Nat) :
    total f lo (m+n) = total f lo m + 16^m * total f (lo+m) n := by
  induction m generalizing lo with
  | zero => simp [total]
  | succ m ih =>
    rw [Nat.succ_add,total,total,ih,Nat.mul_add,Nat.pow_succ',Nat.mul_assoc 16,
        show lo+1+(m:Int) = lo+↑(m+1) by omega,Nat.add_assoc]

theorem tzero (f : Int → Nat) (lo : Int) (n : Nat)
    (h : ∀ j, lo ≤ j → j < lo+n → f j = 0) : total f lo n = 0 := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    rw [total,h lo (by omega) (by omega),ih _ (by intros; apply h <;> omega)]

theorem tsum (f g : Int → Nat) (lo : Int) (n : Nat) :
    total (fun i => f i + g i) lo n = total f lo n + total g lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => rw [total,total,total,ih,Nat.mul_add]; omega

theorem pack_window (k : Nat) (x : BRow) (lo : Int) :
    packed k (window x lo k) = total (fun i => digit (x i)) lo (HashLife.ticks k) := by
  induction k generalizing lo with
  | zero => simp [window,packed,HashLife.ticks,total]
  | succ k ih =>
    rw [HashLife.ticks,tadd,window,packed,glue_eq]
    simp only [ih,span_ticks]

def digits (f : Nibble → Nat) : List Nibble → Nat
 | [] => 0
 | x :: w => f x + 16 * digits f w

def single (a : Int) (w : List Nibble) (j : Int) : Nat :=
  if a ≤ j then digit (w[(j-a).toNat]?.getD 13) else 0

theorem singleEnd (a j : Int) (w : List Nibble) (h : a + w.length ≤ j) :
    single a w j = 0 := by
  unfold single
  rw [if_pos (by omega),List.getElem?_eq_none (by omega : w.length ≤ (j-a).toNat)]
  rfl

theorem tword (a : Int) (w : List Nibble) :
    total (single a w) a w.length = digits digit w := by
  induction w generalizing a with
  | nil => rfl
  | cons x w ih =>
    have e : total (single a (x::w)) (a+1) w.length =
        total (single (a+1) w) (a+1) w.length := by
      suffices h : ∀ n j, a+1≤j → total (single a (x::w)) j n = total (single (a+1) w) j n from h _ _ (by omega)
      intro n
      induction n with
      | zero => intros; rfl
      | succ n h =>
        intro j hj
        rw [total,total,h _ (by omega)]
        simp only [single,if_pos hj,if_pos (show a≤j by omega),
          show (j-a).toNat=(j-(a+1)).toNat+1 by omega,List.getElem?_cons_succ]
    rw [List.length_cons,total,e,ih,digits]
    simp [single]

theorem single_total (a lo : Int) (w : List Nibble) (n : Nat)
    (ha : lo ≤ a) (hb : a+w.length ≤ lo+n) :
    total (single a w) lo n = 16^(a-lo).toNat * digits digit w := by
  let d := (a-lo).toNat
  have hd : lo+(d:Int) = a := by unfold d; omega
  rw [show n=d+(w.length+(n-d-w.length)) by omega,tadd,hd,tadd,tword]
  have h1 : total (single a w) lo d = 0 := tzero _ _ _ (by
    intro j _ hj; unfold single; rw [if_neg (by omega)])
  have h2 : total (single a w) (a+w.length) (n-d-w.length) = 0 :=
    tzero _ _ _ (fun j hj _ => singleEnd a j w hj)
  rw [h1,h2,Nat.mul_zero,Nat.add_zero,Nat.zero_add]

end Replay
