import Code

/-! Closed formulas for the length, packed value and positions of ones in each family of repeated words. This avoids constructing long lists during kernel reduction. -/
namespace Replay
open Rule54 Rule54Lean Rule54Lean.Manifest
structure Short where
  len : Nat
  val : Nat
  ones : Nat

def mark (x : Nibble) := (x == 1).toNat
def short (w : Word) : Short := ⟨w.length, digits digit w, digits mark w⟩
def cat (a b : Short) : Short :=
  ⟨a.len+b.len,glue a.len a.val b.val,glue a.len a.ones b.ones⟩

theorem digit_append (f : Nibble → Nat) (a b : Word) :
    digits f (a++b) = glue a.length (digits f a) (digits f b) := by
  induction a with
  | nil => simp [digits,glue_eq]
  | cons x w ih =>
    simp only [List.cons_append,digits,ih,glue_eq,List.length_cons,
      Nat.pow_succ',Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem short_append (a b : Word) : short (a++b) = cat (short a) (short b) := by
  simp only [short,cat,List.length_append,digit_append]

def geom (b n : Nat) := (b^n-1)/(b-1)
theorem geom_mul (b n : Nat) (h : 1 < b) :
    b^n-1 = geom b n * (b-1) := by
  have ex : ∃ m, b^n-1 = m*(b-1) := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨m,e⟩ := ih
      refine ⟨1+b*m,?_⟩
      have hp : 0 < b^n := Nat.pow_pos (by omega)
      have z : b^n=m*(b-1)+1 := by omega
      rw [Nat.pow_succ',z,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
      omega
  obtain ⟨m,e⟩ := ex
  unfold geom
  rw [Nat.div_eq_of_eq_mul_left (by omega) e,e]

theorem geom_step (b n : Nat) (h : 1 < b) :
    geom b (n+1) = 1+b*geom b n := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < b-1 by omega)
  have hp : 0 < b^n := Nat.pow_pos (by omega)
  have h1 := geom_mul b n h
  have z : b^n=geom b n*(b-1)+1 := by omega
  rw [←geom_mul _ _ h,Nat.pow_succ',z,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

def rep (x : Nibble) (n : Nat) : Short :=
  ⟨n,geom 16 n * digit x,geom 16 n * mark x⟩

theorem short_run (x : Nibble) (n : Nat) : short (run x n) = rep x n := by
  have d (f : Nibble → Nat) : digits f (run x n) = geom 16 n * f x := by
    unfold run
    induction n with
    | zero => simp [digits,geom]
    | succ n ih =>
      rw [List.replicate_succ,digits,ih,geom_step _ _ (by decide),Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  exact congrArg (fun l => Short.mk l (digits digit (run x n)) (digits mark (run x n)))
    (List.length_replicate (a:=x) (n:=n)) |>.trans (by rw [d,d];rfl)

def train (n : Nat) : Short :=
  ⟨8*n-3,geom 4294967296 n * 0xcc0cc,geom 4294967296 n * 0x11011⟩

theorem short_B (n : Nat) : short (B n) = train n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have e : B (n+1+1) = hex "11d11ddd" ++ B (n+1) := by
        simp only [B,List.replicate_succ,List.intercalate]; rfl
      rw [e,short_append,ih]
      change cat ⟨8,0xcc0cc,0x11011⟩ _ = _
      simp only [cat,train,glue_eq]
      rw [geom_step 4294967296 (n+1) (by decide)]
      simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
      congr 1 <;> first | rfl | omega

def face (w : Short) : Short := ⟨w.len+1,w.ones*129,0⟩

theorem short_east (w : Word) : short (Manifest.east w) = face (short w) := by
  have e (p : Bool) :
      (eastWith p w).length = w.length+1 ∧
      digits digit (eastWith p w) = p.toNat*8 + digits mark w * 129 ∧
      digits mark (eastWith p w) = 0 := by
    induction w generalizing p with
    | nil => cases p <;> decide
    | cons a w ih =>
      obtain ⟨l,x,y⟩ := ih (a==1)
      have m : mark (Rule54.east p (a==1)) = 0 := by cases p <;> cases (a==1) <;> decide
      have d : digit (Rule54.east p (a==1)) = p.toNat*8 + (a==1).toNat := by
        cases p <;> cases (a==1) <;> decide
      simp only [eastWith,List.length_cons,l,digits,m,x,y,d]
      unfold mark at *
      simp only [true_and,and_true]; omega
  obtain ⟨l,x,y⟩ := e false
  simp only [Manifest.east,short,face,l,x,y,Bool.toNat_false,Nat.zero_mul,Nat.zero_add]
end Replay
