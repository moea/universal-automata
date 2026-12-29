import WidthLower

/-! Exact initial width of a compiled tape. The longer of the program
    and queue determines the width. The size of the control alphabet
    and program stays fixed when the source machine stays fixed. -/
namespace CA.RadiusLower
open Rule54Lean Tag SourceMachine U15BiTag U15Layout U15Index U15Print Clockwise U15Universal
set_option maxHeartbeats 1800000

private theorem bits_lt (xs : List Bool) : bits xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [bits,List.length_cons,Nat.pow_succ]
    cases b <;> simp <;> omega

private theorem set_high (xs : List Bool) :
    2^(xs ++ [true]).length ≤ 2*bits (xs ++ [true]) := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [List.cons_append,List.length_cons,Nat.pow_succ,bits]
    omega

private theorem virgin_length (xs : List Bool) : (virgin xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    unfold virgin at *
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp
    omega

private theorem exact_length (l r : List Bool) (pos : 0 < l.length)
    (left : 2^l.length ≤ 2*bits l+1) (right : 2^r.length ≤ 2*bits r+1) :
    (max (bits l) (bits r)).log2+1 = max l.length r.length := by
  apply Nat.le_antisymm
  · have h : max (bits l) (bits r) < 2^max l.length r.length :=
      Nat.max_lt.mpr ⟨Nat.lt_of_lt_of_le (bits_lt l)
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)),
        Nat.lt_of_lt_of_le (bits_lt r) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))⟩
    by_cases z : max (bits l) (bits r)=0
    · rw [z,Nat.log2_zero]
      omega
    exact (Nat.log2_lt z).mpr h
  · have h := Nat.lt_log2_self (n:=max (bits l) (bits r))
    exact Nat.max_le.mpr ⟨full_width left (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
      full_width right (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)⟩

private theorem program_high (xs : List Bool) :
    let l := (haltCode ++ virgin xs ++ [true]).reverse
    2^l.length ≤ 2*bits l+1 := by
  simp only [haltCode,List.cons_append,List.nil_append,List.reverse_cons]
  exact Nat.le.step (set_high _)

variable {N : Nat} (M : Machine (Fin N))

def programLength := (U15Layout.code (entries alphabet (controls N) (program M))).length

def bound (L : Nat) :=
  max (2*programLength M+5) (80*(controls N).length+76+48*L)

theorem width_exact (q : Fin N) (t : Tape) :
    (Stream15.input M (q,t)).row.length = max (2*programLength M+5) (queueBits q t) := by
  let p := U15Layout.code (entries alphabet (controls N) (program M))
  let l := (haltCode ++ virgin p ++ [true]).reverse
  let r := tokens (frames alphabet (controls N) (nwEncoding q t))
  have hl : l.length = 2*programLength M+5 := by
    simp only [l,List.length_reverse,List.length_append,virgin_length]
    change 4+2*programLength M+1 = _
    omega
  have hr : r.length = queueBits q t := queue_size q t
  have h := exact_length l r (by omega) (program_high p) (token_high _)
  rw [hl,hr] at h
  simp only [Stream15.input,Stream15.encode,Stream15.length,Stream15.width,
    compile,state,canonical,U15Interpreter.projectU,F,List.replicate_zero,List.append_nil]
  exact h

theorem input_width (i : Fin N) (t : Tape) :
    (Stream15.input M (i,t)).row.length ≤ bound M (size t) := by
  have hc := List.idxOf_lt_length_of_mem (controls_mem (.seek i t.head))
  have left := List.count_le_length (a:=true) (l:=t.left)
  have right := List.count_le_length (a:=true) (l:=t.right)
  rw [width_exact,queueBits,bound,size]
  omega

#print axioms width_exact
#print axioms input_width
end CA.RadiusLower
