import RadiusModel

/-! Token counts and a lower bound for every source tape. Every token
    ends in a set bit in low-first order, so the compiled right
    stack retains the full length of its tokenized queue. -/
namespace CA.RadiusLower
open Rule54Lean Tag SourceMachine U15BiTag U15Layout U15Index U15Print Clockwise U15Universal
set_option maxHeartbeats 1800000

variable {N : Nat}

theorem frame_size (N : Nat) (b : Bool) :
    (tokens (frame alphabet (controls N) (.inl (.data (.bit b))))).length =
      (if b then 48 else 28) := by
  cases b <;> rw [frame] <;> decide

private theorem data_size (N : Nat) (w : List Bool) :
    (tokens (frames alphabet (controls N)
      (w.map fun b => .inl (.data (.bit b))))).length = 28*w.length + 20*w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h := frame_size N b
    unfold frames tokens at *
    rw [List.map_cons,List.flatMap_cons,List.flatMap_append,List.length_append,List.length_cons,
      List.count_cons]
    rw [h,ih]
    cases b <;> simp <;> omega

private theorem zeros_size (k : Nat) : (tokens (List.replicate k false)).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold tokens at *
    rw [List.replicate_succ,List.flatMap_cons,List.length_append,ih]
    simp [token]
    omega

def queueBits (i : Fin N) (t : Tape) : Nat :=
  80*((controls N).idxOf (.seek i t.head)+1)+76+28*size t+20*(t.left.count true+t.right.count true)

theorem queue_size (i : Fin N) (t : Tape) :
    (tokens (frames alphabet (controls N) (nwEncoding i t))).length = queueBits i t := by
  have control :
      (tokens (frame alphabet (controls N) (.inr (some (.seek i t.head))))).length =
      80*((controls N).idxOf (.seek i t.head)+1) := by
    rw [frame,zeros_size,nE,show alphabet.length=4 by rfl]
    omega
  have mark : (tokens (frame alphabet (controls N) (.inl .mark))).length = 8 := by rfl
  have sep : (tokens (frame alphabet (controls N) (.inl (.data .boundary)))).length = 68 := by rfl
  have h := data_size N t.right
  have k := data_size N t.left.reverse
  rw [List.length_reverse,List.count_reverse] at k
  rw [nwEncoding_form,around,queueBits,size]
  unfold frames at *
  unfold tokens at *
  simp only [List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
  omega

theorem token_high (xs : List Bool) :
    2^(tokens xs).length ≤ 2*bits (tokens xs)+1 := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    cases b
    · change 2^((tokens xs).length+1+1) ≤ 2*(2*(2*bits (tokens xs)+1))+1
      rw [Nat.pow_succ,Nat.pow_succ]
      omega
    · change 2^((tokens xs).length+1) ≤ 2*(2*bits (tokens xs)+1)+1
      rw [Nat.pow_succ]
      omega

theorem full_width {k a w : Nat} (hi : 2^k ≤ 2*a+1) (wider : a < 2^w) : k ≤ w := by
  by_cases lt : w < k
  · have t := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt lt)
    rw [Nat.pow_succ] at t
    omega
  omega

theorem queue_lower (M : Machine (Fin N)) (q : Fin N) (t : Tape) :
    queueBits q t ≤ (Stream15.input M (q,t)).row.length := by
  rw [←queue_size,Stream15.input,Stream15.encode,Stream15.length]
  have h := Nat.lt_log2_self (n:=max (compile M 0 (q,t)).left (compile M 0 (q,t)).right)
  exact full_width (token_high _) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)

theorem width_lower (M : Machine (Fin N)) (q : Fin N) (t : Tape) :
    28*size t ≤ (Stream15.input M (q,t)).row.length := by
  have h := queue_lower M q t
  unfold queueBits at h
  omega

#print axioms frame_size
#print axioms queue_size
#print axioms width_lower
end CA.RadiusLower
