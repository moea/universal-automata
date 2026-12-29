import Init

/-! Elementary finite counting for the lower bounds. -/
namespace CA.MemoryLower

/-- The first n+1 entries cannot all be different. -/
theorem collision {n : Nat} (seq : Nat → Nat) (bound : ∀ k ≤ n, seq k < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ seq i = seq j := by
  induction n generalizing seq with
  | zero => exact (Nat.not_lt_zero _ (bound 0 (Nat.le_refl _))).elim
  | succ n ih =>
    by_cases hit : (List.range (n+1)).any (fun k => decide (seq 0 = seq (k+1))) = true
    · obtain ⟨k,h,eq⟩ := List.any_eq_true.mp hit
      have := List.mem_range.mp h
      exact ⟨0,k+1,by omega,by omega,of_decide_eq_true eq⟩
    have fresh (k : Nat) (le : k ≤ n) : seq (k+1) ≠ seq 0 := by
      intro eq
      exact hit (List.any_eq_true.mpr ⟨k,List.mem_range.mpr (by omega),decide_eq_true eq.symm⟩)
    -- Delete the first value from the alphabet and renumber the rest.
    let drop := fun k => if seq (k+1) < seq 0 then seq (k+1) else seq (k+1)-1
    have small (k : Nat) (le : k ≤ n) : drop k < n := by
      have := bound 0 (by omega)
      have := bound (k+1) (by omega)
      have := fresh k le
      unfold drop
      split <;> omega
    obtain ⟨i,j,lt,le,eq⟩ := ih drop small
    refine ⟨i+1,j+1,by omega,by omega,?_⟩
    have := fresh i (by omega)
    have := fresh j le
    unfold drop at eq
    split at eq <;> split at eq <;> omega

/-- Binary coordinates in a fixed list of possible sites. -/
def number : List Bool → Nat
  | [] => 0
  | b :: xs => 2 * number xs + (if b then 1 else 0)

theorem number_lt (x : List Bool) : number x < 2^x.length := by
  induction x with
  | nil => decide
  | cons b x ih =>
    rw [number,List.length_cons,Nat.pow_succ]
    split <;> omega

private theorem split_number (m n : Nat) (a b : Bool)
    (h : 2*m + (if a then 1 else 0) = 2*n + (if b then 1 else 0)) :
    a = b ∧ m = n := by
  cases a <;> cases b <;> simp at h ⊢ <;> omega

theorem number_inj {x y : List Bool} (hlen : x.length = y.length)
    (eq : number x = number y) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y => exact False.elim (Nat.succ_ne_zero y.length hlen.symm)
  | cons a x ih =>
    cases y with
    | nil => exact False.elim (Nat.succ_ne_zero x.length hlen)
    | cons b y =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      rw [number,number] at eq
      obtain ⟨same,rest⟩ := split_number _ _ _ _ eq
      rw [same,ih hlen rest]

end CA.MemoryLower
