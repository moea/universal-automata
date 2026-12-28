import Bank

/-! A canonical finite write history. Each actual write is prepended,
so the newest slot is first. The order is strict and the same history
works for every read of the completed row. -/
namespace CA.Echo.Bank
open Diagonal.Pair.Echo

abbrev Data := Nat → Nat → Bool

def prefixRow (m L n : Nat) (bits : Data) (old : List Nat) : Nat → List Nat
  | 0 => old
  | i+1 =>
    let prev := prefixRow m L n bits old i
    if bits n i then slot m L n i :: prev else prev

def gather (m L s c : Nat) (bits : Data) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let old := gather m L s c bits n
    if start m n % 3 = c then prefixRow m L n bits old (s+2*n) else old

def archive (m L s n : Nat) (bits : Data) :=
  gather m L s (start m n % 3) bits (n+1)

theorem prefix_mem (m L n : Nat) (bits : Data) (old : List Nat) (len w : Nat) :
    w ∈ prefixRow m L n bits old len ↔
      w ∈ old ∨ ∃ i, i<len ∧ bits n i = true ∧ slot m L n i = w := by
  induction len with
  | zero => simp [prefixRow]
  | succ len ih =>
    simp only [prefixRow]
    split
    · rename_i on
      rw [List.mem_cons,ih]
      constructor
      · rintro (eq|a|⟨i,h,b,e⟩)
        · exact .inr ⟨len,by omega,on,eq.symm⟩
        · exact .inl a
        · exact .inr ⟨i,by omega,b,e⟩
      · rintro (a|⟨i,h,b,e⟩)
        · exact .inr (.inl a)
        by_cases same : i=len
        · subst i; exact .inl e.symm
        exact .inr (.inr ⟨i,by omega,b,e⟩)
    · rename_i off
      rw [ih]
      constructor
      · rintro (a|⟨i,h,b,e⟩)
        · exact .inl a
        exact .inr ⟨i,by omega,b,e⟩
      · rintro (a|⟨i,h,b,e⟩)
        · exact .inl a
        have ne : i≠len := fun eq => off (eq ▸ b)
        exact .inr ⟨i,by omega,b,e⟩

theorem gather_mem (m L s c : Nat) (bits : Data) (n w : Nat) :
    w ∈ gather m L s c bits n ↔
      ∃ k i, i<s+2*k ∧ k<n ∧ start m k%3=c ∧ bits k i = true ∧ slot m L k i = w := by
  induction n with
  | zero => simp [gather]
  | succ n ih =>
    simp only [gather]
    split
    · rename_i eq
      rw [prefix_mem,ih]
      constructor
      · rintro (⟨k,i,hi,age,b,a,e⟩|⟨i,hi,a,e⟩)
        · exact ⟨k,i,hi,by omega,b,a,e⟩
        exact ⟨n,i,hi,by omega,eq,a,e⟩
      · rintro ⟨k,i,hi,age,b,a,e⟩
        by_cases same : k=n
        · subst k; exact .inr ⟨i,hi,a,e⟩
        exact .inl ⟨k,i,hi,by omega,b,a,e⟩
    · rename_i ne
      rw [ih]
      constructor
      · rintro ⟨k,i,hi,age,b,a,e⟩
        exact ⟨k,i,hi,by omega,b,a,e⟩
      · rintro ⟨k,i,hi,age,b,a,e⟩
        have diff : k≠n := fun h => ne (h ▸ b)
        exact ⟨k,i,hi,by omega,b,a,e⟩

theorem prefix_order (m L n : Nat) (bits : Data) (old : List Nat) (len : Nat)
    (past : ∀ w ∈ old, w < start m n)
    (ord : old.Pairwise (· > ·)) :
    (prefixRow m L n bits old len).Pairwise (· > ·) := by
  induction len with
  | zero => exact ord
  | succ len ih =>
    simp only [prefixRow]
    split
    · rw [List.pairwise_cons]
      refine ⟨?_,ih⟩
      intro w hw
      rw [prefix_mem] at hw
      rcases hw with a|⟨i,hi,_,eq⟩
      · have := past w a
        unfold slot; omega
      · unfold slot at eq ⊢; omega
    exact ih

theorem past_start {m L s : Nat} (big : 2*(2*L+3*(s+4))+1 ≤ 2^m)
    (c : Nat) (bits : Data) (n : Nat) :
    ∀ w ∈ gather m L s c bits n, w < start m n := by
  intro w hw
  obtain ⟨k,i,ok,age,_,_,rfl⟩ := (gather_mem _ _ _ _ _ _ _).mp hw
  exact earlier big ok age

theorem gather_order {m L s : Nat} (big : 2*(2*L+3*(s+4))+1 ≤ 2^m)
    (c : Nat) (bits : Data) (n : Nat) :
    (gather m L s c bits n).Pairwise (· > ·) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    simp only [gather]
    split
    · exact prefix_order _ _ _ _ _ _ (past_start big c bits n) ih
    exact ih

theorem canonical {m L s : Nat} (big : 2*(2*L+3*(s+4))+1 ≤ 2^m)
    (bits : Data) (n : Nat) : Records m L s n bits (archive m L s n bits) := by
  constructor
  · have h := gather_order big (start m n % 3) bits (n+1)
    exact h.imp (fun {_ _} ht => by omega)
  · intro w
    unfold archive
    rw [gather_mem]
    simp only [Nat.lt_succ_iff]

theorem read_archive {m L s : Nat} (big : 2*(2*L+3*(s+4))+1 ≤ 2^m)
    (p : L%3=0) (bits : Data) (n i : Nat) (ok : i < s+2*n) :
    echo (archive m L s n bits) (slot m L n i + start m n) = bits n i :=
  recover_bit big p (canonical big bits n) ok

#print axioms canonical
#print axioms read_archive
end CA.Echo.Bank

namespace CA.Echo.Bank

/-- History just before slot (n,i), including the earlier bits of n. -/
def prior (m L s n i : Nat) (bits : Data) :=
  prefixRow m L n bits (gather m L s (start m n % 3) bits n) i

theorem prior_old {m L s : Nat} (big : 2*(2*L+3*(s+4))+1 ≤ 2^m)
    (p : L%3=0) (bits : Data) (n i : Nat) :
    ∀ w ∈ prior m L s n i bits,
      w < slot m L n i ∧ w%3 = slot m L n i%3 := by
  intro w hw
  rw [prior,prefix_mem] at hw
  rw [phase p]
  rcases hw with a | ⟨j,h,_,rfl⟩
  · have early := past_start big _ _ _ w a
    obtain ⟨k,j,_,_,c,_,eq⟩ := (gather_mem _ _ _ _ _ _ _).mp a
    exact ⟨by unfold slot; omega, by rw [←eq,phase p,c]⟩
  · exact ⟨by unfold slot; omega,phase p n j⟩

theorem prior_next (m L s n i : Nat) (bits : Data) :
    prior m L s n (i+1) bits = if bits n i then
      slot m L n i :: prior m L s n i bits else prior m L s n i bits := by
  rfl

theorem completed (m L s n : Nat) (bits : Data) :
    prior m L s n (s+2*n) bits = archive m L s n bits := by
  simp [archive,gather,prior]

theorem initial (m L s : Nat) (bits : Data) : prior m L s 0 0 bits = [] := rfl

theorem bank_swap (m n : Nat) : start m (n+1)%3 ≠ start m n%3 := by
  rw [double]
  have h := power_phase (m+n)
  unfold start
  split at h <;> omega

theorem return_phase (m n : Nat) : start m (n+2)%3 = start m n%3 := by
  rw [double,double]; omega

/-- When writing the next row of this bank the old history is precisely
the archive of its preceding row, with the intervening other bank skipped. -/
theorem resumed (m L s n : Nat) (bits : Data) :
    prior m L s (n+2) 0 bits = archive m L s n bits := by
  unfold prior archive
  rw [return_phase,prefixRow,gather]
  simp only [bank_swap m n, ↓reduceIte]

theorem initial_other (m L s : Nat) (bits : Data) : prior m L s 1 0 bits = [] := by
  have h := bank_swap m 0
  unfold prior
  rw [prefixRow,gather]
  simp [Ne.symm h,gather]

#print axioms prior_old
#print axioms completed
#print axioms resumed
end CA.Echo.Bank
