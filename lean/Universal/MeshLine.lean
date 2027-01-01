import Universal.MeshSum

/-! Odd-even transposition on a line of `L` records with natural number keys.

`L + 2` rounds sort. The proof follows the number of zeros among the first `j` places for
each threshold predicate: one round replaces it by the smaller of its left neighbour plus
one and its right neighbour. Three facts are exported: the threshold form of sortedness,
preservation of every property of single records, and preservation of the existence of a
record with a given property. The last two replace any bookkeeping of permutations. -/
namespace CA.Mesh

section line
variable {α : Type} (key : α → Nat)

def lo (a b : α) : α := if key a ≤ key b then a else b
def hi (a b : α) : α := if key a ≤ key b then b else a

/-- Round `t` compares the places `p`, `p + 1` with `p ≡ t (mod 2)`. -/
def round (L t : Nat) (a : Nat → α) (p : Nat) : α :=
  if p % 2 = t % 2 then (if p + 1 < L then lo key (a p) (a (p + 1)) else a p)
  else (if p = 0 then a p else hi key (a (p - 1)) (a p))

def rounds (L : Nat) (a : Nat → α) : Nat → Nat → α
  | 0 => a
  | t + 1 => round key L t (rounds L a t)

theorem round_left {L t p : Nat} (a : Nat → α) (h : p % 2 = t % 2) (hp : p + 1 < L) :
    round key L t a p = lo key (a p) (a (p + 1)) := by rw [round, ifp h, ifp hp]

theorem round_right {L t p : Nat} (a : Nat → α) (h : p % 2 = t % 2) :
    round key L t a (p + 1) = hi key (a p) (a (p + 1)) := by
  rw [round, ifn (by omega), ifn (by omega)]; rfl

theorem round_end {L t p : Nat} (a : Nat → α) (h : p % 2 = t % 2) (hp : ¬ p + 1 < L) :
    round key L t a p = a p := by rw [round, ifp h, ifn hp]

theorem round_start {L t : Nat} (a : Nat → α) (h : t % 2 = 1) : round key L t a 0 = a 0 := by
  rw [round, ifn (by omega), ifp rfl]

theorem lo_or (a b : α) : lo key a b = a ∨ lo key a b = b := by unfold lo; split <;> simp
theorem hi_or (a b : α) : hi key a b = a ∨ hi key a b = b := by unfold hi; split <;> simp

/-- A property of records survives. -/
theorem rounds_all {L : Nat} {a : Nat → α} {Q : α → Prop} (H : ∀ p, p < L → Q (a p)) :
    ∀ t p, p < L → Q (rounds key L a t p) := by
  intro t
  induction t with
  | zero => exact H
  | succ t ih =>
    intro p hp
    show Q (round key L t _ p)
    unfold round
    split
    · split
      · rcases lo_or key (rounds key L a t p) (rounds key L a t (p + 1)) with e | e <;> rw [e]
        · exact ih p hp
        · exact ih (p + 1) (by omega)
      · exact ih p hp
    · split
      · exact ih p hp
      · rcases hi_or key (rounds key L a t (p - 1)) (rounds key L a t p) with e | e <;> rw [e]
        · exact ih (p - 1) (by omega)
        · exact ih p hp

/-- A record with a given property does not disappear. -/
theorem rounds_some {L : Nat} {a : Nat → α} {Q : α → Prop} (H : ∃ p, p < L ∧ Q (a p)) :
    ∀ t, ∃ p, p < L ∧ Q (rounds key L a t p) := by
  intro t
  induction t with
  | zero => exact H
  | succ t ih =>
    obtain ⟨p, hp, q⟩ := ih
    have pair : ∀ r, r % 2 = t % 2 → r + 1 < L → (Q (rounds key L a t r) ∨ Q (rounds key L a t (r + 1))) →
        ∃ p, p < L ∧ Q (rounds key L a (t + 1) p) := by
      intro r hr hl h
      have e1 := round_left key (rounds key L a t) hr hl
      have e2 := round_right key (L := L) (rounds key L a t) hr
      by_cases c : key (rounds key L a t r) ≤ key (rounds key L a t (r + 1))
      · rw [lo, ifp c] at e1; rw [hi, ifp c] at e2
        rcases h with h | h
        · exact ⟨r, by omega, by show Q (round key L t _ r); rw [e1]; exact h⟩
        · exact ⟨r + 1, hl, by show Q (round key L t _ (r + 1)); rw [e2]; exact h⟩
      · rw [lo, ifn c] at e1; rw [hi, ifn c] at e2
        rcases h with h | h
        · exact ⟨r + 1, hl, by show Q (round key L t _ (r + 1)); rw [e2]; exact h⟩
        · exact ⟨r, by omega, by show Q (round key L t _ r); rw [e1]; exact h⟩
    by_cases e : p % 2 = t % 2
    · by_cases l : p + 1 < L
      · exact pair p e l (Or.inl q)
      · exact ⟨p, hp, by show Q (round key L t _ p); rw [round_end key _ e l]; exact q⟩
    · by_cases z : p = 0
      · subst z
        exact ⟨0, hp, by show Q (round key L t _ 0); rw [round_start key _ (by omega)]; exact q⟩
      · exact pair (p - 1) (by omega) (by omega) (Or.inr (by rw [show p - 1 + 1 = p by omega]; exact q))

/-! ### Thresholds -/

/-- A predicate that holds from some key on. -/
def Up (P : α → Bool) : Prop := ∀ a b, key a ≤ key b → P a = true → P b = true

def nz (b : Bool) : Nat := if b then 0 else 1

/-- The number of zeros among the first `j` places. -/
def zeros (P : α → Bool) (a : Nat → α) (j : Nat) : Nat := sum j fun p => nz (P (a p))

variable {key} {P : α → Bool} (up : Up key P)

private theorem pair_zeros (up : Up key P) (a b : α) :
    nz (P (lo key a b)) + nz (P (hi key a b)) = nz (P a) + nz (P b) ∧
      nz (P (lo key a b)) = min 1 (nz (P a) + nz (P b)) := by
  unfold lo hi
  by_cases h : key a ≤ key b
  · rw [ifp h, ifp h]
    have := up a b h
    cases ha : P a <;> cases hb : P b <;> simp_all [nz]
  · rw [ifn h, ifn h]
    have := up b a (by omega)
    cases ha : P a <;> cases hb : P b <;> simp_all [nz]

private theorem zeros_still (up : Up key P) {L t : Nat} (a : Nat → α) :
    ∀ n j, j = 2 * n + t % 2 → j ≤ L → zeros P (round key L t a) j = zeros P a j := by
  intro n
  induction n with
  | zero =>
    intro j hj hL
    by_cases h : t % 2 = 0
    · have : j = 0 := by omega
      subst this; rfl
    · have : j = 1 := by omega
      subst this
      show 0 + nz (P (round key L t a 0)) = 0 + nz (P (a 0))
      rw [round_start key a (by omega)]
  | succ n ih =>
    intro j hj hL
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    have h := ih i (by omega) (by omega)
    show zeros P (round key L t a) i + nz (P (round key L t a i)) + nz (P (round key L t a (i + 1))) =
      zeros P a i + nz (P (a i)) + nz (P (a (i + 1)))
    rw [h, round_left key a (by omega) (by omega), round_right key a (by omega)]
    have := (pair_zeros up (a i) (a (i + 1))).1
    omega

private theorem zeros_idle (up : Up key P) {L t j : Nat} (a : Nat → α) (h : j % 2 = t % 2) (hj : j ≤ L) :
    zeros P (round key L t a) j = zeros P a j :=
  zeros_still up a (j / 2) j (by omega) hj

private theorem zeros_all (up : Up key P) (L t : Nat) (a : Nat → α) :
    zeros P (round key L t a) L = zeros P a L := by
  by_cases h : L % 2 = t % 2
  · exact zeros_idle up a h (Nat.le_refl _)
  · cases L with
    | zero => rfl
    | succ L =>
      show zeros P (round key (L + 1) t a) L + nz (P (round key (L + 1) t a L)) = zeros P a L + nz (P (a L))
      rw [zeros_idle up a (by omega) (by omega), round_end key a (by omega) (by omega)]

private theorem zeros_active (up : Up key P) {L t j : Nat} (a : Nat → α) (h : j % 2 = t % 2) (hj : j + 2 ≤ L) :
    zeros P (round key L t a) (j + 1) = min (zeros P a j + 1) (zeros P a (j + 2)) := by
  show zeros P (round key L t a) j + nz (P (round key L t a j)) =
    min (zeros P a j + 1) (zeros P a j + nz (P (a j)) + nz (P (a (j + 1))))
  rw [zeros_idle up a h (by omega), round_left key a h (by omega), (pair_zeros up (a j) (a (j + 1))).2]
  omega

theorem nz_le (b : Bool) : nz b ≤ 1 := by cases b <;> decide

theorem zeros_mono (P : α → Bool) (a : Nat → α) (i d : Nat) :
    zeros P a i ≤ zeros P a (i + d) ∧ zeros P a (i + d) ≤ zeros P a i + d := by
  unfold zeros
  rw [sum_split]
  have h := sum_le (n := d) fun p _ => nz_le (P (a (i + p)))
  rw [sum_const, Nat.mul_one] at h
  omega

private theorem zeros_low (up : Up key P) (L : Nat) (a : Nat → α) :
    ∀ t, zeros P (rounds key L a t) L = zeros P a L ∧ ∀ j, j ≤ L →
      (j ≤ zeros P (rounds key L a t) j ∨ zeros P a L ≤ zeros P (rounds key L a t) j ∨
        j + t + zeros P a L ≤ 2 * zeros P (rounds key L a t) j + L + (if j % 2 = t % 2 then 1 else 2)) := by
  intro t
  induction t with
  | zero =>
    refine ⟨rfl, fun j hj => Or.inr (Or.inr ?_)⟩
    have h := (zeros_mono P a j (L - j)).2
    rw [show j + (L - j) = L by omega] at h
    show j + 0 + zeros P a L ≤ 2 * zeros P a j + L + _
    split <;> omega
  | succ t ih =>
    obtain ⟨all, low⟩ := ih
    have all' : zeros P (rounds key L a (t + 1)) L = zeros P a L := (zeros_all up L t _).trans all
    refine ⟨all', fun j hj => ?_⟩
    by_cases h : j % 2 = t % 2
    · have e : zeros P (rounds key L a (t + 1)) j = zeros P (rounds key L a t) j := zeros_idle up _ h hj
      have := low j hj
      rw [ifp h] at this
      rw [e, ifn (by omega)]
      omega
    · by_cases z : j = 0
      · exact Or.inl (by omega)
      by_cases f : j = L
      · subst f; exact Or.inr (Or.inl (by omega))
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have e : zeros P (rounds key L a (t + 1)) (i + 1) =
          min (zeros P (rounds key L a t) i + 1) (zeros P (rounds key L a t) (i + 2)) :=
        zeros_active up _ (by omega) (by omega)
      have l1 := low i (by omega)
      have l2 := low (i + 2) (by omega)
      rw [ifp (by omega)] at l1 l2
      rw [e, ifp (by omega)]
      omega

/-- **Odd-even transposition sorts**, in threshold form. -/
theorem rounds_threshold (up : Up key P) {L : Nat} (a : Nat → α) {t p : Nat} (ht : L + 2 ≤ t) (hp : p < L) :
    P (rounds key L a t p) = decide (zeros P a L ≤ p) := by
  have at' : ∀ j, j ≤ L → zeros P (rounds key L a t) j = min j (zeros P a L) := by
    intro j hj
    obtain ⟨all, low⟩ := zeros_low up L a t
    have l := low j hj
    have u1 := (zeros_mono P (rounds key L a t) 0 j).2
    have u2 := (zeros_mono P (rounds key L a t) j (L - j)).1
    rw [show j + (L - j) = L by omega, all] at u2
    have z : zeros P (rounds key L a t) 0 = 0 := rfl
    rw [Nat.zero_add, z] at u1
    have : (if j % 2 = t % 2 then 1 else 2) ≤ 2 := by split <;> omega
    omega
  have h0 := at' p (by omega)
  have h1 := at' (p + 1) hp
  have h2 : zeros P (rounds key L a t) (p + 1) = zeros P (rounds key L a t) p + nz (P (rounds key L a t p)) := rfl
  cases h : P (rounds key L a t p)
  · rw [h, show nz false = 1 from rfl] at h2
    exact (decide_eq_false (by omega)).symm
  · rw [h, show nz true = 0 from rfl] at h2
    exact (decide_eq_true (by omega)).symm

theorem up_above (c : Nat) : Up key (fun b : α => decide (c < key b)) := by
  intro a b h pa
  have := of_decide_eq_true pa
  exact decide_eq_true (by omega)

theorem rounds_sorted {L : Nat} (a : Nat → α) {t p p' : Nat} (ht : L + 2 ≤ t) (h : p ≤ p') (hp : p' < L) :
    key (rounds key L a t p) ≤ key (rounds key L a t p') := by
  apply Nat.le_of_not_lt
  intro bad
  have u := up_above (key := key) (key (rounds key L a t p'))
  have e1 := rounds_threshold u a ht (show p < L by omega)
  have e2 := rounds_threshold u a ht hp
  rw [decide_eq_true bad] at e1
  rw [decide_eq_false (Nat.lt_irrefl _)] at e2
  have h1 := of_decide_eq_true e1.symm
  have h2 := of_decide_eq_false e2.symm
  omega

end line

/-- A monotone map of `[0, n)` onto itself is the identity. -/
theorem mono_onto {n : Nat} {v : Nat → Nat} (mono : ∀ i j, i ≤ j → j < n → v i ≤ v j)
    (onto : ∀ i, i < n → ∃ j, j < n ∧ v j = i) :
    ∀ i, i < n → v i = i := by
  have up : ∀ i, i < n → v i ≤ i := by
    intro i
    induction i with
    | zero =>
      intro h
      obtain ⟨j, hj, e⟩ := onto 0 h
      have := mono 0 j (by omega) hj
      omega
    | succ i ih =>
      intro h
      obtain ⟨j, hj, e⟩ := onto (i + 1) h
      by_cases c : i + 1 ≤ j
      · have := mono (i + 1) j c hj
        omega
      · have := mono j i (by omega) (by omega)
        have := ih (by omega)
        omega
  have down : ∀ d i, i + d + 1 = n → i ≤ v i := by
    intro d
    induction d with
    | zero =>
      intro i h
      obtain ⟨j, hj, e⟩ := onto i (by omega)
      have := mono j i (by omega) (by omega)
      omega
    | succ d ih =>
      intro i h
      obtain ⟨j, hj, e⟩ := onto i (by omega)
      by_cases c : j ≤ i
      · have := mono j i c (by omega)
        omega
      · have := mono (i + 1) j (by omega) hj
        have := ih (i + 1) (by omega)
        omega
  intro i hi
  have := up i hi
  have := down (n - 1 - i) i (by omega)
  omega

/-- Sorting by distinct tags `d p` moves the record at `e p` to place `p`. -/
theorem rounds_perm {α : Type} {key : α → Nat} {L : Nat} {a : Nat → α} {tag : α → Nat} {d e : Nat → Nat}
    (mono : ∀ a b, key a ≤ key b → tag a ≤ tag b) (td : ∀ p, p < L → tag (a p) = d p)
    (he : ∀ p, p < L → e p < L) (ed : ∀ p, p < L → e (d p) = p)
    (de : ∀ p, p < L → d (e p) = p) {t p : Nat} (ht : L + 2 ≤ t) (hp : p < L) :
    rounds key L a t p = a (e p) := by
  have from' : ∀ p, p < L → ∃ q, q < L ∧ rounds key L a t p = a q :=
    rounds_all key (Q := fun b => ∃ q, q < L ∧ b = a q) (fun p hp => ⟨p, hp, rfl⟩) t
  have id := mono_onto (n := L) (v := fun p => tag (rounds key L a t p))
    (fun i j h hj => mono _ _ (rounds_sorted a ht h hj))
    (fun i hi => by
      obtain ⟨p, hp, q⟩ := rounds_some key (Q := fun b => tag b = i) ⟨e i, he i hi, by rw [td _ (he i hi), de i hi]⟩ t
      exact ⟨p, hp, q⟩)
  obtain ⟨q, hq, e'⟩ := from' p hp
  have h := id p hp
  simp only [e', td q hq] at h
  rw [e', ← h, ed q hq]

/-- **Spreading.** A mark passes along linked neighbours, one link per round, in both directions. -/
theorem spread {L : Nat} {g : Nat → Nat → Prop} {link : Nat → Prop}
    (keep : ∀ t p, p < L → g t p → g (t + 1) p)
    (right : ∀ t p, p % 2 = t % 2 → p + 1 < L → link p → g t p → g (t + 1) (p + 1))
    (left : ∀ t p, p % 2 = t % 2 → p + 1 < L → link p → g t (p + 1) → g (t + 1) p)
    {a b : Nat} (hab : a ≤ b) (hb : b < L) (links : ∀ p, a ≤ p → p < b → link p) {t : Nat} (ht : L + 2 ≤ t) :
    (g 0 a → g t b) ∧ (g 0 b → g t a) := by
  constructor
  · intro start
    have front : ∀ t p, a ≤ p → p ≤ b → (p = a ∨ p + a % 2 ≤ a + t) → g t p := by
      intro t
      induction t with
      | zero =>
        intro p h1 h2 h3
        have : p = a := by omega
        rw [this]; exact start
      | succ t ih =>
        intro p h1 h2 h3
        by_cases c : p = a ∨ p + a % 2 ≤ a + t
        · exact keep t p (by omega) (ih p h1 h2 c)
        · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
          exact right t q (by omega) (by omega) (links q (by omega) (by omega)) (ih q (by omega) (by omega) (by omega))
    exact front t b hab (Nat.le_refl _) (by omega)
  · intro start
    have front : ∀ t p, a ≤ p → p ≤ b → (p = b ∨ b + 1 ≤ p + t + b % 2) → g t p := by
      intro t
      induction t with
      | zero =>
        intro p h1 h2 h3
        have : p = b := by omega
        rw [this]; exact start
      | succ t ih =>
        intro p h1 h2 h3
        by_cases c : p = b ∨ b + 1 ≤ p + t + b % 2
        · exact keep t p (by omega) (ih p h1 h2 c)
        · exact left t p (by omega) (by omega) (links p (by omega) (by omega)) (ih (p + 1) (by omega) (by omega) (by omega))
    exact front t a (Nat.le_refl _) hab (by omega)

#print axioms rounds_threshold
#print axioms rounds_perm
#print axioms spread
end CA.Mesh
