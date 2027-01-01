/-!
# Deletion-two tag systems

A 2-tag system deletes the first two letters of its word and appends the
production of the first.  `Run prod S n u v` says that `n` deletions lead from
`u` to `v` and that every letter whose production was used satisfies `S`.
-/
namespace TagLoader

variable {α β : Type}

/-- One deletion.  A word with fewer than two letters is left alone. -/
def step (prod : α → List α) : List α → List α
  | a :: _ :: rest => rest ++ prod a
  | w => w

/-- `n` deletions. -/
def iter (prod : α → List α) : Nat → List α → List α
  | 0, w => w
  | n+1, w => iter prod n (step prod w)

/-- `n` deletions from `u` to `v`; every selected letter satisfies `S`. -/
inductive Run (prod : α → List α) (S : α → Prop) : Nat → List α → List α → Prop where
  | refl (u : List α) : Run prod S 0 u u
  | cons {a b : α} {rest v : List α} {n : Nat} :
      S a → Run prod S n (rest ++ prod a) v → Run prod S (n+1) (a :: b :: rest) v

theorem Run.trans {prod : α → List α} {S : α → Prop} {m n : Nat} {u v w : List α}
    (h₁ : Run prod S m u v) (h₂ : Run prod S n v w) : Run prod S (m+n) u w := by
  induction h₁ with
  | refl => simpa using h₂
  | @cons a b rest v k s _ ih =>
    have e : k + 1 + n = (k + n) + 1 := by omega
    rw [e]
    exact Run.cons s (ih h₂)

theorem Run.iter {prod : α → List α} {S : α → Prop} {n : Nat} {u v : List α}
    (h : Run prod S n u v) : iter prod n u = v := by
  induction h with
  | refl => rfl
  | cons _ _ ih => simpa [TagLoader.iter, step] using ih

/-- The selected letters are in the word that is read. -/
theorem Run.weaken {prod : α → List α} {S T : α → Prop} (hST : ∀ x, S x → T x)
    {n : Nat} {u v : List α} (h : Run prod S n u v) : Run prod T n u v := by
  induction h with
  | refl => exact .refl _
  | cons s _ ih => exact .cons (hST _ s) ih

/-- A run depends only on the productions of the selected letters.  Any map of
alphabets that respects those productions carries the run across. -/
theorem Run.map {prod : α → List α} {prod' : β → List β} {S : α → Prop} (φ : α → β)
    (hφ : ∀ x, S x → prod' (φ x) = (prod x).map φ) {n : Nat} {u v : List α}
    (h : Run prod S n u v) :
    Run prod' (fun y => ∃ x, S x ∧ φ x = y) n (u.map φ) (v.map φ) := by
  induction h with
  | refl => exact .refl _
  | @cons a b rest v k s _ ih =>
    refine Run.cons (a := φ a) (b := φ b) ⟨a, s, rfl⟩ ?_
    simpa [hφ a s] using ih

/-- Letters at even positions (`false`) or at odd positions (`true`). -/
def sel : Bool → List α → List α
  | _, [] => []
  | false, a :: t => a :: sel true t
  | true, _ :: t => sel false t

@[simp] theorem sel_nil (p : Bool) : sel p ([] : List α) = [] := by cases p <;> rfl

theorem sel_cons2 (p : Bool) (x y : α) (t : List α) :
    sel p (x :: y :: t) = (if p then y else x) :: sel p t := by
  cases p <;> rfl

theorem sel_single (p : Bool) (x : α) : sel p [x] = if p then [] else [x] := by
  cases p <;> rfl

theorem sel_mem {p : Bool} {u : List α} {x : α} (h : x ∈ sel p u) : x ∈ u := by
  induction u generalizing p with
  | nil => simp at h
  | cons a t ih =>
    cases p with
    | false =>
      simp only [sel, List.mem_cons] at h
      rcases h with h | h
      · simp [h]
      · exact List.mem_cons_of_mem _ (ih h)
    | true =>
      simp only [sel] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem sel_append_even (p : Bool) : ∀ (u v : List α), u.length % 2 = 0 →
    sel p (u ++ v) = sel p u ++ sel p v
  | [], v, _ => by simp
  | [a], v, h => by simp at h
  | a :: b :: u, v, h => by
    have h' : u.length % 2 = 0 := by simp at h; omega
    have ih := sel_append_even p u v h'
    simp only [List.cons_append, sel_cons2, ih]

/-- The sweep over an even stretch `u` at the head of the word: the letters of
`u` at even positions are selected in order and their productions go behind. -/
theorem Run.sweep (prod : α → List α) (S : α → Prop) : ∀ (u v : List α),
    u.length % 2 = 0 → (∀ x ∈ u, S x) →
    Run prod S (u.length / 2) (u ++ v) (v ++ (sel false u).flatMap prod)
  | [], v, _, _ => by simpa using Run.refl v
  | [a], v, h, _ => by simp at h
  | a :: b :: u, v, h, hS => by
    have h' : u.length % 2 = 0 := by simp at h; omega
    have ih := Run.sweep prod S u (v ++ prod a) h' (fun x hx => hS x (by simp [hx]))
    have e : (a :: b :: u).length / 2 = u.length / 2 + 1 := by simp; omega
    rw [e]
    refine Run.cons (hS a (by simp)) ?_
    simpa [sel, List.append_assoc] using ih

end TagLoader
