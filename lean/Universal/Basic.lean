/-
Definitions of Section 2 of the paper: two-dimensional cellular automata, simulation by square blocks, intrinsic universality (Definition 1).
Main result here: simulations compose, so a rule that simulates an intrinsically universal automaton is intrinsically universal.
No Mathlib; no axioms beyond Lean's standard ones (see the end of Rules.lean).
-/
namespace CA

abbrev Config (S : Type) := Int → Int → S

/-- A two-dimensional cellular automaton: a finite list of offsets and a local rule. -/
structure Automaton (S : Type) where
  nbhd : List (Int × Int)
  rule : (Fin nbhd.length → S) → S

/-- The global map. -/
def Automaton.step {S : Type} (A : Automaton S) (c : Config S) : Config S :=
  fun x y => A.rule fun i => c (x + (A.nbhd.get i).1) (y + (A.nbhd.get i).2)

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => iter f n (f a)

theorem iter_add {α : Type} (f : α → α) (m n : Nat) (a : α) : iter f (m + n) a = iter f n (iter f m a) := by
  induction m generalizing a with
  | zero => simp [iter]
  | succ m ih => rw [Nat.succ_add]; exact ih (f a)

/-- Replace every cell by its W × W pattern. -/
def enc {S T : Type} (W : Int) (φ : T → Int → Int → S) (c : Config T) : Config S :=
  fun x y => φ (c (x / W) (y / W)) (x % W) (y % W)

/-- Patterns are compared inside the W × W block only. -/
def BlockInjective {S T : Type} (W : Int) (φ : T → Int → Int → S) : Prop :=
  ∀ s t, (∀ i j, 0 ≤ i → i < W → 0 ≤ j → j < W → φ s i j = φ t i j) → s = t

/-- Definition 1 for global maps, keeping the block side W and time T explicit. -/
def Runs {A B : Type} (F : Config A → Config A) (G : Config B → Config B) (W : Int) (T : Nat) : Prop :=
  ∃ φ : B → Int → Int → A, 0 < W ∧ 0 < T ∧ BlockInjective W φ ∧
    ∀ c, iter F T (enc W φ c) = enc W φ (G c)

/-- Simulation of global maps, hiding both costs. -/
def Sim {S T : Type} (F : Config S → Config S) (G : Config T → Config T) : Prop :=
  ∃ W t, Runs F G W t

/-- Definition 1 specialised to the global maps of two cellular automata. -/
def Simulates {S T : Type} (A : Automaton S) (B : Automaton T) : Prop :=
  Sim A.step B.step

/-- Definition 1. State sets are Fin n, that is, all finite sets up to renaming. -/
def IntrinsicallyUniversal {S : Type} (A : Automaton S) : Prop :=
  ∀ (n : Nat) (B : Automaton (Fin n)), Simulates A B

theorem ediv_block (x a b : Int) (ha : 0 < a) : x / (a * b) = x / a / b := by
  rw [Int.ediv_ediv, ite_eq_right (by omega), Int.sub_zero]

theorem emod_block (x a b : Int) : x % (a * b) % a = x % a :=
  Int.emod_emod_of_dvd x (Int.dvd_mul_right a b)

theorem emod_ediv_block (x a b : Int) (ha : 0 < a) : x % (a * b) / a = x / a % b := by
  have h1 : x % (a * b) = x + a * (-(b * (x / a / b))) := by
    rw [Int.emod_def, ediv_block x a b ha, Int.mul_neg, ← Int.mul_assoc]; rfl
  rw [h1, Int.add_mul_ediv_left _ _ (Int.ne_of_gt ha), Int.emod_def]; rfl

theorem Runs.sim {S T : Type} {A : Automaton S} {B : Automaton T} {W G}
    (r : Runs A.step B.step W G) : Simulates A B :=
  ⟨W, G, r⟩

theorem Runs.trans {S T U : Type} {A : Config S → Config S} {B : Config T → Config T} {C : Config U → Config U}
    {W₁ W₂ G₁ G₂} (h₁ : Runs A B W₁ G₁) (h₂ : Runs B C W₂ G₂) :
    Runs A C (W₁ * W₂) (G₁ * G₂) := by
  obtain ⟨φ₁, hW₁, hG₁, inj₁, sim₁⟩ := h₁
  obtain ⟨φ₂, hW₂, hG₂, inj₂, sim₂⟩ := h₂
  let φ : U → Int → Int → S := fun u i j => φ₁ (φ₂ u (i / W₁) (j / W₁)) (i % W₁) (j % W₁)
  have henc : ∀ c, enc W₁ φ₁ (enc W₂ φ₂ c) = enc (W₁ * W₂) φ c := by
    intro c; funext x y
    simp only [enc, φ, ediv_block _ _ _ hW₁, emod_block, emod_ediv_block _ _ _ hW₁]
  have hsim : ∀ n d, iter A (G₁ * n) (enc W₁ φ₁ d) = enc W₁ φ₁ (iter B n d) := by
    intro n
    induction n with
    | zero => intro d; rfl
    | succ n ih => intro d; rw [Nat.mul_succ, Nat.add_comm, iter_add, sim₁, ih]; rfl
  refine ⟨φ, Int.mul_pos hW₁ hW₂, Nat.mul_pos hG₁ hG₂, ?_, ?_⟩
  · intro s t h
    apply inj₂; intro i j hi hi' hj hj'
    apply inj₁; intro i' j' hk hk' hl hl'
    have key : ∀ a b : Int, 0 ≤ a → a < W₂ → 0 ≤ b → b < W₁ →
        0 ≤ b + W₁ * a ∧ b + W₁ * a < W₁ * W₂ ∧ (b + W₁ * a) / W₁ = a ∧ (b + W₁ * a) % W₁ = b := by
      intro a b ha ha' hb hb'
      have m0 : 0 ≤ W₁ * a := Int.mul_nonneg (Int.le_of_lt hW₁) ha
      have m1 : W₁ * (a + 1) ≤ W₁ * W₂ := Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hW₁)
      rw [Int.mul_add, Int.mul_one] at m1
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt hW₁), Int.ediv_eq_zero_of_lt hb hb']; omega
      · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hb hb']
    obtain ⟨p1, p2, p3, p4⟩ := key i i' hi hi' hk hk'
    obtain ⟨q1, q2, q3, q4⟩ := key j j' hj hj' hl hl'
    have := h _ _ p1 p2 q1 q2
    simpa only [φ, p3, p4, q3, q4] using this
  · intro c
    rw [← henc, hsim, sim₂, henc]

theorem Sim.trans {S T U : Type} {A : Config S → Config S} {B : Config T → Config T}
    {C : Config U → Config U} (h₁ : Sim A B) (h₂ : Sim B C) : Sim A C := by
  obtain ⟨w, t, h⟩ := h₁
  obtain ⟨u, s, k⟩ := h₂
  exact ⟨w * u, t * s, h.trans k⟩

theorem Simulates.trans {S T U : Type} {A : Automaton S} {B : Automaton T} {C : Automaton U}
    (h₁ : Simulates A B) (h₂ : Simulates B C) : Simulates A C :=
  Sim.trans h₁ h₂

/-- The shortcut: to prove a rule intrinsically universal, one block for one intrinsically universal automaton is enough. -/
theorem IntrinsicallyUniversal.of_simulates {S T : Type} {A : Automaton S} {B : Automaton T}
    (hB : IntrinsicallyUniversal B) (h : Simulates A B) : IntrinsicallyUniversal A :=
  fun n C => h.trans (hB n C)

end CA
