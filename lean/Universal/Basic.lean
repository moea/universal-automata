/-! Definitions for Section 2, shared unchanged by both Lean toolchains. -/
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

end CA
