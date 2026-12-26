/-
Section 4 of the paper: which of the 4,096 rules carry Banks' signal (Lemma 1) and the two-phase signal (Lemma 2).
The wire is endless and horizontal, rows -1 (top), 0 (middle), 1 (bottom). The signal moves right with its side at the top.
-/
import Universal.Bend
namespace CA

/-- Banks' signal, also the plain shape: the wire without the centre (i, 0) and the side cell (i + 1, -1). -/
def plain (i : Int) : Config Bool := fun x y => decide (-1 ≤ y ∧ y ≤ 1 ∧ ¬ (x = i ∧ y = 0) ∧ ¬ (x = i + 1 ∧ y = -1))

/-- The trailing shape: also without the cell behind the centre. -/
def trailing (i : Int) : Config Bool := fun x y => decide (-1 ≤ y ∧ y ≤ 1 ∧ ¬ (x = i ∧ y = 0) ∧ ¬ (x = i + 1 ∧ y = -1) ∧ ¬ (x = i - 1 ∧ y = 0))

def CarriesBanks (r : Rule) : Prop := ∀ i, r.ca.step (plain i) = plain (i + 1)
def CarriesTwoPhase (r : Rule) : Prop := ∀ i, r.ca.step (plain i) = trailing (i + 1) ∧ r.ca.step (trailing i) = plain (i + 1)

/-- The nine table entries that a signal fixes; b4 is the outcome of birth inside four live cells. -/
def Entries (r : Rule) (b4 : Bool) : Prop :=
  r.born 0 = false ∧ r.born 1 = false ∧ r.born 4 = true ∧ r.born 5 = b4 ∧ r.surv 1 = true ∧ r.surv 2 = false ∧ r.surv 3 = true ∧ r.surv 4 = true ∧ r.surv 5 = true

instance (r : Rule) (b : Bool) : Decidable (Entries r b) := by unfold Entries; infer_instance

theorem rows (y : Int) : y ≤ -3 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ 3 ≤ y := by omega
theorem cols (x i : Int) : x ≤ i - 3 ∨ x = i - 2 ∨ x = i - 1 ∨ x = i ∨ x = i + 1 ∨ x = i + 2 ∨ x = i + 3 ∨ i + 4 ≤ x := by omega

theorem entries_of_plain {r : Rule} {b4 : Bool} {d : Config Bool} (h : r.ca.step (plain 0) = d)
    (v : d 0 0 = b4 ∧ d 1 (-1) = true ∧ d 1 0 = false ∧ d 0 (-1) = true ∧ d 0 1 = true ∧ d 5 (-1) = true ∧ d 5 0 = true ∧ d 5 (-5) = false ∧ d 5 (-2) = false) : Entries r b4 := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := v
  rw [← h, r.step_eq] at v1 v2 v3 v4 v5 v6 v7 v8 v9
  simp [plain, Rule.next, cls] at v1 v2 v3 v4 v5 v6 v7 v8 v9
  exact ⟨v8, v9, v2, v1, v4, v3, v5, v6, v7⟩

theorem carriesBanks_iff (r : Rule) : CarriesBanks r ↔ Entries r true := by
  constructor
  · intro h; exact entries_of_plain (h 0) (by decide)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ i
    have a1 : i + 2 - 1 = i + 1 := by omega
    have a2 : i + 2 = i + 1 + 1 := by omega
    funext x y
    rw [r.step_eq]; unfold plain
    rcases rows y with hy | rfl | rfl | rfl | rfl | rfl | hy <;> rcases cols x i with hx | rfl | rfl | rfl | rfl | rfl | rfl | hx <;>
      simp (discharger := omega) only [decide_eq_true, decide_eq_false] <;> simp [Rule.next, cls, *]

theorem carriesTwoPhase_iff (r : Rule) : CarriesTwoPhase r ↔ Entries r false := by
  constructor
  · intro h; exact entries_of_plain (h 0).1 (by decide)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ i
    have a1 : i + 2 - 1 = i + 1 := by omega
    have a2 : i + 2 = i + 1 + 1 := by omega
    have a3 : ¬ i - 2 + 1 = i := by omega
    have a4 : i - 2 + 1 = i - 1 := by omega
    constructor <;> funext x y <;> rw [r.step_eq] <;> unfold plain trailing <;>
    rcases rows y with hy | rfl | rfl | rfl | rfl | rfl | hy <;> rcases cols x i with hx | rfl | rfl | rfl | rfl | rfl | rfl | hx <;>
      simp (discharger := omega) only [decide_eq_true, decide_eq_false] <;> simp [Rule.next, cls, *]

/-- To check all n below 4096, check them as 64 a + b (this keeps the recursion shallow). -/
theorem split64 {Q : Nat → Prop} (h : ∀ a, a < 64 → ∀ b, b < 64 → Q (64 * a + b)) : ∀ n, n < 4096 → Q n := by
  intro n hn
  have := h (n / 64) (by omega) (n % 64) (by omega)
  rwa [show 64 * (n / 64) + n % 64 = n by omega] at this

/-- **Lemma 1.** Exactly eight rules carry Banks' signal. -/
theorem banks_signal_rules : ∀ n, n < 4096 → (CarriesBanks (Rule.ofNat n) ↔ n ∈ [3760, 3764, 3768, 3772, 3824, 3828, 3832, 3836]) := by
  have h : ∀ n, n < 4096 → (Entries (Rule.ofNat n) true ↔ n ∈ [3760, 3764, 3768, 3772, 3824, 3828, 3832, 3836]) :=
    split64 (by decide +kernel)
  intro n hn; rw [carriesBanks_iff]; exact h n hn

/-- **Lemma 2.** Exactly eight rules carry the two-phase signal. -/
theorem two_phase_rules : ∀ n, n < 4096 → (CarriesTwoPhase (Rule.ofNat n) ↔ n ∈ [3728, 3732, 3736, 3740, 3792, 3796, 3800, 3804]) := by
  have h : ∀ n, n < 4096 → (Entries (Rule.ofNat n) false ↔ n ∈ [3728, 3732, 3736, 3740, 3792, 3796, 3800, 3804]) :=
    split64 (by decide +kernel)
  intro n hn; rw [carriesTwoPhase_iff]; exact h n hn

/-- **Theorem B, part 1.** Of the sixteen rules that carry a signal, the eight with birth in case 2a have only straight, endless wires. -/
theorem theorem_B (n : Nat) (h : CarriesBanks (Rule.ofNat n) ∨ CarriesTwoPhase (Rule.ofNat n)) (b2a : (Rule.ofNat n).born 2 = true)
    (c : Config Bool) (still : (Rule.ofNat n).ca.step c = c) (x y : Int)
    (h00 : Solid c x y) (h10 : Solid c (x + 1) y) (h01 : Solid c x (y + 1)) (h11 : Solid c (x + 1) (y + 1)) :
    (∀ a b, Piece c x y a b → ∀ i, Piece c x y i b) ∨ (∀ a b, Piece c x y a b → ∀ j, Piece c x y a j) := by
  have e : (Rule.ofNat n).born 4 = true ∧ (Rule.ofNat n).surv 2 = false := by
    rcases h with h | h
    · obtain ⟨_, _, a, _, _, b, _⟩ := (carriesBanks_iff _).1 h; exact ⟨a, b⟩
    · obtain ⟨_, _, a, _, _, b, _⟩ := (carriesTwoPhase_iff _).1 h; exact ⟨a, b⟩
  exact wires_are_straight ⟨b2a, e.1, e.2⟩ still x y h00 h10 h01 h11

#print axioms banks_signal_rules
#print axioms two_phase_rules
#print axioms theorem_B
end CA
