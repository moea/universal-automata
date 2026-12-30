/-
Lemma 4 of Section 8.1 classifies the rules that carry either signal.
The wire is endless and horizontal. The signal moves right with its centre in row 0 and its side at the top.
Rows 1 and 3 of the table use wire rows -1, 0 and 1. Row 2 uses wire rows -1 through w - 2 for any w ≥ 4.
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

/-- **Signal classification, row 1.** Exactly eight rules carry Banks' signal on a wire three cells wide. -/
theorem banks_signal_rules : ∀ n, n < 4096 → (CarriesBanks (Rule.ofNat n) ↔ n ∈ [3760, 3764, 3768, 3772, 3824, 3828, 3832, 3836]) := by
  have h : ∀ n, n < 4096 → (Entries (Rule.ofNat n) true ↔ n ∈ [3760, 3764, 3768, 3772, 3824, 3828, 3832, 3836]) :=
    split64 (by decide +kernel)
  intro n hn; rw [carriesBanks_iff]; exact h n hn

/-- Banks' signal on a wire with w rows, -1 to w - 2. -/
def plainWide (w i : Int) : Config Bool := fun x y => decide (-1 ≤ y ∧ y ≤ w - 2 ∧ ¬ (x = i ∧ y = 0) ∧ ¬ (x = i + 1 ∧ y = -1))

def CarriesWide (w : Int) (r : Rule) : Prop := ∀ i, r.ca.step (plainWide w i) = plainWide w (i + 1)

/-- The eight table entries that Banks' signal fixes on a wider wire: survival between two opposite live cells is free. -/
def WideEntries (r : Rule) : Prop :=
  r.born 0 = false ∧ r.born 1 = false ∧ r.born 4 = true ∧ r.born 5 = true ∧ r.surv 1 = true ∧ r.surv 2 = false ∧ r.surv 4 = true ∧ r.surv 5 = true

instance (r : Rule) : Decidable (WideEntries r) := by unfold WideEntries; infer_instance

theorem plainWide_three (i : Int) : plainWide 3 i = plain i := rfl

theorem wideRows (w y : Int) (_hw : 4 ≤ w) : y ≤ -3 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ (2 ≤ y ∧ y ≤ w - 3) ∨ y = w - 2 ∨ y = w - 1 ∨ w ≤ y := by omega

theorem carriesWide_iff (w : Int) (hw : 4 ≤ w) (r : Rule) : CarriesWide w r ↔ WideEntries r := by
  constructor
  · intro h
    have g : ∀ x y, r.ca.step (plainWide w 0) x y = plainWide w 1 x y := fun x y => by rw [h 0]; rfl
    have v1 := g 0 0
    have v2 := g 1 (-1)
    have v3 := g 1 0
    have v4 := g 0 (-1)
    have v5 := g 5 (-1)
    have v6 := g 5 0
    have v7 := g 5 (-5)
    have v8 := g 5 (-2)
    rw [r.step_eq] at v1 v2 v3 v4 v5 v6 v7 v8
    have b1 : (1 : Int) ≤ w - 2 := by omega
    have b2 : (2 : Int) ≤ w := by omega
    have b3 : (-1 : Int) ≤ w - 2 := by omega
    simp [plainWide, Rule.next, cls, b1, b2, b3] at v1 v2 v3 v4 v5 v6 v7 v8
    exact ⟨v7, v8, v2, v1, v4, v3, v5, v6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩ i
    have a1 : i + 2 - 1 = i + 1 := by omega
    have a2 : i + 2 = i + 1 + 1 := by omega
    funext x y
    rw [r.step_eq]; unfold plainWide
    rcases wideRows w y hw with hy | rfl | rfl | rfl | rfl | hy | rfl | rfl | hy <;> rcases cols x i with hx | rfl | rfl | rfl | rfl | rfl | rfl | hx <;>
      simp (discharger := omega) only [decide_eq_true, decide_eq_false] <;> simp [Rule.next, cls, *]

/-- **Signal classification, row 2.** On a wire of any width from 4 on, exactly sixteen rules carry Banks' signal: the eight of row 1 and those with 512 less. -/
theorem wide_signal_rules (w : Int) (hw : 4 ≤ w) : ∀ n, n < 4096 → (CarriesWide w (Rule.ofNat n) ↔
    n ∈ [3248, 3252, 3256, 3260, 3312, 3316, 3320, 3324, 3760, 3764, 3768, 3772, 3824, 3828, 3832, 3836]) := by
  have h : ∀ n, n < 4096 → (WideEntries (Rule.ofNat n) ↔ n ∈ [3248, 3252, 3256, 3260, 3312, 3316, 3320, 3324, 3760, 3764, 3768, 3772, 3824, 3828, 3832, 3836]) :=
    split64 (by decide +kernel)
  intro n hn; rw [carriesWide_iff w hw]; exact h n hn

/-- **Signal classification, row 3.** Exactly eight rules carry the two-phase signal on a wire three cells wide. -/
theorem two_phase_rules : ∀ n, n < 4096 → (CarriesTwoPhase (Rule.ofNat n) ↔ n ∈ [3728, 3732, 3736, 3740, 3792, 3796, 3800, 3804]) := by
  have h : ∀ n, n < 4096 → (Entries (Rule.ofNat n) false ↔ n ∈ [3728, 3732, 3736, 3740, 3792, 3796, 3800, 3804]) :=
    split64 (by decide +kernel)
  intro n hn; rw [carriesTwoPhase_iff]; exact h n hn

/-- The five entries shared by all signal rules with B2a on. -/
theorem signal_conditions {r : Rule}
    (h : CarriesBanks r ∨ CarriesTwoPhase r ∨ ∃ w, 4 ≤ w ∧ CarriesWide w r)
    (b2a : r.born 2 = true) : Corner r ∧ r.born 0 = false ∧ r.born 1 = false := by
  rcases h with h | h | ⟨w, hw, h⟩
  · obtain ⟨a,b,c,_,_,d,_⟩ := (carriesBanks_iff _).1 h
    exact ⟨⟨b2a,c,d⟩,a,b⟩
  · obtain ⟨a,b,c,_,_,d,_⟩ := (carriesTwoPhase_iff _).1 h
    exact ⟨⟨b2a,c,d⟩,a,b⟩
  · obtain ⟨a,b,c,_,_,d,_⟩ := (carriesWide_iff w hw _).1 h
    exact ⟨⟨b2a,c,d⟩,a,b⟩

/-- **Theorem 5, part 1.** Take a rule that carries one of the two signals on a wire three cells wide, or Banks' signal on a wider wire.
If it has birth in case 2a, it has only straight, endless wires. By the lemmas above these are twelve rules; `twelve_rules` lists them. -/
theorem still_wire_geometry (n : Nat) (h : CarriesBanks (Rule.ofNat n) ∨ CarriesTwoPhase (Rule.ofNat n) ∨ ∃ w, 4 ≤ w ∧ CarriesWide w (Rule.ofNat n))
    (b2a : (Rule.ofNat n).born 2 = true) (c : Config Bool) (still : (Rule.ofNat n).ca.step c = c) (x y : Int)
    (h00 : Solid c x y) (h10 : Solid c (x + 1) y) (h01 : Solid c x (y + 1)) (h11 : Solid c (x + 1) (y + 1)) :
    (∀ a b, Piece c x y a b → ∀ i, Piece c x y i b) ∨ (∀ a b, Piece c x y a b → ∀ j, Piece c x y a j) := by
  exact wires_are_straight (signal_conditions h b2a).1 still x y h00 h10 h01 h11

/-- **Theorem 5, part 2.** Agreement on any piece persists, even for a piece
containing no 2 × 2 square. -/
theorem still_wire_independence {r : Rule}
    (h : CarriesBanks r ∨ CarriesTwoPhase r ∨ ∃ w, 4 ≤ w ∧ CarriesWide w r)
    (b2a : r.born 2 = true) {c d d' : Config Bool} (still : r.ca.step c = c)
    (hd : ∀ a b, d a b = true → Solid c a b) (hd' : ∀ a b, d' a b = true → Solid c a b)
    (x y : Int) (agree : ∀ a b, Piece c x y a b → d a b = d' a b) :
    ∀ n a b, Piece c x y a b → iter r.ca.step n d a b = iter r.ca.step n d' a b := by
  obtain ⟨corner,b0,b1⟩ := signal_conditions h b2a
  exact pieces_independent corner b0 b1 still hd hd' x y agree

#print axioms banks_signal_rules
#print axioms wide_signal_rules
#print axioms two_phase_rules
#print axioms still_wire_geometry
#print axioms still_wire_independence
end CA
