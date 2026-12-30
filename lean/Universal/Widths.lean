import Universal.Signals
/-! Supplement to the signal classification in Lemma 4. Coordinates and table entries follow Universal.Signals. -/
namespace CA.Widths

def trail (w i : Int) : Config Bool := fun x y =>
  decide (-1 ≤ y ∧ y ≤ w - 2 ∧ ¬ (x = i ∧ y = 0) ∧ ¬ (x = i + 1 ∧ y = -1) ∧ ¬ (x = i - 1 ∧ y = 0))

def Two (w : Int) (r : Rule) : Prop := ∀ i,
  r.ca.step (plainWide w i) = trail w (i + 1) ∧ r.ca.step (trail w i) = plainWide w (i + 1)

theorem thin (r : Rule) : ¬ CarriesWide 2 r ∧ ¬ Two 2 r := by
  constructor
  · intro h
    have a := congrFun (congrFun (h 0) 0) (-1)
    rw [r.step_eq] at a
    simp [plainWide, Rule.next, cls] at a
    have b : r.surv 1 = false := congrFun (congrFun (h 0) 1) 0
    simp [a] at b
  · intro h
    have a : r.born 4 = false := congrFun (congrFun (h 0).1 0) 0
    have b := congrFun (congrFun (h 0).1 1) (-1)
    rw [r.step_eq] at b
    simp [plainWide, trail, Rule.next, cls] at b
    simp [a] at b

set_option maxHeartbeats 2500000 in
theorem all_widths (w : Int) (hw : 3 ≤ w) (r : Rule) : Two w r ↔ CarriesTwoPhase r := by
  by_cases e : w = 3
  · subst w; rfl
  have wide : 4 ≤ w := by omega
  rw [carriesTwoPhase_iff]
  constructor
  · intro h
    have g (x y : Int) := congrFun (congrFun (h 0).1 x) y
    have v1 := g 0 0
    have v2 := g 1 (-1)
    have v3 := g 1 0
    have v4 := g 0 (-1)
    have v5 := g 5 (-1)
    have v6 := g 5 0
    have v7 := g 5 (-5)
    have v8 := g 5 (-2)
    have v9 := congrFun (congrFun (h 0).2 (-1)) (-1)
    rw [r.step_eq] at v1 v2 v3 v4 v5 v6 v7 v8 v9
    unfold plainWide trail at v1 v2 v3 v4 v5 v6 v7 v8 v9
    simp (discharger := omega) only [decide_eq_true, decide_eq_false] at v1 v2 v3 v4 v5 v6 v7 v8 v9
    simp (discharger := omega) [Rule.next, cls] at v1 v2 v3 v4 v5 v6 v7 v8 v9
    exact ⟨v7, v8, v2, v1, v4, v3, v9, v5, v6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ i
    have a1 : i + 2 - 1 = i + 1 := by omega
    have a2 : i + 2 = i + 1 + 1 := by omega
    have a3 : ¬ i - 2 + 1 = i := by omega
    have a4 : i - 2 + 1 = i - 1 := by omega
    constructor <;> funext x y <;> rw [r.step_eq] <;> unfold plainWide trail <;>
      rcases wideRows w y wide with hy | rfl | rfl | rfl | rfl | hy | rfl | rfl | hy <;>
      rcases cols x i with hx | rfl | rfl | rfl | rfl | rfl | rfl | hx <;>
        simp (discharger := omega) only [decide_eq_true, decide_eq_false] <;> simp [Rule.next, cls, *]

/-- It suffices to test the plain signal at width four and the two-phase
signal at width three. Widening the plain wire from three to four drops
the condition on survival with two opposite live neighbours (S2o). -/
theorem carries_iff (r : Rule) :
    (∃ w, 2 ≤ w ∧ (CarriesWide w r ∨ Two w r)) ↔
      CarriesWide 4 r ∨ CarriesTwoPhase r := by
  constructor
  · rintro ⟨w, hw, signal⟩
    by_cases two : w = 2
    · subst w
      exact (signal.elim (thin r).1 (thin r).2).elim
    rw [all_widths w (by omega)] at signal
    refine signal.imp_left fun plain => (carriesWide_iff 4 (by decide) r).2 ?_
    by_cases three : w = 3
    · subst w
      obtain ⟨b0, b1, b3, b4, s1, s2a, _, s3, s4⟩ := (carriesBanks_iff r).1 plain
      exact ⟨b0, b1, b3, b4, s1, s2a, s3, s4⟩
    · exact (carriesWide_iff w (by omega) r).1 plain
  · rintro (plain | phase)
    · exact ⟨4, by decide, Or.inl plain⟩
    · exact ⟨3, by decide, Or.inr phase⟩

/-- **Lemma 4.** Exactly these 24 rules carry one of the two signals
on some wire at least two cells wide. -/
theorem signal_rules (n : Nat) (hn : n < 4096) :
    (∃ w, 2 ≤ w ∧ (CarriesWide w (Rule.ofNat n) ∨ Two w (Rule.ofNat n))) ↔
      n ∈ [3248, 3252, 3256, 3260, 3312, 3316, 3320, 3324,
           3760, 3764, 3768, 3772, 3824, 3828, 3832, 3836,
           3728, 3732, 3736, 3740, 3792, 3796, 3800, 3804] := by
  rw [carries_iff, wide_signal_rules 4 (by decide) n hn, two_phase_rules n hn,
    ← List.mem_append]
  rfl

#print axioms thin
#print axioms all_widths
#print axioms signal_rules
end CA.Widths
