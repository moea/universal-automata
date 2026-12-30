import TheoremA
import Universal.Bend

/-! A two-column translation after each step separates the two simulation
conventions in Section 2.5, even with the same square blocks. -/
namespace CA

/-- Apply the rule and move the result two columns east. -/
def Rule.drifting (r : Rule) : Automaton Bool :=
  ⟨[(-2, 0), (-2, -1), (-1, 0), (-2, 1), (-3, 0)], r.ca.rule⟩

namespace Rule
variable (r : Rule)

theorem drifting_step (c : Config Bool) (x y : Int) :
    r.drifting.step c x y = r.ca.step c (x - 2) y := by
  rw [step_eq]
  change r.next (c (x + -2) (y + 0)) (c (x + -2) (y + -1)) (c (x + -1) (y + 0))
    (c (x + -2) (y + 1)) (c (x + -3) (y + 0)) = _
  simp only [Int.add_zero, Int.sub_eq_add_neg, Int.add_assoc]
  rfl

theorem drifting_iter (t : Nat) (c : Config Bool) (x y : Int) :
    iter r.drifting.step t c (x + 2 * t) y = iter r.ca.step t c x y := by
  induction t generalizing x y with
  | zero => simp [iter]
  | succ t ih =>
    rw [iter_add _ t 1, iter_add r.ca.step t 1]
    simp only [iter, drifting_step, step_eq, Int.natCast_succ,
      show x + 2 * (↑t + 1) - 2 = x + 2 * t by omega,
      show x + 2 * (t : Int) + 1 = x + 1 + 2 * t by omega,
      show x + 2 * (t : Int) - 1 = x - 1 + 2 * t by omega, ih]

/-- Each step extends agreement on a western half-plane by at least one column. -/
private theorem agree_west (t : Nat) {a b : Config Bool} {k : Int}
    (agree : ∀ x y, x < k → a x y = b x y) :
    ∀ x y, x < k + t → iter r.drifting.step t a x y = iter r.drifting.step t b x y := by
  induction t with
  | zero => simpa [iter] using agree
  | succ t ih =>
    intro x y hx
    rw [iter_add _ t 1, iter_add _ t 1]
    simp only [iter, drifting_step, step_eq]
    congr 1 <;> apply ih <;> omega

theorem drifting_no_identity : ¬ Sim r.drifting.step (id : Config (Fin 2) → Config (Fin 2)) := by
  rintro ⟨w, g, φ, hw, hg, inj, reset⟩
  let a : Config (Fin 2) := fun _ _ => 0
  let b : Config (Fin 2) := fun x y => if x = 0 ∧ y = 0 then 1 else 0
  have agree (k : Nat) : ∀ x y, x < (k : Int) → enc w φ a x y = enc w φ b x y := by
    induction k with
    | zero =>
      intro x y hx
      have neg : x / w < 0 := (Int.ediv_lt_iff_lt_mul hw).mpr (by simpa using hx)
      simp [enc, a, b, Int.ne_of_lt neg]
    | succ k ih =>
      intro x y hx
      have eq := r.agree_west g ih x y (by omega)
      rwa [reset, reset] at eq
  apply (show (0 : Fin 2) ≠ 1 by decide)
  apply inj
  intro i j hi1 hi2 hj1 hj2
  simpa [enc, a, b, Int.ediv_eq_zero_of_lt hi1 hi2, Int.ediv_eq_zero_of_lt hj1 hj2,
    Int.emod_eq_of_lt hi1 hi2, Int.emod_eq_of_lt hj1 hj2] using agree w.toNat i j (by omega)

end Rule

/-- A binary host is universal with positive times and square blocks when
translation is allowed, yet fails Definition 1. -/
theorem drift_separates :
    ∃ F : Automaton Bool,
      (∀ n (B : Automaton (Fin n)), ∃ (w : Int) (g : Nat) (φ : Fin n → Config Bool),
        0 < w ∧ 0 < g ∧ BlockInjective w φ ∧
        ∀ c x y, iter F.step g (enc w φ c) (x + 2 * g) y = enc w φ (B.step c) x y) ∧
      ¬ IntrinsicallyUniversal F := by
  let r := Rule.ofNat 3824
  refine ⟨r.drifting, ?_, ?_⟩
  · intro n B
    obtain ⟨w, g, φ, hw, hg, inj, reset⟩ := (thirteen_universal_classes 3824 (by decide)).1 n B
    refine ⟨w, g, φ, hw, hg, inj, fun c x y => ?_⟩
    rw [Rule.drifting_iter, reset]
  · intro h
    let identity : Automaton (Fin 2) := ⟨[(0, 0)], fun v => v ⟨0, by decide⟩⟩
    have step : identity.step = id := by funext c x y; simp [Automaton.step, identity]
    apply r.drifting_no_identity
    rw [← step]
    exact h 2 identity

#print axioms drift_separates
end CA
