/-
Proposition 2 of the paper: a rule without births is not intrinsically universal.
Each cell changes at most once, so the rule cannot simulate the automaton whose cells switch between two states at every step.
-/
import Universal.Bend
namespace CA

/-- every cell switches between two states, whatever its neighbours do -/
def switching : Automaton (Fin 2) := ⟨[(0, 0)], fun v => 1 - v ⟨0, by decide⟩⟩

theorem live_before {r : Rule} (h : ∀ k, r.born k = false) (n : Nat) (c : Config Bool) (x y : Int) :
    iter r.ca.step n c x y = true → c x y = true := by
  induction n generalizing c with
  | zero => exact id
  | succ n ih =>
    intro e
    have e := ih (r.ca.step c) e
    rw [Rule.step_eq] at e
    cases k : c x y with
    | true => rfl
    | false => simp [Rule.next, k, h] at e

theorem no_births_not_universal {r : Rule} (h : ∀ k, r.born k = false) : ¬ IntrinsicallyUniversal r.ca := by
  intro u
  obtain ⟨W, G, φ, _, _, inj, sim⟩ := u 2 switching
  have s0 : iter r.ca.step G (enc W φ fun _ _ => 0) = enc W φ fun _ _ => 1 := sim fun _ _ => 0
  have s1 : iter r.ca.step G (enc W φ fun _ _ => 1) = enc W φ fun _ _ => 0 := sim fun _ _ => 1
  have eq : (0 : Fin 2) = 1 := by
    apply inj
    intro i j i0 i1 j0 j1
    have a := live_before h G (enc W φ fun _ _ => 0) i j
    have b := live_before h G (enc W φ fun _ _ => 1) i j
    rw [s0] at a; rw [s1] at b
    simp only [enc, Int.emod_eq_of_lt i0 i1, Int.emod_eq_of_lt j0 j1] at a b
    cases p : φ 0 i j <;> cases q : φ 1 i j <;> simp_all
  exact absurd eq (by decide)

/-- **Proposition 2.** -/
theorem proposition_2 : ∀ n ∈ [3200, 3264, 3712, 3776], ¬ IntrinsicallyUniversal (Rule.ofNat n).ca := by
  intro n hn
  apply no_births_not_universal
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> decide

#print axioms proposition_2
end CA
