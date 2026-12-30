/-
Proposition 5 of the pattern occurrence paper. A rule without births and its exchange both fail intrinsic universality.
Each cell changes at most once, so the rule cannot simulate the automaton whose cells switch between two states at every step.
This holds for Definition 1 and also for the wider notion with rectangular blocks and a shift.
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

/-- the configuration obtained from c by replacing every cell by its pattern, a rectangle of W × H cells -/
def encRect {S T : Type} (W H : Int) (φ : T → Int → Int → S) (c : Config T) : Config S :=
  fun x y => φ (c (x / W) (y / H)) (x % W) (y % H)

/-- Simulation in the usual, wider sense: the blocks may be rectangles, and the picture may have moved by (z, w) after G steps.
G = 0 is not excluded; this only makes the negative results below stronger. -/
def SimulatesShifted {S T : Type} (A : Automaton S) (B : Automaton T) : Prop :=
  ∃ (W H z w : Int) (G : Nat) (φ : T → Int → Int → S), 0 < W ∧ 0 < H ∧
    (∀ s t, (∀ i j, 0 ≤ i → i < W → 0 ≤ j → j < H → φ s i j = φ t i j) → s = t) ∧
    ∀ (c : Config T) (x y : Int), iter A.step G (encRect W H φ c) (x + z) (y + w) = encRect W H φ (B.step c) x y

/-- Definition 1 is the special case of squares that do not move. -/
theorem Simulates.shifted {S T : Type} {A : Automaton S} {B : Automaton T} (h : Simulates A B) : SimulatesShifted A B := by
  obtain ⟨W, G, φ, hW, _, inj, sim⟩ := h
  refine ⟨W, W, 0, 0, G, φ, hW, hW, fun s t e => inj s t e, fun c x y => ?_⟩
  rw [Int.add_zero, Int.add_zero]
  exact congrFun (congrFun (sim c) x) y

theorem SimulatesShifted.exch {T : Type} {r : Rule} {B : Automaton T} (h : SimulatesShifted r.ca B) : SimulatesShifted r.exch.ca B := by
  obtain ⟨W, H, z, w, G, φ, hW, hH, inj, sim⟩ := h
  refine ⟨W, H, z, w, G, fun t i j => !φ t i j, hW, hH, ?_, ?_⟩
  · intro s t h; apply inj; intro i j a b c d
    have := h i j a b c d; simpa using this
  · intro c x y
    have e : ∀ c, encRect W H (fun t i j => !φ t i j) c = neg (encRect W H φ c) := fun _ => rfl
    rw [e, e, r.iter_exch]
    exact congrArg (fun b => !b) (sim c x y)

theorem switching_step (c : Config (Fin 2)) (x y : Int) : switching.step c x y = 1 - c x y := by
  simp [switching, Automaton.step]

/-- **A rule without births does not simulate the switching automaton**, whatever the blocks and the shift. -/
theorem no_births_no_switching {r : Rule} (h : ∀ k, r.born k = false) : ¬ SimulatesShifted r.ca switching := by
  rintro ⟨W, H, z, w, G, φ, hW, hH, inj, sim⟩
  -- a cell that is live after the round was live before it
  have le : ∀ (c : Config (Fin 2)) x y, encRect W H φ (switching.step c) x y = true → encRect W H φ c (x + z) (y + w) = true := by
    intro c x y e; rw [← sim] at e; exact live_before h G _ _ _ e
  -- After any even number of rounds the simulated configuration is unchanged.
  have flip : ∀ a : Fin 2, 1 - (1 - a) = a := by decide
  have twice (c : Config (Fin 2)) : switching.step (switching.step c) = c := by
    funext x y
    rw [switching_step, switching_step, flip]
  have even (c : Config (Fin 2)) (x y : Int) (e : encRect W H φ c x y = true) (n : Nat) :
      encRect W H φ c (x + n * (2 * z)) (y + n * (2 * w)) = true := by
    induction n with
    | zero => simpa using e
    | succ n ih =>
      rw [← twice c] at ih
      have t := le c _ _ (le (switching.step c) _ _ ih)
      simpa only [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.two_mul, ← Int.add_assoc] using t
  apply (show (0 : Fin 2) ≠ 1 by decide)
  apply inj
  intro i j i0 i1 j0 j1
  have mono (a : Fin 2) (e : φ a i j = true) : φ (1 - a) i j = true := by
    have ix := Int.ediv_eq_zero_of_lt i0 i1
    have iy := Int.ediv_eq_zero_of_lt j0 j1
    have mx := Int.emod_eq_of_lt i0 i1
    have my := Int.emod_eq_of_lt j0 j1
    by_cases hz : z = 0 ∧ w = 0
    · have t := le (fun _ _ => 1 - a) i j
      simpa [encRect, switching_step, hz.1, hz.2, mx, my, flip, e] using t
    -- After 2WH rounds we reach the same position in a different block.
    let c : Config (Fin 2) := fun x y => if x = 0 ∧ y = 0 then a else 1 - a
    have t := even c i j (by simp [encRect, c, ix, iy, mx, my, e]) (W * H).toNat
    have hW' : W ≠ 0 := by omega
    have hH' : H ≠ 0 := by omega
    rw [Int.toNat_of_nonneg (Int.le_of_lt (Int.mul_pos hW hH)), Int.mul_assoc W H,
        Int.mul_comm W H, Int.mul_assoc H W] at t
    simpa [encRect, c, Int.add_mul_ediv_left _ _ hW', Int.add_mul_ediv_left _ _ hH',
      Int.add_mul_emod_self_left, ix, iy, mx, my, Int.mul_eq_zero, hW', hH', hz] using t
  exact Bool.eq_iff_iff.2 ⟨mono 0, mono 1⟩

/-- The four rules without births, and their exchanges, do not simulate the switching automaton, even with rectangular blocks and a shift. -/
theorem freezing_no_shifted_switching : ∀ n ∈ [3200, 3264, 3712, 3776],
    ¬ SimulatesShifted (Rule.ofNat n).ca switching ∧ ¬ SimulatesShifted (Rule.ofNat n).exch.ca switching := by
  intro n hn
  have h : ¬ SimulatesShifted (Rule.ofNat n).ca switching := by
    apply no_births_no_switching
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  exact ⟨h, fun e => h (by have := e.exch; rwa [Rule.exch_exch] at this)⟩

/-- So they are not intrinsically universal, in particular not in the sense of Definition 1. -/
theorem freezing_not_intrinsically_universal : ∀ n ∈ [3200, 3264, 3712, 3776],
    ¬ IntrinsicallyUniversal (Rule.ofNat n).ca ∧ ¬ IntrinsicallyUniversal (Rule.ofNat n).exch.ca :=
  fun n hn => ⟨fun u => (freezing_no_shifted_switching n hn).1 (u 2 switching).shifted, fun u => (freezing_no_shifted_switching n hn).2 (u 2 switching).shifted⟩

-- Compatibility with the older proposition-number names.
theorem proposition_2 : ∀ n ∈ [3200, 3264, 3712, 3776],
    ¬ SimulatesShifted (Rule.ofNat n).ca switching ∧ ¬ SimulatesShifted (Rule.ofNat n).exch.ca switching :=
  freezing_no_shifted_switching
theorem proposition_2_definition_1 : ∀ n ∈ [3200, 3264, 3712, 3776],
    ¬ IntrinsicallyUniversal (Rule.ofNat n).ca ∧ ¬ IntrinsicallyUniversal (Rule.ofNat n).exch.ca :=
  freezing_not_intrinsically_universal

#print axioms freezing_no_shifted_switching
#print axioms freezing_not_intrinsically_universal
end CA
