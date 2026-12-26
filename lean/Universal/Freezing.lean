/-
Proposition 2 of the paper: a rule without births is not intrinsically universal, and neither is its exchange.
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

theorem leaves_block (x z W : Int) (hW : 0 < W) (hz : z ≠ 0) : (x + W * z) / W ≠ x / W := by
  rw [Int.add_mul_ediv_left _ _ (by omega)]; omega

/-- **A rule without births does not simulate the switching automaton**, whatever the blocks and the shift. -/
theorem no_births_no_switching {r : Rule} (h : ∀ k, r.born k = false) : ¬ SimulatesShifted r.ca switching := by
  rintro ⟨W, H, z, w, G, φ, hW, hH, inj, sim⟩
  -- a cell that is live after the round was live before it
  have le : ∀ (c : Config (Fin 2)) x y, encRect W H φ (switching.step c) x y = true → encRect W H φ c (x + z) (y + w) = true := by
    intro c x y e; rw [← sim] at e; exact live_before h G _ _ _ e
  let u : Fin 2 → Config (Fin 2) := fun a _ _ => a
  have su : ∀ a, switching.step (u a) = u (1 - a) := by intro a; funext x y; exact switching_step _ _ _
  have flip : ∀ a : Fin 2, 1 - (1 - a) = a := by decide
  have le1 : ∀ a x y, encRect W H φ (u (1 - a)) x y = true → encRect W H φ (u a) (x + z) (y + w) = true := by
    intro a x y e; apply le; rw [su]; exact e
  have le2 : ∀ a x y, encRect W H φ (u a) x y = true → encRect W H φ (u a) (x + 2 * z) (y + 2 * w) = true := by
    intro a x y e
    have e1 := le1 (1 - a) x y (by rw [flip]; exact e)
    have e2 := le1 a _ _ e1
    rwa [show x + z + z = x + 2 * z by omega, show y + w + w = y + 2 * w by omega] at e2
  have leN : ∀ (n : Nat) a x y, encRect W H φ (u a) x y = true → encRect W H φ (u a) (x + n * (2 * z)) (y + n * (2 * w)) = true := by
    intro n; induction n with
    | zero => intro a x y e; simpa using e
    | succ n ih =>
      intro a x y e
      have := ih a _ _ (le2 a x y e)
      rwa [show x + 2 * z + (n : Int) * (2 * z) = x + ((n + 1 : Nat) : Int) * (2 * z) by rw [Int.natCast_add, Int.add_mul]; omega,
        show y + 2 * w + (n : Int) * (2 * w) = y + ((n + 1 : Nat) : Int) * (2 * w) by rw [Int.natCast_add, Int.add_mul]; omega] at this
  -- in a uniform configuration nothing is lost, because the shifts come back to the same place of a block
  have back : ∀ a x y, encRect W H φ (u a) (x + z) (y + w) = true → encRect W H φ (u (1 - a)) x y = true := by
    intro a x y e
    obtain ⟨m, hm⟩ : ∃ m : Nat, (m : Int) + 1 = W * H :=
      ⟨(W * H - 1).toNat, by have := Int.mul_pos hW hH; omega⟩
    have e1 := leN m a _ _ e
    have e2 := le1 (1 - a) _ _ (by rw [flip]; exact e1)
    have px : x + z + (m : Int) * (2 * z) + z = x + W * (H * (2 * z)) := by
      have : ((m : Int) + 1) * (2 * z) = W * (H * (2 * z)) := by rw [hm, Int.mul_assoc]
      rw [Int.add_mul] at this; omega
    have py : y + w + (m : Int) * (2 * w) + w = y + H * (W * (2 * w)) := by
      have : ((m : Int) + 1) * (2 * w) = H * (W * (2 * w)) := by rw [hm, Int.mul_comm W H, Int.mul_assoc]
      rw [Int.add_mul] at this; omega
    rw [px, py] at e2
    simpa [encRect, u, Int.add_mul_emod_self_left] using e2
  have same : ∀ a x y, φ (1 - a) (x % W) (y % H) = φ a ((x + z) % W) ((y + w) % H) := by
    intro a x y
    have p := le1 a x y; have q := back a x y
    simp only [encRect, u] at p q
    cases k : φ (1 - a) (x % W) (y % H) <;> cases l : φ a ((x + z) % W) ((y + w) % H) <;> simp_all
  -- the two patterns agree at a place from which the shift leads into another block
  let Q : Int → Int → Prop := fun x y => φ 0 (x % W) (y % H) = φ 1 (x % W) (y % H)
  have cross : ∀ x y, ¬ ((x + z) / W = x / W ∧ (y + w) / H = y / H) → Q x y := by
    intro x y ne
    have mono : ∀ a b : Fin 2, φ a (x % W) (y % H) = true → φ b ((x + z) % W) ((y + w) % H) = true := by
      intro a b e
      let c : Config (Fin 2) := fun i j => if i = x / W ∧ j = y / H then 1 - a else b
      have c1 : c (x / W) (y / H) = 1 - a := ite_eq_left ⟨rfl, rfl⟩
      have c2 : c ((x + z) / W) ((y + w) / H) = b := ite_eq_right ne
      have := le c x y (by show φ (switching.step c (x / W) (y / H)) (x % W) (y % H) = true; rw [switching_step, c1, flip]; exact e)
      have t : φ (c ((x + z) / W) ((y + w) / H)) ((x + z) % W) ((y + w) % H) = true := this
      rwa [c2] at t
    have m1 := mono 0 0; have m2 := mono 1 1
    have s1 := same 0 x y; have s2 := same 1 x y
    have d1 : (1 : Fin 2) - 0 = 1 := by decide
    have d2 : (1 : Fin 2) - 1 = 0 := by decide
    rw [d1] at s1; rw [d2] at s2
    rw [← s1] at m1; rw [← s2] at m2
    exact Bool.eq_iff_iff.2 ⟨m1, m2⟩
  have back1 : ∀ x y, Q (x + z) (y + w) → Q x y := by
    intro x y e
    have s1 := same 0 x y; have s2 := same 1 x y
    have d1 : (1 : Fin 2) - 0 = 1 := by decide
    have d2 : (1 : Fin 2) - 1 = 0 := by decide
    rw [d1] at s1; rw [d2] at s2
    show φ 0 (x % W) (y % H) = φ 1 (x % W) (y % H)
    rw [s1, s2]; exact Eq.symm e
  have chain : ∀ (n : Nat) x y, ¬ ((x + n * z) / W = x / W ∧ (y + n * w) / H = y / H) → Q x y := by
    intro n; induction n with
    | zero => intro x y ne; exact absurd ⟨by simp, by simp⟩ ne
    | succ n ih =>
      intro x y ne
      by_cases c : (x + z) / W = x / W ∧ (y + w) / H = y / H
      · apply back1; apply ih
        rw [c.1, c.2, show x + z + (n : Int) * z = x + ((n + 1 : Nat) : Int) * z by rw [Int.natCast_add, Int.add_mul]; omega,
          show y + w + (n : Int) * w = y + ((n + 1 : Nat) : Int) * w by rw [Int.natCast_add, Int.add_mul]; omega]
        exact ne
      · exact cross x y c
  have all : ∀ x y, Q x y := by
    intro x y
    by_cases hz : z = 0
    · by_cases hw : w = 0
      · have s := same 0 x y
        rw [hz, hw, Int.add_zero, Int.add_zero] at s
        exact s.symm
      · apply chain H.toNat; intro e
        rw [Int.toNat_of_nonneg (by omega)] at e
        exact leaves_block y w H hH hw e.2
    · apply chain W.toNat; intro e
      rw [Int.toNat_of_nonneg (by omega)] at e
      exact leaves_block x z W hW hz e.1
  have eq : (0 : Fin 2) = 1 := by
    apply inj; intro i j i0 i1 j0 j1
    have := all i j
    simpa only [Q, Int.emod_eq_of_lt i0 i1, Int.emod_eq_of_lt j0 j1] using this
  exact absurd eq (by decide)

/-- **Proposition 2.** The four rules without births, and their exchanges, do not simulate the switching automaton, even with rectangular blocks and a shift. -/
theorem proposition_2 : ∀ n ∈ [3200, 3264, 3712, 3776],
    ¬ SimulatesShifted (Rule.ofNat n).ca switching ∧ ¬ SimulatesShifted (Rule.ofNat n).exch.ca switching := by
  intro n hn
  have h : ¬ SimulatesShifted (Rule.ofNat n).ca switching := by
    apply no_births_no_switching
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  exact ⟨h, fun e => h (by have := e.exch; rwa [Rule.exch_exch] at this)⟩

/-- So they are not intrinsically universal, in particular not in the sense of Definition 1. -/
theorem proposition_2_definition_1 : ∀ n ∈ [3200, 3264, 3712, 3776],
    ¬ IntrinsicallyUniversal (Rule.ofNat n).ca ∧ ¬ IntrinsicallyUniversal (Rule.ofNat n).exch.ca :=
  fun n hn => ⟨fun u => (proposition_2 n hn).1 (u 2 switching).shifted, fun u => (proposition_2 n hn).2 (u 2 switching).shifted⟩

#print axioms proposition_2
#print axioms proposition_2_definition_1
end CA
