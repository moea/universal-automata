import Universal.Basic

/-! Composition multiplies block sides and simulation times (Sections 2 and 7).
-/
namespace CA

theorem ediv_block (x a b : Int) (ha : 0 < a) : x / (a * b) = x / a / b := by
  have pos (c : Int) (hc : 0 < c) : x / (a * c) = x / a / c := by
    have iff (k : Int) : k ≤ x / (a * c) ↔ k ≤ x / a / c := by
      rw [Int.le_ediv_iff_mul_le (Int.mul_pos ha hc), Int.le_ediv_iff_mul_le hc,
          Int.le_ediv_iff_mul_le ha, Int.mul_comm a c, Int.mul_assoc]
    exact Int.le_antisymm ((iff _).mp (Int.le_refl _)) ((iff _).mpr (Int.le_refl _))
  by_cases h : 0 < b
  · exact pos b h
  by_cases hz : b = 0
  · simp [hz]
  have e := pos (-b) (by omega)
  rw [Int.mul_neg, Int.ediv_neg, Int.ediv_neg] at e
  omega

theorem emod_block (x a b : Int) : x % (a * b) % a = x % a :=
  Int.emod_emod_of_dvd x (Int.dvd_mul_right a b)

theorem emod_ediv_block (x a b : Int) (ha : 0 < a) : x % (a * b) / a = x / a % b := by
  have h1 : x % (a * b) = x + a * (-(b * (x / a / b))) := by
    rw [Int.emod_def, ediv_block x a b ha, Int.mul_neg, ← Int.mul_assoc]; rfl
  rw [h1, Int.add_mul_ediv_left _ _ (Int.ne_of_gt ha), Int.emod_def]; rfl

/-- A fixed-time simulation commutes with any number of rounds. -/
theorem iter_scaled {S T : Type} {F : S → S} {f : T → T} {g : Nat} {E : T → S}
    (step : ∀ c, iter F g (E c) = E (f c)) (n : Nat) (c : T) :
    iter F (g * n) (E c) = E (iter f n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, Nat.add_comm, iter_add, step, ih]; rfl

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
    rw [← henc, iter_scaled sim₁, sim₂, henc]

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
