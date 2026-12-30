import Universal.Basic

/-! Composition multiplies block sides and simulation times (Sections 2 and 6).
-/
namespace CA

theorem ediv_block (x a b : Int) (ha : 0 < a) (hb : 0 < b) : x / (a * b) = x / a / b := by
  have iff (k : Int) : k ≤ x / (a * b) ↔ k ≤ x / a / b := by
    rw [Int.le_ediv_iff_mul_le (Int.mul_pos ha hb), Int.le_ediv_iff_mul_le hb,
        Int.le_ediv_iff_mul_le ha, Int.mul_comm a b, Int.mul_assoc]
  exact Int.le_antisymm ((iff _).mp (Int.le_refl _)) ((iff _).mpr (Int.le_refl _))

theorem emod_block (x a b : Int) : x % (a * b) % a = x % a :=
  Int.emod_emod_of_dvd x (Int.dvd_mul_right a b)

theorem emod_ediv_block (x a b : Int) (ha : 0 < a) (hb : 0 < b) : x % (a * b) / a = x / a % b := by
  have h1 : x % (a * b) = x + a * (-(b * (x / a / b))) := by
    rw [Int.emod_def, ediv_block x a b ha hb, Int.mul_neg, ← Int.mul_assoc]; rfl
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

theorem locateBlock {a b u v : Int} (ha : 0 < a) (hu : 0 ≤ u) (hu' : u < b)
    (hv : 0 ≤ v) (hv' : v < a) :
    0 ≤ v + a*u ∧ v + a*u < a*b ∧ (v + a*u) / a = u ∧ (v + a*u) % a = v := by
  have lo := Int.mul_nonneg (Int.le_of_lt ha) hu
  have hi : a * (u+1) ≤ a * b := Int.mul_le_mul_of_nonneg_left hu' (Int.le_of_lt ha)
  rw [Int.mul_add,Int.mul_one] at hi
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt ha), Int.ediv_eq_zero_of_lt hv hv',Int.zero_add]
  · rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt hv hv']

/-- The composite block code is available independently of the dynamics. -/
def composeBlock {S T U : Type} (a : Int) (f : T → Config S) (g : U → Config T) : U → Config S :=
  fun u i j => f (g u (i / a) (j / a)) (i % a) (j % a)

theorem enc_comp {S T U : Type} {a b : Int} (ha : 0 < a) (hb : 0 < b)
    (f : T → Config S) (g : U → Config T) (c : Config U) :
    enc (a * b) (composeBlock a f g) c = enc a f (enc b g c) := by
  funext x y
  simp only [enc, composeBlock, ediv_block _ _ _ ha hb, emod_block, emod_ediv_block _ _ _ ha hb]

theorem Runs.trans {S T U : Type} {A : Config S → Config S} {B : Config T → Config T} {C : Config U → Config U}
    {W₁ W₂ G₁ G₂} (h₁ : Runs A B W₁ G₁) (h₂ : Runs B C W₂ G₂) :
    Runs A C (W₁ * W₂) (G₁ * G₂) := by
  obtain ⟨φ₁, hW₁, hG₁, inj₁, sim₁⟩ := h₁
  obtain ⟨φ₂, hW₂, hG₂, inj₂, sim₂⟩ := h₂
  let φ := composeBlock W₁ φ₁ φ₂
  refine ⟨φ, Int.mul_pos hW₁ hW₂, Nat.mul_pos hG₁ hG₂, ?_, ?_⟩
  · intro s t h
    apply inj₂; intro i j hi hi' hj hj'
    apply inj₁; intro i' j' hk hk' hl hl'
    obtain ⟨p1, p2, p3, p4⟩ := locateBlock hW₁ hi hi' hk hk'
    obtain ⟨q1, q2, q3, q4⟩ := locateBlock hW₁ hj hj' hl hl'
    simpa only [φ, composeBlock, p3, p4, q3, q4] using h _ _ p1 p2 q1 q2
  · intro c
    rw [enc_comp hW₁ hW₂, iter_scaled sim₁, sim₂, enc_comp hW₁ hW₂]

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
