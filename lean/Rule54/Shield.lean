import Direct110

/-! A 21-row Rule 110 strip protected against arbitrary cells
outside its two horizontal edges. The strip is infinite in x. -/
namespace CA.Direct110.Shield

def panel : Tile := ⟨21,734224,1258297,734208,1258257⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem works : good panel 1121 := by decide +kernel

def Agree (c d : Config Bool) : Prop :=
  ∀ x y : Int, -6 ≤ y → y ≤ 14 → c x y = d x y

def Guard (c : Config Bool) : Prop := ∀ x,
  c x (-6) = false ∧ c x (-5) = true ∧ c x 13 = true ∧ c x 14 = false

abbrev F := (Rule.ofNat 1121).ca.step

private theorem edges (a : Row) : Guard (layout panel a) := by
  have check : ∀ b j : Bool, pix panel b j (-6) = false ∧ pix panel b j (-5) = true ∧
      pix panel b j 13 = true ∧ pix panel b j 14 = false := by decide +kernel
  exact fun x => check _ _

private theorem middle (a : Row) : Guard (F (layout panel a)) := by
  have check : ∀ b c j : Bool, half panel 1121 b c j (-6) = false ∧
      half panel 1121 b c j (-5) = true ∧ half panel 1121 b c j 13 = true ∧
      half panel 1121 b c j 14 = false := by decide +kernel
  intro u
  obtain ⟨x,h|h⟩ : ∃ x : Int, u=2*x ∨ u=2*x+1 := ⟨u/2,by omega⟩
  · simp only [h,F,odd_left]
    exact check _ _ _
  · simp only [h,F,odd_right]
    exact check _ _ _

/-- At either boundary, the exterior bit can change the neighbor count
only between one and two. Neither is a birth in rule 1121. -/
theorem shield {c e : Config Bool} (h : Agree c e) (g : Guard e) : Agree (F c) (F e) := by
  intro x y lo hi
  unfold F
  rw [Rule.step_eq, Rule.step_eq,h x y lo hi,h (x+1) y lo hi,h (x-1) y lo hi]
  by_cases a : y = -6
  · rw [h x (y+1) (by omega) (by omega),a]
    rw [(g x).1,(g (x+1)).1,(g (x-1)).1]
    change (Rule.ofNat 1121).next false (c x (-7)) false (e x (-5)) false =
      (Rule.ofNat 1121).next false (e x (-7)) false (e x (-5)) false
    rw [(g x).2.1]
    cases c x (-7) <;> cases e x (-7) <;> rfl
  rw [h x (y-1) (by omega) (by omega)]
  by_cases b : y = 14
  · rw [b,(g x).2.2.2,(g (x+1)).2.2.2,(g (x-1)).2.2.2]
    change (Rule.ofNat 1121).next false (e x 13) false (c x 15) false =
      (Rule.ofNat 1121).next false (e x 13) false (e x 15) false
    rw [(g x).2.2.1]
    cases c x 15 <;> cases e x 15 <;> rfl
  rw [h x (y+1) (by omega) (by omega)]

theorem pair {c : Config Bool} {a : Row} (h : Agree c (layout panel a)) :
    Agree (iter F 2 c) (layout panel (rule110 a)) := by
  rw [←two works]
  exact shield (shield h (edges a)) (middle a)

theorem orbit {c : Config Bool} {a : Row} (h : Agree c (layout panel a)) (t : Nat) :
    Agree (iter F (2*t) c) (layout panel (iter rule110 t a)) := by
  induction t generalizing c a with
  | zero => exact h
  | succ t ih =>
    rw [Nat.mul_succ,Nat.add_comm,iter_add]
    exact ih (pair h)

theorem sample {c : Config Bool} {a : Row} (h : Agree c (layout panel a))
    (t : Nat) (i : Int) :
    iter (Rule.ofNat 1121).ca.step (2*t) c (2*i) 4 = !(iter rule110 t a i) := by
  rw [orbit h t (2*i) 4 (by decide) (by decide),left]
  exact works.2.1 _

end CA.Direct110.Shield
