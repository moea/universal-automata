import GateAssembly

/-! The computer and the marker use the same watched coordinates. Translate
only the marker when forming the physical scene. At even times the exceptional
sites are live, and one tick later they are dark. -/
namespace CA.MarkerGeometry
open Gate

def Strip (B x y : Int) : Prop :=
  (-B ≤ x + y ∧ x + y ≤ B) ∨ (-B ≤ x - y ∧ x - y ≤ B)

def Outer (B e x y : Int) : Prop :=
  Strip B x y ∧ (y < -B ∨ B < y → (x + y) % 2 = e)

def Small (x y : Int) : Prop := -10 ≤ x ∧ x ≤ 10 ∧ -10 ≤ y ∧ y ≤ 10

def Overlay (L : Int) (C M : Scene) := Assembly.join C (shift (3*L) 0 M)

def Match (L : Int) (c : Scene) (x y : Int) : Prop :=
  c x y = true ∧ c (x+L) y = false ∧ c (x+2*L) y = false ∧ c (x+3*L) y = true

private theorem live {L x y : Int} {C M : Scene} :
    Overlay L C M x y = true ↔ C x y = true ∨ M (x-3*L) y = true := by
  simp only [Overlay, Assembly.join, shift, Int.sub_zero, Bool.or_eq_true]

/-- Allow the marker one more cell for the intervening tick. The two
propositions record which part of the scene supplied the exceptional site. -/
private def Hit (B L e x y : Int) (p q : Prop) : Prop :=
  (p ∧ Outer B e x y) ∨
  (q ∧ -11 ≤ x-3*L ∧ x-3*L ≤ 11 ∧ -11 ≤ y ∧ y ≤ 11)

/-- Far from the central row parity excludes either odd spacing. Near
that row the only possible pair bridges the two regions at distance 3L. -/
private theorem locate {B L e x y d : Int} {p q u v : Prop}
    (big : 20 ≤ B) (gap : 5*B < L) (oddL : L%2 = 1) (hd : d = L ∨ d = 3*L)
    (a : Hit B L e x y p q) (b : Hit B L e (x+d) y u v) :
    d = 3*L ∧ p ∧ v := by
  rcases a with ⟨c, s, t⟩ | ⟨_, _, _, _, _⟩ <;>
    rcases b with ⟨_, s', t'⟩ | ⟨m, _, _, _, _⟩
  · have lo : -B ≤ y := by omega
    have hi : y ≤ B := by omega
    unfold Strip at s s'
    omega
  · unfold Strip at s
    exact ⟨by omega, c, m⟩
  · unfold Strip at s'
    omega
  · omega

/-- B0 and S0 force a live neighbour of every dark output, regardless
of the centre bit. Its coordinate sum has the opposite parity. -/
private theorem neighbour {r : Nat} (hr : r ∈ [453,461]) {c : Scene} {x y : Int}
    (dark : run r 1 c x y = false) :
    ∃ i j, c i j = true ∧ Close 1 (x,y) (i,j) ∧ (i+j)%2 ≠ (x+y)%2 := by
  by_cases n : c x (y-1) = true
  · exact ⟨x,y-1,n,by simp only [Close]; omega,by omega⟩
  by_cases e : c (x+1) y = true
  · exact ⟨x+1,y,e,by simp only [Close]; omega,by omega⟩
  by_cases s : c x (y+1) = true
  · exact ⟨x,y+1,s,by simp only [Close]; omega,by omega⟩
  by_cases w : c (x-1) y = true
  · exact ⟨x-1,y,w,by simp only [Close]; omega,by omega⟩
  simp only [run, iter, Rule.step_eq, Bool.eq_false_iff.mpr n, Bool.eq_false_iff.mpr e,
    Bool.eq_false_iff.mpr s, Bool.eq_false_iff.mpr w] at dark
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> cases h : c x y <;> rw [h] at dark <;> contradiction

variable {r : Nat} (hr : r ∈ [453,461]) {B L : Int}
    (big : 20 ≤ B) (gap : 10*B < L) (oddL : L%2 = 1)
    (C M : Scene) (hc : ∀ x y, C x y = true → Outer B 0 x y)
    (hm : ∀ x y, M x y = true → Small x y)
include hr big gap oddL hc hm

/-- Separation by more than four cells lets each component evolve
independently for the next two ticks. -/
theorem two : run r 2 (Overlay L C M) = Overlay L (run r 2 C) (run r 2 M) := by
  have sep : Assembly.SeparateAt (2+2) C (shift (3*L) 0 M) := by
    intro x y h u v k near
    have s := (hc x y h).1
    have m := hm (u-3*L) (v-0) k
    simp only [Strip, Small, Close] at s m near
    omega
  unfold Overlay
  rw [Assembly.two 2 _ (light2 r) (Assembly.diagonal_blank r hr) _ _ sep, run_shift]

-- The even test is purely geometric. Keep the host argument common to all three lemmas.
set_option linter.unusedSectionVars false in
theorem even (x y : Int) : Match L (Overlay L C M) x y ↔ C x y = true ∧ M x y = true := by
  have hit (i : Int) (h : Overlay L C M i y = true) :
      Hit B L 0 i y (C i y = true) (M (i-3*L) y = true) := by
    rcases live.mp h with c | m
    · exact .inl ⟨c, hc i y c⟩
    · have b := hm _ _ m
      unfold Small at b
      exact .inr ⟨m, by omega⟩
  have clear (i : Int) (h : Overlay L C M i y = true) (k : Overlay L C M (i+L) y = true) :
      False := by
    have := (locate big (by omega) oddL (.inl rfl) (hit _ h) (hit _ k)).1
    omega
  constructor
  · rintro ⟨a, _, _, b⟩
    simpa only [Int.add_sub_cancel] using
      (locate big (by omega) oddL (.inr rfl) (hit _ a) (hit _ b)).2
  · rintro ⟨c, m⟩
    have a : Overlay L C M x y = true := live.mpr (.inl c)
    have b : Overlay L C M (x+3*L) y = true := live.mpr (.inr (by rwa [Int.add_sub_cancel]))
    refine ⟨a, Bool.eq_false_iff.mpr (clear x a), Bool.eq_false_iff.mpr ?_, b⟩
    intro h
    exact clear _ h (by rwa [show x+2*L+L = x+3*L by omega])

theorem odd (x y : Int) : ¬Match L (run r 1 (Overlay L C M)) x y := by
  have hit (i : Int) (h : run r 1 (Overlay L C M) i y = false) :
      Hit (B+1) L 1 i y True True := by
    obtain ⟨u, v, lit, near, parity⟩ := neighbour hr h
    simp only [Close] at near
    rcases live.mp lit with c | m
    · obtain ⟨s, p⟩ := hc _ _ c
      refine .inl ⟨trivial, ?_, ?_⟩
      · unfold Strip at s ⊢
        omega
      · intro far
        have := p (by omega)
        omega
    · have b := hm _ _ m
      unfold Small at b
      exact .inr ⟨trivial, by omega⟩
  rintro ⟨_, a, b, _⟩
  rw [show x+2*L = x+L+L by omega] at b
  have := (locate (B := B+1) (by omega) (by omega) oddL (.inl rfl) (hit _ a) (hit _ b)).1
  omega

#print axioms two
#print axioms even
#print axioms odd
end CA.MarkerGeometry
