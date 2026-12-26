/-
Evolutions computed separately, patch by patch, fit together to form the true evolution of the whole plane.
All conditions on the patches are local, so that they can be checked one patch, or one pair of neighbouring patches, at a time.
-/
import Universal.Bend
namespace CA

/-- A family of patches with their separate evolutions.
region: the cells of a patch.  core: the cells whose four neighbours are also in the patch, and where the patch's evolution obeys the rule.
live: a fixed set of cells outside of which nothing is ever live. -/
structure Patches (r : Rule) (I : Type) where
  region : I → Int → Int → Prop
  core : I → Int → Int → Prop
  live : Int → Int → Prop
  ev : I → Nat → Config Bool
  /-- a core cell and its four neighbours lie in the patch -/
  core_region : ∀ i x y, core i x y → region i x y ∧ region i x (y - 1) ∧ region i (x + 1) y ∧ region i x (y + 1) ∧ region i (x - 1) y
  /-- the patch obeys the rule in its core -/
  core_step : ∀ i t x y, core i x y → ev i (t + 1) x y = r.next (ev i t x y) (ev i t x (y - 1)) (ev i t (x + 1) y) (ev i t x (y + 1)) (ev i t (x - 1) y)
  /-- where patches overlap, they agree -/
  agree : ∀ i j t x y, region i x y → region j x y → ev i t x y = ev j t x y
  /-- live cells lie in the live set -/
  ev_live : ∀ i t x y, region i x y → ev i t x y = true → live x y
  /-- every cell of the live set is in the core of some patch -/
  live_core : ∀ x y, live x y → ∃ i, core i x y
  /-- a cell in no core has at most one neighbour in the live set -/
  wall : ∀ x y, (∀ i, ¬ core i x y) →
    ¬ (live x (y - 1) ∧ live (x + 1) y) ∧ ¬ (live x (y - 1) ∧ live x (y + 1)) ∧ ¬ (live x (y - 1) ∧ live (x - 1) y) ∧
    ¬ (live (x + 1) y ∧ live x (y + 1)) ∧ ¬ (live (x + 1) y ∧ live (x - 1) y) ∧ ¬ (live x (y + 1) ∧ live (x - 1) y)

open Classical in
/-- The patches put together: dead outside all of them. -/
noncomputable def Patches.whole {r : Rule} {I : Type} (p : Patches r I) (t : Nat) : Config Bool :=
  fun x y => if h : ∃ i, p.region i x y then p.ev (Classical.choose h) t x y else false

theorem Patches.whole_eq {r : Rule} {I : Type} (p : Patches r I) (i : I) (t : Nat) (x y : Int) (h : p.region i x y) : p.whole t x y = p.ev i t x y := by
  have e : ∃ i, p.region i x y := ⟨i, h⟩
  simp only [Patches.whole, e, dite_true]
  exact p.agree _ _ t x y (Classical.choose_spec e) h

theorem Patches.whole_live {r : Rule} {I : Type} (p : Patches r I) (t : Nat) (x y : Int) (h : p.whole t x y = true) : p.live x y := by
  by_cases e : ∃ i, p.region i x y
  · obtain ⟨i, hi⟩ := e
    rw [p.whole_eq i t x y hi] at h
    exact p.ev_live i t x y hi h
  · simp [Patches.whole, e] at h

theorem Patches.whole_dead {r : Rule} {I : Type} (p : Patches r I) (t : Nat) (x y : Int) (h : ¬ p.live x y) : p.whole t x y = false := by
  cases k : p.whole t x y with
  | false => rfl
  | true => exact absurd (p.whole_live t x y k) h

/-- **Gluing, one step.** -/
theorem Patches.step_whole {r : Rule} {I : Type} (p : Patches r I) (b0 : r.born 0 = false) (b1 : r.born 1 = false) (t : Nat) :
    r.ca.step (p.whole t) = p.whole (t + 1) := by
  funext x y
  rw [r.step_eq]
  by_cases hc : ∃ i, p.core i x y
  · obtain ⟨i, hi⟩ := hc
    obtain ⟨h0, h1, h2, h3, h4⟩ := p.core_region i x y hi
    rw [p.whole_eq i _ _ _ h0, p.whole_eq i _ _ _ h1, p.whole_eq i _ _ _ h2, p.whole_eq i _ _ _ h3, p.whole_eq i _ _ _ h4, p.whole_eq i _ _ _ h0]
    exact (p.core_step i t x y hi).symm
  · have nl : ¬ p.live x y := fun h => hc (p.live_core x y h)
    have w := p.wall x y (fun i h => hc ⟨i, h⟩)
    rw [p.whole_dead t x y nl, p.whole_dead (t + 1) x y nl]
    have l1 := p.whole_live t x (y - 1)
    have l2 := p.whole_live t (x + 1) y
    have l3 := p.whole_live t x (y + 1)
    have l4 := p.whole_live t (x - 1) y
    cases k1 : p.whole t x (y - 1) <;> cases k2 : p.whole t (x + 1) y <;> cases k3 : p.whole t x (y + 1) <;> cases k4 : p.whole t (x - 1) y <;>
      simp_all [Rule.next, cls]

/-- **Gluing.** Run the automaton from the assembled starting state: at every later time each patch shows exactly its own evolution, and everything else is dead. -/
theorem Patches.glue {r : Rule} {I : Type} (p : Patches r I) (b0 : r.born 0 = false) (b1 : r.born 1 = false) (t : Nat) :
    iter r.ca.step t (p.whole 0) = p.whole t := by
  have h : ∀ t s, iter r.ca.step t (p.whole s) = p.whole (s + t) := by
    intro t
    induction t with
    | zero => intro s; rfl
    | succ t ih => intro s; show iter r.ca.step t (r.ca.step (p.whole s)) = _; rw [p.step_whole b0 b1, ih]; congr 1; omega
  simpa using h t 0

#print axioms Patches.glue
end CA
