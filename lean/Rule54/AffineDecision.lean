import AffineAutomaton
import GridAutomaton

/-! Occurrence on an arbitrary affine spacetime grid. All tests read
one common point, even for a pattern with repeated or conflicting sites. -/
namespace CA.Affine
open FiniteOrbit GridCarry Weak.Rectangles

/-- Evaluate the remaining carry in binary. The two spatial coordinates
can still have either sign when the high part of the time becomes zero. -/
def finish (R p : Nat) (s : State) (x y : Int) (t : Nat) : Bool :=
  if t = 0 then checkAt R p s x y 0 else
    finish R p (advance R p s (x%2) (y%2) (t%2)) (x/2) (y/2) (t/2)
termination_by t
decreasing_by omega

theorem finish_iff {R p : Nat} (pos : 0 < R) (hp : 0 < p)
    (s : State) (hs : s.rule ∈ rules) (x y : Int) (t : Nat) :
    finish R p s x y t = true ↔ Matches R p s x y t := by
  induction t using Nat.strongRecOn generalizing s x y with
  | ind t ih =>
    rw [finish]
    split
    · subst t
      exact checkAt_iff ..
    · rw [ih (t/2) (by omega) _ (next_mem hs),
        advance_iff pos hp hs (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [show 2*(x/2)+x%2 = x by omega, show 2*(y/2)+y%2 = y by omega,
        show 2*(t/2)+t%2 = t by omega]

/-- One search handles both literal rectangles and uniform finite changes. -/
def search (r p n : Nat) (c : Config Bool) (g : Grid) (h : Pattern) :=
  let R := extentFor r h
  acceptsGrid (stateBound R p h.length) (advance R p) (finish R p)
    (initialState R p n c h) g

theorem search_iff {r p n : Nat} {c : Config Bool} (hn : n ∈ rules) (hp : 0 < p)
    (hc : Tame r p c) (g : Grid) (h : Pattern) :
    search r p n c g h = true ↔ Occurs (Rule.ofNat n) c g h := by
  let R := extentFor r h
  have pos : 0 < R := Nat.succ_pos _
  obtain ⟨pool, len, cover⟩ := finite_states R p h.length
  have cert := acceptsGrid_iff (stateBound R p h.length) (advance R p) (finish R p)
    (initialState R p n c h) g (Matches R p) (Good R p h.length) pool
    (Nat.le_of_eq len) cover (fun _ hs i j k _ _ _ _ _ => advance_good hs i j k)
    (initial_good hn c h) (fun s hs => finish_iff pos hp s hs.1)
    (fun _ hs _ _ _ => advance_iff pos hp hs.1)
  unfold search Occurs
  simpa only [R, initial_iff hp hc] using cert

/-- The input is the actual finite list of rectangles in Definition 2.
Correctness holds whenever that list represents the supplied plane. -/
def checkRectangles (n : Nat) (rs : List Rectangle) (g : Grid) (h : Pattern) : Bool :=
  search (radius rs) (period rs) n (read rs) g h

theorem rectangles_iff {n : Nat} (hn : n ∈ rules) {rs : List Rectangle} {c : Config Bool}
    (hc : Represents rs c) (g : Grid) (h : Pattern) :
    checkRectangles n rs g h = true ↔ Occurs (Rule.ofNat n) c g h := by
  rw [checkRectangles, search_iff hn (period_pos rs) (read_tame hc), read_eq hc]

/-- The uniform-input bound uses the original 'Sites' representation. -/
private theorem finite_tame (b : Bool) (s : Sites) :
    Tame (radiusOf s) 1 (FiniteOrbit.start b s) := by
  intro x z y v hx hy
  have h := initial s b
  rcases hx with rfl | ⟨side,_⟩
  · rcases hy with rfl | ⟨side,_⟩
    · rfl
    · exact (h _ _ (.inr (by omega))).trans (h _ _ (.inr (by omega))).symm
  · exact (h _ _ (.inl (by omega))).trans (h _ _ (.inl (by omega))).symm

open Detector.Counts.Diamond in
def checkFinite (n : Nat) (b : Bool) (g : Grid) (h : Pattern) (s : Sites) :=
  if extended n then checkGrid n b g h s else
    search (radiusOf s) 1 n (FiniteOrbit.start b s) g h

open Detector.Counts.Diamond in
theorem finite_iff {n : Nat} (ok : combined n) (b : Bool) (g : Grid)
    (h : Pattern) (s : Sites) :
    checkFinite n b g h s = true ↔ Occurs (Rule.ofNat n) (FiniteOrbit.start b s) g h := by
  unfold checkFinite
  split
  next he => exact checkGrid_iff he b g h s
  next he =>
    simp [combined, he] at ok
    exact search_iff ok (by decide) (finite_tame b s) g h

theorem decisions :
    (Weak.classes.filter combined).length = 807 ∧
    (Weak.catalogue.filter combined).length = 1580 ∧
    ∀ n ∈ Weak.catalogue.filter combined, ∀ b g h s,
      checkFinite n b g h s = true ↔ Occurs (Rule.ofNat n) (FiniteOrbit.start b s) g h :=
  ⟨counts.1, counts.2, fun _ m => finite_iff (List.mem_filter.mp m).2⟩

/-- Definition 2 relative to a class of admissible total rectangle encoders.
The pattern and grid are fixed before the instance. -/
def WeakBy (admitted : (Weak.Instance → List Rectangle) → Prop) (n : Nat) : Prop :=
  ∃ (E : Weak.Instance → List Rectangle) (g : Grid) (h : Pattern), admitted E ∧
    ∀ z, ∃ c, Represents (E z) c ∧ (z.halts ↔ Occurs (Rule.ofNat n) c g h)

theorem source_decider {n : Nat} (hn : n ∈ rules) (E : Weak.Instance → List Rectangle)
    (g : Grid) (h : Pattern)
    (reduction : ∀ z, ∃ c, Represents (E z) c ∧ (z.halts ↔ Occurs (Rule.ofNat n) c g h)) :
    ∀ z, checkRectangles n (E z) g h = true ↔ z.halts := by
  intro z
  obtain ⟨_, hc, iff⟩ := reduction z
  exact (rectangles_iff hn hc g h).trans iff.symm

/-- As for the confinement test, keep the two effectiveness premises explicit.
The executable checker and its equivalence above need neither premise. -/
theorem not_weak {n : Nat} (hn : n ∈ rules)
    (admitted : (Weak.Instance → List Rectangle) → Prop)
    (effective : (Weak.Instance → Bool) → Prop)
    (undecidable : ¬∃ d, effective d ∧ ∀ z, d z = true ↔ z.halts)
    (compose : ∀ E, admitted E → ∀ g h, effective (fun z => checkRectangles n (E z) g h)) :
    ¬WeakBy admitted n := by
  rintro ⟨E, g, h, he, reduction⟩
  exact undecidable ⟨_, compose E he g h, source_decider hn E g h reduction⟩

#print axioms rectangles_iff
#print axioms decisions
#print axioms not_weak
end CA.Affine

namespace CA.Affine.Examples
open GridCarry Weak.Rectangles

private def blank : Weak.Rectangles.Tile := ⟨1, 1, [[false]]⟩
private def dark : List Rectangle := [⟨none, none, none, none, blank⟩]
private def seam : List Rectangle :=
  [⟨none, some 0, none, none, blank⟩, ⟨some 0, none, none, none, ⟨2, 1, [[true, false]]⟩⟩]

-- A negative coefficient reaches (-1,0,1) on the left of the seam.
#guard checkRectangles 1170 seam ⟨zero, [⟨1,0,-1⟩]⟩ [(0,0,true)]
-- Complemented five-cell parity alternates on a uniform background.
#guard !checkRectangles 1197 dark ⟨zero, [⟨0,0,2⟩]⟩ [(0,0,true)]
#guard checkRectangles 1197 dark ⟨⟨0,0,-5⟩, [⟨0,0,2⟩]⟩ [(0,0,true)]
#guard checkRectangles 2925 dark ⟨⟨0,0,2⟩, []⟩ [(0,0,true)]
#guard !checkRectangles 2898 dark ⟨⟨0,0,-1⟩, []⟩ []
#guard !checkRectangles 1170 seam ⟨zero, [⟨1,0,1⟩]⟩ [(0,0,true),(0,0,false)]
-- The unique fastest path carries a single exception beyond every box.
#guard checkFinite 2898 false ⟨⟨65536,0,65536⟩, []⟩ [(0,0,true)] [(0,0)]
#guard checkFinite 1170 true ⟨⟨0,-4,4⟩, []⟩ [(0,0,true)] [(0,0),(0,0)]
#guard !checkFinite 0 false ⟨zero, [⟨0,0,1⟩]⟩ [(0,0,true)] []

end CA.Affine.Examples
