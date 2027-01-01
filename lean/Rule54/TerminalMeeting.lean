import TerminalFlight
import Rule54Lean.WriterGrid

/-! The rows of one collision. Near its station the row is that of the
isolated collision, and elsewhere the row is at rest. -/
namespace Detector.Terminal
open Rule54 Rule54Lean Manifest WriterGrid
open Rule54Lean.Track (solo overlay)

/-- The word is absent from the isolated collision, before its last row. -/
def NoWord (f : Fixture) : Prop :=
  ∀ t < 4*f.ticks, ∀ X, ¬Begins (steps t (ungroup (paint f.before))) X

theorem NoWord.of_absent {f : Fixture} (h : Interior.Absent f) : NoWord f :=
  fun t ht X b => h t ht X b.core

/-- The station alone does not contain the probes at a place where the
first 143 cells of the word fit. -/
def Clear (v : Word) : Prop :=
  ∀ n < 4, ∀ p : Int, p+143 ≤ 4*(v.length:Int) → ¬Interior.Core (steps n (ungroup (solo 0 v))) p

/-- What is needed of a collision when a word arrives from the east:
either the station is clear or the gap is at least five digits. -/
def Approach (p : Port) : Prop :=
  (p.before.length:Int) ≤ p.enterAt → Clear p.before ∨ (p.before.length:Int)+4 < p.enterAt

theorem before_eq (p : Port) (d : p.disjoint) :
    paint p.fixture.before = overlay (solo p.enterAt p.enter) (solo 0 p.before) :=
  Track.two_solos _ _ _ _ (by simpa using d.1)

theorem Clear.of_absent {p : Port} (d : p.disjoint) (time : 0 < p.ticks)
    (h : Interior.Absent p.fixture) : Approach p := by
  refine fun right => .inl fun n hn q hq c => h n (by change n < 4*p.ticks; omega) q fun e he => ?_
  have small : ∀ e ∈ Interior.probes, e.1 < 128 := by decide
  have := small e he
  rw [← c e he]
  apply Interior.steps_shift
  intro i l u
  rw [before_eq p d]
  unfold ungroup overlay
  rw [if_pos]
  apply Classical.byContradiction
  intro ne
  have := Track.solo_nonether _ _ _ ne
  omega

theorem Clear.of_short {v : Word} (h : v.length ≤ 33) : Clear v := by
  intro n hn p hp
  refine Interior.background fun d _ hu => ?_
  apply Classical.byContradiction
  intro ne
  have := Track.solo_nonether _ _ _ ne
  omega

theorem idle_ticks {s : Int → Word} (g : Grid.Parked s) (n : Nat) :
    ticks n (Grid.row s) = Grid.row s := by
  rw [← Trajectory.grouped]
  exact Splicing.fixed_evolve H _ (Grid.idle s g) n

theorem idle_none {s : Int → Word} (g : Grid.Parked s) {n : Nat} (hn : n < 4) {X : Int}
    (h : Begins (steps n (ungroup (Grid.row s))) X) : False :=
  resting hn h fun d _ _ => congrFun (idle_ticks g 1) d

section
variable {s : Int → Word} {i : Int} {o : Nat} {p : Port}

/-- The row in which the collision of p starts at slot i, offset o. -/
def start (s : Int → Word) (i : Int) (o : Nat) (p : Port) : BRow :=
  overlay (solo (origin i+(o:Int)+p.enterAt) p.enter) (Grid.row s)

private theorem near (g : Grid.Parked s) (old : s i = pad o p.before) (d : p.disjoint)
    (y : Int) (l : origin i - 9000000 ≤ y) (u : y ≤ origin i + 9000000) :
    start s i o p y = paint p.fixture.before (y-(origin i+o)) := by
  have e := congrFun (congrArg (Splicing.translate (origin i+(o:Int))) (before_eq p d)) y
  rw [Track.translation_overlay,Track.solo_shift,Track.solo_shift,Int.add_zero] at e
  change paint p.fixture.before (y-(origin i+o)) = _ at e
  rw [e,start]
  unfold overlay
  rw [Grid.near_site s g i y (by simp only [Grid.origin,Grid.P,Layout.P,origin] at *; omega)
    (by simp only [Grid.origin,Grid.P,Layout.P,origin] at *; omega),old,solo_pad]
  rfl

private theorem far (ho : o ≤ 5) (r : p.room) (y : Int)
    (h : y < origin i - 50000 ∨ origin i + 50000 < y) : start s i o p y = Grid.row s y := by
  unfold start overlay
  rw [if_pos]
  apply Classical.byContradiction
  intro ne
  have b := Track.solo_nonether _ _ _ ne
  obtain ⟨_,lo,hi,_⟩ := r
  omega

private theorem aside (g : Grid.Parked s) (ho : o ≤ 5) (r : p.room) {m n : Nat} {X : Int}
    (hm : m ≤ 131072) (hn : n < 4) (h : Begins (steps n (ungroup (ticks m (start s i o p)))) X)
    (out : X-4*origin i < -20000000 ∨ 20000000 < X-4*origin i) : False := by
  have still (k : Nat) (hk : k ≤ 131073) (y : Int) (l : X-8 ≤ 4*y) (u : 4*y ≤ X+288) :
      ticks k (start s i o p) y = Grid.row s y := by
    rw [← congrFun (idle_ticks g k) y]
    exact ticks_local _ _ _ _ fun z zl zu => far ho r z (by omega)
  exact resting hn h fun y l u =>
    (still (m+1) (by omega) y l u).trans (still m (by omega) y l u).symm

/-- The cells near the station, in the coordinates of the collision. -/
theorem inside_cells (g : Grid.Parked s) (old : s i = pad o p.before)
    (d : p.disjoint) {m n : Nat} (hm : m ≤ 131072) (hn : n < 4) (X : Int)
    (l : -20000000 ≤ X-4*origin i) (u : X-4*origin i ≤ 20000400) :
    steps n (ungroup (ticks m (start s i o p))) X =
      steps (4*m+n) (ungroup (paint p.fixture.before)) (X-4*(origin i+o)) := by
  rw [← steps_ungroup,← steps_add]
  apply Interior.steps_shift
  intro e el eu
  unfold ungroup
  rw [near g old d _ (by omega) (by omega)]
  congr 1
  · congr 1; omega
  · omega

/-- Every occurrence during the collision is one in the isolated collision. -/
theorem inside (g : Grid.Parked s) (old : s i = pad o p.before) (ho : o ≤ 5)
    (d : p.disjoint) (r : p.room) {m n : Nat} (hm : m ≤ 131072) (hn : n < 4) {X : Int}
    (h : Begins (steps n (ungroup (ticks m (start s i o p)))) X) :
    Begins (steps (4*m+n) (ungroup (paint p.fixture.before))) (X-4*(origin i+o)) := by
  by_cases l : -20000000 ≤ X-4*origin i
  · by_cases u : X-4*origin i ≤ 20000000
    · refine h.shift fun j a b => ?_
      rw [inside_cells g old d hm hn _ (by omega) (by omega)]
      congr 1; omega
    · exact (aside g ho r hm hn h (.inr (by omega))).elim
  · exact (aside g ho r hm hn h (.inl (by omega))).elim

end
end Detector.Terminal
