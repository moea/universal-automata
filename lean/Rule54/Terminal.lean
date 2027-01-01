import InteriorFixtures
import TerminalWord
import Probe
import Rule54Lean.Grid

/-! Place the word relative to a station and to a word in flight. The
argument uses neither a program nor a bank. -/
namespace Detector.Terminal
open Rule54 Rule54Lean Manifest

theorem Occurs.begins {r X} (h : Occurs r X) : Begins r X :=
  fun j hj => h ⟨j,by omega⟩

theorem Begins.core {r X} (h : Begins r X) : Interior.Core r X := by
  have good : ∀ e ∈ Interior.probes, e.1 < 285 ∧ cellAt e.1 = e.2 := by decide +kernel
  exact fun e he => (h e.1 (good e he).1).trans (good e he).2

theorem Begins.congr {r r' : Row} {X : Int} (h : Begins r X)
    (e : ∀ i, X ≤ i → i < X+285 → r i = r' i) : Begins r' X :=
  fun j hj => (e _ (by omega) (by omega)).symm.trans (h j hj)

theorem Begins.shift {r r' : Row} {X Y : Int} (h : Begins r X)
    (e : ∀ j : Int, 0 ≤ j → j < 285 → r (X+j) = r' (Y+j)) : Begins r' Y :=
  fun j hj => (e _ (by omega) (by omega)).symm.trans (h j hj)

/-! Four steps later a resting digit is unchanged and a moving digit has
moved by one place. Five cells of the word refute every division of the
word into a resting and a moving part, except the one it was built from. -/

private theorem after {r : Row} {X : Int} (h : Begins r X) (j : Nat) (l : 4 ≤ j) (u : j < 280) :
    steps 4 r (X+j) = four (cellAt (j-4)) (cellAt (j-3)) (cellAt (j-2)) (cellAt (j-1)) (cellAt j)
      (cellAt (j+1)) (cellAt (j+2)) (cellAt (j+3)) (cellAt (j+4)) := by
  rw [four_output, ← h (j-4) (by omega),← h (j-3) (by omega),← h (j-2) (by omega),
    ← h (j-1) (by omega),← h j (by omega),← h (j+1) (by omega),← h (j+2) (by omega),
    ← h (j+3) (by omega),← h (j+4) (by omega)]
  congr 2 <;> omega

private theorem rest_fails {r : Row} {X : Int} (h : Begins r X) :
    steps 4 r (X+152) ≠ r (X+152) := by
  rw [show X+152 = X+((152:Nat):Int) from rfl,after h 152 (by decide) (by decide),h 152 (by decide)]
  decide +kernel

private theorem west_fails {r : Row} {X : Int} (h : Begins r X) :
    steps 4 r (X+145) ≠ r (X+145+4) := by
  rw [show X+145+4 = X+((149:Nat):Int) by omega,show X+145 = X+((145:Nat):Int) from rfl,
    after h 145 (by decide) (by decide),h 149 (by decide)]
  decide +kernel

private theorem east_fails {r : Row} {X : Int} (h : Begins r X) :
    steps 4 r (X+149) ≠ r (X+149-4) ∧ steps 4 r (X+157) ≠ r (X+157-4) := by
  rw [show X+149-4 = X+((145:Nat):Int) by omega,show X+149 = X+((149:Nat):Int) from rfl,
    show X+157-4 = X+((153:Nat):Int) by omega,show X+157 = X+((157:Nat):Int) from rfl,
    after h 149 (by decide) (by decide),h 145 (by decide),
    after h 157 (by decide) (by decide),h 153 (by decide)]
  decide +kernel

section
variable {x : BRow} {s : Nat} {X c : Int}

theorem later (x : BRow) (s : Nat) :
    steps 4 (steps s (ungroup x)) = steps s (ungroup (tick x)) := by
  rw [← steps_add,Nat.add_comm,steps_add]
  congr 1
  exact steps_ungroup 1 x

/-- West of digit c the row moves by a digits, from digit c on by b digits. -/
structure Cut (x : BRow) (X c a b : Int) : Prop where
  left : ∀ d, X-8 ≤ 4*d → 4*d ≤ X+288 → d ≤ c → tick x d = x (d+a)
  right : ∀ d, X-8 ≤ 4*d → 4*d ≤ X+288 → c ≤ d → tick x d = x (d+b)

private theorem carry (small : s < 4) (j a : Int)
    (h : ∀ d, j-3 ≤ 4*d+3 → 4*d ≤ j+3 → tick x d = x (d+a)) :
    steps 4 (steps s (ungroup x)) j = steps s (ungroup x) (j+4*a) := by
  rw [later]
  apply Interior.steps_shift
  intro d l u
  unfold ungroup
  rw [h _ (by omega) (by omega)]
  congr 1
  · congr 1; omega
  · omega

theorem Cut.cells {a b : Int} (k : Cut x X c a b) (small : s < 4) (j : Int)
    (l : 0 ≤ j) (u : j ≤ 284) :
    (X+j ≤ 4*c → steps 4 (steps s (ungroup x)) (X+j) = steps s (ungroup x) (X+j+4*a)) ∧
    (4*c+3 ≤ X+j → steps 4 (steps s (ungroup x)) (X+j) = steps s (ungroup x) (X+j+4*b)) :=
  ⟨fun h => carry small _ _ fun d hl hu => k.left d (by omega) (by omega) (by omega),
   fun h => carry small _ _ fun d hl hu => k.right d (by omega) (by omega) (by omega)⟩

theorem rest_west (small : s < 4) (h : Begins (steps s (ungroup x)) X) (k : Cut x X c 0 1) :
    143 ≤ 4*c-X ∧ 4*c-X ≤ 151 := by
  have a := (k.cells small 152 (by decide) (by decide)).1
  have b := (k.cells small 145 (by decide) (by decide)).2
  have na := rest_fails h
  have nb := west_fails h
  constructor
  · by_cases e : 143 ≤ 4*c-X
    · exact e
    · exact (nb (b (by omega))).elim
  · by_cases e : 4*c-X ≤ 151
    · exact e
    · exact (na (by simpa using a (by omega))).elim

theorem west_rest (small : s < 4) (h : Begins (steps s (ungroup x)) X) (k : Cut x X c 1 0) :
    False := by
  have a := (k.cells small 145 (by decide) (by decide)).1
  have b := (k.cells small 152 (by decide) (by decide)).2
  by_cases e : X+145 ≤ 4*c
  · exact west_fails h (a e)
  · exact rest_fails h (by simpa using b (by omega))

theorem rest_east (small : s < 4) (h : Begins (steps s (ungroup x)) X) (k : Cut x X c 0 (-1)) :
    False := by
  have a := (k.cells small 152 (by decide) (by decide)).1
  have b := (k.cells small 157 (by decide) (by decide)).2
  by_cases e : X+152 ≤ 4*c
  · exact rest_fails h (by simpa using a e)
  · exact (east_fails h).2 (b (by omega))

theorem east_rest (small : s < 4) (h : Begins (steps s (ungroup x)) X) (k : Cut x X c (-1) 0) :
    False := by
  have a := (k.cells small 149 (by decide) (by decide)).1
  have b := (k.cells small 152 (by decide) (by decide)).2
  by_cases e : X+149 ≤ 4*c
  · exact (east_fails h).1 (a e)
  · exact rest_fails h (by simpa using b (by omega))

/-- The word does not occur where the row is at rest. -/
theorem resting (small : s < 4) (h : Begins (steps s (ungroup x)) X)
    (still : ∀ d, X-8 ≤ 4*d → 4*d ≤ X+288 → tick x d = x d) : False := by
  refine west_rest (c:=(X-100)/4) small h ⟨fun d l _ u => ?_,fun d l u _ => ?_⟩
  · omega
  · simpa using still d l u

/-- The word does not occur where the whole row moves west. -/
theorem moving (small : s < 4) (h : Begins (steps s (ungroup x)) X)
    (west : ∀ d, X-8 ≤ 4*d → 4*d ≤ X+288 → tick x d = x (d+1)) : False := by
  have := rest_west (c:=(X-100)/4) small h ⟨fun d l _ u => by omega,fun d l u _ => west d l u⟩
  omega
end
end Detector.Terminal
