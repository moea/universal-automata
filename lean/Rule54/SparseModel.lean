import DirectOccurrence

/-! Sparse probes use the same phase-dependent cell table as full rectangles.
A single-band encoding uses the all-zero source outside one vertical period. -/
namespace CA.Weak.Occurrence.Sparse
open Strip54

/-- Physical column g*i+j, row y, prescribed colour b. -/
structure Probe where
  i : Int
  j : Nat
  y : Int
  b : Bool

def sample (v : View) (cut : Option Int) (p : Bool) (u : Nat) (x y : Int)
    (l a b : Bool) (j : Nat) : Bool :=
  match cut with
  | none => v.cell p u x y l a b j
  | some c =>
    if c+1-(v.h : Int) ≤ y ∧ y ≤ c then v.cell p u x y l a b j
    else v.cell p u x y false false false j

/-- Includes both phases and all intermediate times, even next to a cut. -/
structure Models (v : View) (cut : Option Int) (r : Rule)
    (E : Bool → Rule54.Row → Config Bool) : Prop where
  horizontal : 0 < v.w
  divides : (v.w : Int) ∣ 4
  width : 0 < v.g
  height : 0 < v.h
  advance : ∀ p a, iter r.ca.step v.g (E p a) = E (!p) (step54 a)
  read : ∀ p a (u d j : Nat), u < v.g → d < v.g → j < v.g → ∀ (x y : Int),
    iter r.ca.step u (E p a) (v.g*x + ↑(d+j)) y =
      sample v cut p u x y (a (x-1)) (a x) (a (x+1)) (d+j)
  period : ∀ p u x y l a b j,
    v.cell p u (x%v.w) (y%v.h) l a b j = v.cell p u x y l a b j

theorem periodic {v : View} {r : Rule} {E : Bool → Rule54.Row → Config Bool}
    (h : v.Models r E) : Models v none r E :=
  ⟨h.horizontal, h.divides, h.width, h.height, h.advance, h.read, h.period⟩

end CA.Weak.Occurrence.Sparse
