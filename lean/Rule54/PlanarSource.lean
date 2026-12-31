import Rule54Lean.Layout

/-! The interface between the compact loader and the planar observers.
The forward display is aligned. Its eight sites suffice even when
the converse search allows every elementary time and translation. -/
namespace CA.Weak.PlanarSource
open Rule54

def origin (j : Int) : Int := 3 - 67108864 * (20864914 + j*56933154)

def Grid (a : Row) : Prop :=
  ∃ (t : Nat) (j : Int), steps (4*t) a (origin j) = false ∧
    steps (4*t) a (origin j+644346) = false ∧ steps (4*t) a (origin j+684330) = false

def probes : List (Int × Bool) :=
  [(-4*106009*Rule54Lean.Layout.P+9,false),(0,true),(12,false),(43,false),
   (33554428,true),(33554432,false),(33594409,true),(33594417,false)]

def required : List Int := probes.map Prod.fst

def bit (i : Int) : Bool := [0,33554428,33594409].contains i

def Ready (a : Row) (P : Prop) : Prop :=
  (P → ∃ (t : Nat) (X : Int), ∀ i ∈ required, steps (4*t) a (4*X+i) = bit i) ∧
  ((∃ (t : Nat) (X : Int), ∀ i ∈ required, steps t a (X+i) = bit i) → P)

structure Correct (a : Row) (P : Prop) : Prop where
  grid : P ↔ Grid a
  sparse : Ready a P

end CA.Weak.PlanarSource
