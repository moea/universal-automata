import Rule54Lean.Layout

/-! The interface between the compact loader and the planar observers.
The grid uses the loader's bank offsets. At a genuine hit we also know
the two overlapping triples 001 and 011. In the converse direction the
eight probes must suffice at every elementary time and translation. -/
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
def available : List Int := required ++ [3,4,5,6]

def bit (i : Int) : Bool := [0,33554428,33594409,5,6].contains i

def Ready (a : Row) (P : Prop) : Prop :=
  (P → ∃ (t : Nat) (X : Int), ∀ i ∈ available, steps (4*t) a (4*X+i) = bit i) ∧
  ((∃ (t : Nat) (X : Int), ∀ i ∈ required, steps t a (X+i) = bit i) → P)

structure Correct (a : Row) (P : Prop) : Prop where
  grid : P ↔ Grid a
  sparse : Ready a P

end CA.Weak.PlanarSource
