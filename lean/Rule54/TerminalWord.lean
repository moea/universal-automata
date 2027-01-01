import Rule54Lean.Manifest

/-! The halting word of 304 cells. This file imports neither a program nor
a bank, so the replays of different programs compile the same definition. -/
namespace Detector.Terminal
open Rule54 Rule54Lean Manifest

/-- Seventy-six digits. -/
def word : Word := term true 18 ++ hex "dd" ++ B 5

theorem word_digits : word =
    hex "c777777777777777777777777777c7e1f70e1dd11d11ddd11d11ddd11d11ddd11d11ddd11d11" := by
  decide +kernel

/-- Cell j of the word, for j below 304. -/
def cellAt (j : Nat) : Bool := (word[j/4]?.getD 13).getLsbD (3-j%4)

def target (i : Fin 304) : Bool := cellAt i.val

def Occurs (r : Row) (X : Int) : Prop := ∀ i : Fin 304, r (X+i.val) = target i

/-- The first 285 cells end with the first cell of the fifth particle.
Only these cells are used to exclude the word. -/
def Begins (r : Row) (X : Int) : Prop := ∀ j : Nat, j < 285 → r (X+j) = cellAt j

end Detector.Terminal
