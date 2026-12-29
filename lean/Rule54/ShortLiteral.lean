import LiteralWord

/-! A fixed target shared by the two programs with the early marker.
Only the literal emission and observation interval change. -/
namespace Detector.ShortLiteral
open Rule54 Rule54Lean Manifest

def emission := Weighted.encode [.real 4, .pad 1]

def batch := Literal.expand 8 1242 emission

/-- Place the train halfway across the gap. A station at slot -j uses
index j of the single batch. Only slots -2049 through 0 are read. -/
def digit (i : Int) : Nibble :=
  if 8388608 ≤ i ∧ i < 8388608 + (B 1250).length then
    (B 1250)[(i-8388608).toNat]?.getD 13
  else
    Layout.atDigit (batch[(-(i/Grid.P)).toNat]?.getD []) (i%Grid.P)

def bit : Row := ungroup digit

def first : Int := -137506062328
def last : Int := 33594417

def target (i : Fin 137539656746) := bit (first + i.val)

end Detector.ShortLiteral
