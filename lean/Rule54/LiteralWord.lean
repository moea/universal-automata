import Rule54Lean.Grid
import Rule54Lean.Native
import Rule54Lean.Weighted

/-! The common observation in Theorems I and J. This file imports neither
program, station bank nor seed. Numbering starts at the front station. -/
namespace Detector.Literal
open Rule54 Rule54Lean Manifest

/-- A real letter 99 followed by padding for a one-letter production. -/
def emission := Weighted.encode [.real 99, .pad 1]

/-- Expand the literal bits into stations, in encounter order. The comparison
with the compiler's recursive layout is proved for every bit list. -/
def expand (debit low : Nat) : List Bool → List Word
  | [] => []
  | b :: bs =>
    let n := low - Native.base b
    let charges := if n < 3 then [] else List.replicate ((n-3)/3) 3 ++ [3+(n-3)%3]
    let candidate := if b then T 18 else hex "c7ee1" ++ T 2
    let h := if bs.isEmpty then 2 else 6
    let d := debit + Native.weight b
    charges.map subtractor ++ [candidate, term b (h+debit)] ++ expand d (1241-h-d) bs

def batch := expand 8 1242 emission

/-- Place the train halfway across the gap. A station at slot -j uses
index j of the single batch. Only slots -106009 through 0 are read. -/
def digit (i : Int) : Nibble :=
  if 8388608 ≤ i ∧ i < 8388608 + (B 1250).length then
    (B 1250)[(i-8388608).toNat]?.getD 13
  else
    Layout.atDigit (batch[(-(i/Grid.P)).toNat]?.getD []) (i%Grid.P)

def bit : Row := ungroup digit

def first : Int := -7114143563767
def last : Int := 33594417

def target (i : Fin 7114177158185) := bit (first + i.val)

end Detector.Literal
