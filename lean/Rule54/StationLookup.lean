import Rule54Lean.Stations

namespace Detector.FreePhase
open Rule54Lean Manifest Stations

/-- Look up one station, skipping entire batches contributed by individual
program bits. Continue in the next phase when this phase is exhausted. -/
def lookup (d low : Nat) (tail : Nat → Option Word) : List Bool → Nat → Option Word
  | [], k => tail k
  | b :: bs, k =>
    let n := low - Native.base b
    let h := if bs.isEmpty then 2 else 6
    let next := d + Native.weight b
    if k < n/3+2 then
      ((charges n).map subtractor ++ [mask b, term b (h+d)])[k]?
    else lookup next (1241-h-next) tail bs (k-(n/3+2))

theorem lookup_eq (d low : Nat) (z : List Word) (w : List Bool) (k : Nat) :
    lookup d low (fun i => z[i]?) w k = (stations d low w ++ z)[k]? := by
  have size (n : Nat) : (charges n).length = n/3 := by
    unfold charges
    split
    · simp; omega
    · rw [List.length_append,List.length_replicate,List.length_singleton]; omega
  induction w generalizing d low k with
  | nil => rfl
  | cons b bs ih =>
    rw [lookup, stations, List.append_assoc]
    split
    · symm; exact List.getElem?_append_left (by simp [size]; omega)
    · rw [List.getElem?_append_right (by simp [size]; omega)]
      simp only [List.length_append,List.length_map,size,List.length_cons,List.length_nil]
      exact ih _ _ _

end Detector.FreePhase
