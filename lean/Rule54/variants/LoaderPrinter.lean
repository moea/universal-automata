import Variant.CommonWord
import Variant.ShortDetector
import Variant.TuringLogspace
open Rule54Lean Detector Detector.Unrestricted

namespace Detector.Loader
open SourceMachine

/-- The upper bound counts the entire explicit middle in elementary
cells. The lengths of the outer words are fixed by queueWords. -/
theorem middle_linear {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    (encoded M z).m ≤ 67108864 * (76032 * (z.2.left.length + z.2.right.length)
      + (396 * bits (machineLeft M) + 760320*n + 123552) + 1) := by
  rw [middle_length]
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (Nat.add_le_add_right (compact_linear M z) 1))

/-- The separate words and their self-delimiting serialization are
printable by conventional transducers with a single work tape. -/
theorem tape_words {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    TapeThree (fun w => encoded M (i,inputTape w)) :=
  tape_compact M i

end Detector.Loader
