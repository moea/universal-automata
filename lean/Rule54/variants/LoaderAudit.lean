import Variant.CommonWord
import Variant.ShortDetector
import Variant.TuringLogspace
open Rule54Lean Detector Detector.Unrestricted

example (p : Nat) : Stations.phaseWord p =
    Weighted.encode (Weighted.emit Loader.rules (Weighted.phaseLetter p)) := rfl
example (t : SourceMachine.Tape) : Stations.bit 0 t =
    Layout.bit Stations.cycle (Loader.compact t (Loader.width t)) := rfl
example : length = 7114177158185 := by decide
example : Short.probes =
    [(-4*106009*Layout.P+9,false),(0,true),(12,false),(43,false),
     (4*gap-4,true),(4*gap,false),(4*gap+39984-7,true),(4*gap+39984+1,false)] := by decide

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

/-- The tape machine starts blank. After decoding its exact transcript,
the unrestricted occurrence test on elementary Rule 54 detects halting. -/
theorem tape_serialized {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    ∃ f, TM.TuringLogspace f ∧ ∀ w : List Bool,
      (∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape w)) ↔
      ∃ (t : Nat) (Y : Int), ∀ j : Fin 7114177158185,
        Rule54.steps t (CA.Weak.Words.restore (unpack (f w))).read (Y+j.val) = Literal.target j := by
  refine ⟨fun w => packet (encoded M (i,inputTape w)).spatial,
    (tape_words M i).2.2.2,fun w => ?_⟩
  rw [unpack_packet, CA.Weak.Words.restore_spatial]
  exact literal_occurrence M (i,inputTape w)

/-- The same compact input and a fixed eight-site test, with no
restriction on the position or the elementary time of observation. -/
theorem tape_eight {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    ∃ f, TM.TuringLogspace f ∧ ∀ w : List Bool,
      (∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape w)) ↔
      ∃ (t : Nat) (X : Int), ∀ p ∈ Short.probes,
        Rule54.steps t (CA.Weak.Words.restore (unpack (f w))).read (X+p.1) = p.2 := by
  refine ⟨fun w => packet (encoded M (i,inputTape w)).spatial,
    (tape_words M i).2.2.2,fun w => ?_⟩
  rw [unpack_packet, CA.Weak.Words.restore_spatial, read_encoded]
  exact Short.eight M (i,inputTape w)

end Detector.Loader
#check Detector.Loader.middle_linear
#check Detector.Unrestricted.literal_occurrence
#check Detector.Loader.tape_words
#check Detector.Loader.tape_serialized
#check Detector.Loader.tape_eight
