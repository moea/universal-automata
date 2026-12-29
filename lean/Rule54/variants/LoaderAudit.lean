import Variant.UnrestrictedWords
import Variant.TuringLogspace
open Rule54Lean Detector Detector.Unrestricted

example (p : Nat) : Stations.phaseWord p =
    Weighted.encode (Weighted.emit Loader.rules (Weighted.phaseLetter p)) := rfl
example (t : SourceMachine.Tape) : Stations.bit 0 t =
    Layout.bit Stations.cycle (Loader.compact t (Loader.width t)) := rfl
example : length = 7114177158185 := by decide

namespace Detector.Loader
open SourceMachine

/-- The upper bound counts the entire explicit middle in elementary
cells. The lengths of the outer words are fixed by queueWords. -/
theorem middle_linear {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    (encoded M z).m ≤ 67108864 * (76032 * (z.2.left.length + z.2.right.length)
      + (396 * bits (machineLeft M) + 760320*n + 123552) + 1) := by
  rw [middle_length]
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (Nat.add_le_add_right (compact_linear M z) 1))

/-- For every fixed source machine and control, the three explicit
words printed in logspace give the very row on which the fixed target
occurs at an arbitrary position and time exactly in the halting case. -/
theorem logspace {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    Three (fun w => encoded M (i,inputTape w)) ∧
    ∀ w : List Bool,
      (∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape w)) ↔
      ∃ (t : Nat) (Y : Int), ∀ j : Fin length,
        Rule54.steps t (encoded M (i,inputTape w)).read (Y+j.val) = target j :=
  ⟨print_compact M i,fun w => three_words M (i,inputTape w)⟩

/-- One write-only binary transcript suffices. Restore both periodic
tails and the finite middle before starting the elementary automaton. -/
theorem serialized {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    ∃ f, Logspace f ∧ ∀ w : List Bool,
      (∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape w)) ↔
      ∃ (t : Nat) (Y : Int), ∀ j : Fin length,
        Rule54.steps t (CA.Weak.Words.restore (unpack (f w))).read (Y+j.val) = target j := by
  obtain ⟨h,test⟩ := logspace M i
  refine ⟨fun w => packet (encoded M (i,inputTape w)).spatial,h.2.2.2,fun w => ?_⟩
  rw [unpack_packet, CA.Weak.Words.restore_spatial]
  exact test w

/-- The separate words and their self-delimiting serialization are
printable by conventional transducers with a single work tape. -/
theorem tape_words {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    TapeThree (fun w => encoded M (i,inputTape w)) :=
  (logspace M i).1.to_turing

/-- The tape machine starts blank. After decoding its exact transcript,
the unrestricted occurrence test on elementary Rule 54 detects halting. -/
theorem tape_serialized {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    ∃ f, TM.TuringLogspace f ∧ ∀ w : List Bool,
      (∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape w)) ↔
      ∃ (t : Nat) (Y : Int), ∀ j : Fin length,
        Rule54.steps t (CA.Weak.Words.restore (unpack (f w))).read (Y+j.val) = target j := by
  obtain ⟨f,h,test⟩ := serialized M i
  exact ⟨f,h.to_turing,test⟩

end Detector.Loader
#check Detector.Loader.middle_linear
#check Detector.Loader.logspace
#check Detector.Loader.serialized
#check Detector.Loader.tape_words
#check Detector.Loader.tape_serialized
