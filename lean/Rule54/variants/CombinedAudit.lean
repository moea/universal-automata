import LoaderPrinter
open Rule54Lean Detector Detector.Unrestricted

example (p : Nat) : Stations.phaseWord p =
    Weighted.encode (Weighted.emit Combined.rules (Weighted.phaseLetter p)) := rfl
example (t : SourceMachine.Tape) : Stations.bit 0 t =
    Layout.bit Stations.cycle (Loader.compact t (Loader.width t)) := rfl
example : length = 137539656746 := by decide
example : Short.probes =
    [(-4*2049*Layout.P+8,false),(0,true),(12,false),(43,false),
     (4*gap-4,true),(4*gap,false),(4*gap+39984-7,true),(4*gap+39984+1,false)] := by decide

namespace Detector.Combined
open SourceMachine Loader

-- Length of the cycle and the prefix before phase 98, in stations.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem offsets : Program.bank.offset 396 = 56932869 ∧ Program.bank.offset 98 = 20864914 := by
  rw [Program.slots_ok, Program.slots_ok]
  decide +kernel

/-- A single transducer prints one packet. Either test on the restored
row recognizes halting, with independent existential time and position. -/
theorem tape_both {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    ∃ f, TM.TuringLogspace f ∧ ∀ w : List Bool,
      f w = packet (encoded M (i,inputTape w)).spatial ∧
      let row := (CA.Weak.Words.restore (unpack (f w))).read
      let halt := ∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape w)
      (halt ↔ ∃ (t : Nat) (Y : Int), ∀ j : Fin 137539656746,
        Rule54.steps t row (Y+j.val) = ShortLiteral.target j) ∧
      (halt ↔ ∃ (t : Nat) (X : Int), ∀ p ∈ Short.probes,
        Rule54.steps t row (X+p.1) = p.2) := by
  refine ⟨fun w => packet (encoded M (i,inputTape w)).spatial,
    (tape_words M i).2.2.2,fun w => ⟨rfl, ?_⟩⟩
  dsimp only
  rw [unpack_packet, CA.Weak.Words.restore_spatial]
  refine ⟨literal_occurrence M (i,inputTape w), ?_⟩
  rw [read_encoded]
  exact Short.eight M (i,inputTape w)

end Detector.Combined
#check Detector.Combined.tape_both
