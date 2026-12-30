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

/-- Both unrestricted tests use the same logspace transcript, with
fixed nonempty periods and the same middle bound as for the long marker. -/
theorem tape_both {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    ∃ f, TM.TuringLogspace f ∧ ∃ l r : List Bool, l ≠ [] ∧ r ≠ [] ∧
      ∀ w : List Bool, f w = packet (encoded M (i,inputTape w)).spatial ∧
      let words := unpack (f w)
      let row := (CA.Weak.Words.restore words).read
      let halt := ∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape w)
      words.1 = l ∧ words.2.2 = r ∧
      words.2.1.length ≤ 67108864 * (76032 * w.tail.length +
        (396 * bits (machineLeft M) + 760320*n + 123552) + 1) ∧
      (halt ↔ ∃ (t : Nat) (Y : Int), ∀ j : Fin 137539656746,
        Rule54.steps t row (Y+j.val) = ShortLiteral.target j) ∧
      (halt ↔ ∃ (t : Nat) (X : Int), ∀ p ∈ Short.probes,
        Rule54.steps t row (X+p.1) = p.2) :=
  tape_for M i ShortLiteral.target (literal_occurrence M)

end Detector.Combined
#check Detector.Combined.tape_both
