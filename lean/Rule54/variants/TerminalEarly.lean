import Variant.TerminalHalting
import Variant.SingleDirect
import Variant.UnrestrictedWords
open Rule54Lean Detector

/-! The interpreter with the changed production. Only this production
differs from upstream's program. The left tail contains the program, and the
middle has the length of the original configuration. -/
namespace Detector.Early
open SourceMachine Unrestricted

/-- On the row of the changed program a word of 304 cells occurs if and only
if the machine halts, and then exactly once. -/
theorem word {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    let row := (encoded M z).read
    let halt := ∃ k, Tag.StopsIn (U15Universal.sourceStep M) k z
    (halt ↔ ∃ (t : Nat) (X : Int), ∀ j : Fin 304,
      Rule54.steps t row (X+j.val) = Terminal.target j) ∧
    (halt → ∃ (t : Nat) (X : Int), 4 ∣ t ∧ 4 ∣ X ∧ ∀ (t' : Nat) (X' : Int),
      (∀ j : Fin 304, Rule54.steps t' row (X'+j.val) = Terminal.target j) ↔ t' = t ∧ X' = X) := by
  intro row halt
  have iff : halt ↔ ∃ j, signal (Bank.pop
      (Stations.seed 0 (UniversalCheckpoint.initialTape M z)) j) := by
    simpa only [← compiled] using EarlyMarker.halting M z
  have one : ∃ i, ∀ j, signal (Bank.pop
      (Stations.seed 0 (UniversalCheckpoint.initialTape M z)) j) → j = i := by
    simpa only [← compiled] using EarlyMarker.single M z
  have h := Terminal.decides 0 (UniversalCheckpoint.initialTape M z) iff one
    304 (by decide) (by decide)
  have e (t : Nat) (X : Int) : (∀ j : Fin 304,
      Rule54.steps t row (X+j.val) = Terminal.target j) ↔ ∀ j : Nat, j < 304 →
      Rule54.steps t (Stations.bit 0 (UniversalCheckpoint.initialTape M z)) (X+j) =
        Terminal.cellAt j := by
    unfold row
    rw [read_encoded]
    exact ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j.val j.isLt⟩
  simp only [e]
  exact h

end Detector.Early
#check @Detector.Early.word
