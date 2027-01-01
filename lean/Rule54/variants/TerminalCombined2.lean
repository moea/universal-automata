import TwoPrinter
import Variant.TerminalHalting
import Variant.SingleCompact
open Rule54Lean Detector Detector.Unrestricted

/-! The two-counter program with the changed production. -/
namespace Detector.Combined
open SourceMachine Loader

/-- The two tails are fixed before the machine. For every machine and state
one logspace transducer prints a row between these tails on which a word of
304 cells occurs, at any place and at any elementary step, if and only if the
machine halts on the input. It then occurs exactly once. -/
theorem tape_word : ∃ l r : List Bool, l ≠ [] ∧ r ≠ [] ∧
    ∀ (n : Nat) (M : Tag.Machine (Fin n)) (i : Fin n), ∃ f, TM.TuringLogspace f ∧
      ∀ w : List Bool, f w = packet (encoded M (i,inputTape w)).spatial ∧
      let words := unpack (f w)
      let row := (CA.Weak.Words.restore words).read
      let halt := ∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape w)
      words.1 = l ∧ words.2.2 = r ∧
      words.2.1.length ≤ 67108864 * (152064 * w.tail.length +
        (3168 * (machineLeft M).length + 1520640*n + 245124) + 1) ∧
      (halt ↔ ∃ (t : Nat) (X : Int), ∀ j : Fin 304,
        Rule54.steps t row (X+j.val) = Terminal.target j) ∧
      (halt → ∃ (t : Nat) (X : Int), 4 ∣ t ∧ 4 ∣ X ∧ ∀ (t' : Nat) (X' : Int),
        (∀ j : Fin 304, Rule54.steps t' row (X'+j.val) = Terminal.target j) ↔
          t' = t ∧ X' = X) := by
  obtain ⟨l,r,hl,hr,all⟩ := tape_fixed
  refine ⟨l,r,hl,hr,fun n M i => ⟨fun w => packet (encoded M (i,inputTape w)).spatial,
    (tape_words M i).2.2.2,fun w => ⟨rfl,?_⟩⟩⟩
  obtain ⟨left,right,bound,row⟩ := all n M i w
  dsimp only
  have h := Terminal.decides 0 (UniversalCheckpoint.initialTape M (i,inputTape w))
    (loaded_iff M (i,inputTape w)) (Loader.Signal.single M (i,inputTape w)) 304 (by decide) (by decide)
  have e (r : Rule54.Row) (X : Int) : (∀ j : Fin 304, r (X+j.val) = Terminal.target j) ↔
      ∀ j : Nat, j < 304 → r (X+j) = Terminal.cellAt j :=
    ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j.val j.isLt⟩
  refine ⟨left,right,bound,?_⟩
  simp only [e,row]
  exact h

/-- The first 285 cells of the word are enough. -/
theorem prefixes {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) (m : Nat)
    (lo : 285 ≤ m) (hi : m ≤ 304) :
    let halt := ∃ k, Tag.StopsIn (U15Universal.sourceStep M) k z
    (halt ↔ ∃ (t : Nat) (X : Int), ∀ j : Nat, j < m →
      Rule54.steps t (encoded M z).read (X+j) = Terminal.cellAt j) ∧
    (halt → ∃ (t : Nat) (X : Int), 4 ∣ t ∧ 4 ∣ X ∧ ∀ (t' : Nat) (X' : Int),
      (∀ j : Nat, j < m → Rule54.steps t' (encoded M z).read (X'+j) = Terminal.cellAt j) ↔
        t' = t ∧ X' = X) := by
  rw [read_encoded]
  exact Terminal.decides 0 (UniversalCheckpoint.initialTape M z) (loaded_iff M z)
    (Loader.Signal.single M z) m lo hi

end Detector.Combined
#check Detector.Combined.tape_word
#check @Detector.Combined.prefixes
