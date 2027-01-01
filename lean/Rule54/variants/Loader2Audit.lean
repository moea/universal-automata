import TwoPrinter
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

/-- Both counters are loaded from binary digits. A single tape transducer
prints both fixed periods and a middle whose length is linear in the two
tape rays and in the length of the machine's left ray. The two tests use exactly that row, but choose their
observation times and translations independently. -/
theorem tape_both {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    ∃ f, TM.TuringLogspace f ∧ ∃ l r : List Bool, l ≠ [] ∧ r ≠ [] ∧
      ∀ w : List Bool, f w = packet (encoded M (i,inputTape w)).spatial ∧
      let words := unpack (f w)
      let row := (CA.Weak.Words.restore words).read
      let halt := ∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape w)
      words.1 = l ∧ words.2.2 = r ∧
      words.2.1.length ≤ 67108864 * (152064 * w.tail.length +
        (3168 * (machineLeft M).length + 1520640*n + 245124) + 1) ∧
      (halt ↔ ∃ (t : Nat) (Y : Int), ∀ j : Fin 7114177158185,
        Rule54.steps t row (Y+j.val) = Literal.target j) ∧
      (halt ↔ ∃ (t : Nat) (X : Int), ∀ p ∈ Short.probes,
        Rule54.steps t row (X+p.1) = p.2) :=
  tape_for M i Literal.target (literal_occurrence M)

/-- The tape machine starts blank. After decoding its exact transcript,
the unrestricted occurrence test on elementary Rule 54 detects halting. -/
theorem tape_serialized {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    ∃ f, TM.TuringLogspace f ∧ ∀ w : List Bool,
      (∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape w)) ↔
      ∃ (t : Nat) (Y : Int), ∀ j : Fin 7114177158185,
        Rule54.steps t (CA.Weak.Words.restore (unpack (f w))).read (Y+j.val) = Literal.target j := by
  obtain ⟨f,hf,_,_,_,_,h⟩ := tape_both M i
  exact ⟨f,hf,fun w => (h w).2.2.2.2.1⟩

/-- The same compact input and a fixed eight-site test, with no
restriction on the position or the elementary time of observation. -/
theorem tape_eight {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    ∃ f, TM.TuringLogspace f ∧ ∀ w : List Bool,
      (∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape w)) ↔
      ∃ (t : Nat) (X : Int), ∀ p ∈ Short.probes,
        Rule54.steps t (CA.Weak.Words.restore (unpack (f w))).read (X+p.1) = p.2 := by
  obtain ⟨f,hf,_,_,_,_,h⟩ := tape_both M i
  exact ⟨f,hf,fun w => (h w).2.2.2.2.2⟩

end Detector.Loader
#check Detector.Loader.middle_linear
#check Detector.Loader.middle_exact
#check Detector.Unrestricted.literal_occurrence
#check Detector.Loader.tape_words
#check Detector.Loader.tape_both
#check Detector.Loader.tape_serialized
#check Detector.Loader.tape_eight
