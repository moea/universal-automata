import LoaderPrinter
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

private theorem periods_nonempty (a : CA.Weak.Words) :
    a.spatial.1 ≠ [] ∧ a.spatial.2.2 ≠ [] := by
  constructor <;> apply List.ne_nil_of_length_pos <;>
    simp only [CA.Weak.Words.spatial,List.length_reverse,List.length_ofFn,Nat.succ_pos]

private theorem fixed_periods (seed : List Bool → List Bool) (ne : ∀ w, seed w ≠ []) :
    ∃ l r : List Bool, l ≠ [] ∧ r ≠ [] ∧ ∀ w,
      (CA.Weak.queueWords (seed w)).spatial.1 = l ∧
      (CA.Weak.queueWords (seed w)).spatial.2.2 = r := by
  obtain ⟨l,_,r,_,_,layout⟩ := CA.Weak.PrintLayout.decomposition
  have periods (w : List Bool) :
      (CA.Weak.queueWords (seed w)).spatial.1 = l ∧
      (CA.Weak.queueWords (seed w)).spatial.2.2 = r := by
    cases he : seed w with
    | nil => exact False.elim (ne w he)
    | cons b bs =>
      exact ⟨congrArg Prod.fst (layout b bs), congrArg (fun x => x.2.2) (layout b bs)⟩
  have h := periods_nonempty (CA.Weak.queueWords (seed []))
  rw [(periods []).1,(periods []).2] at h
  exact ⟨l,r,h.1,h.2,periods⟩

/-- A single tape transducer prints both fixed periods and a linearly
bounded middle. The two tests use exactly that row, but choose their
observation times and translations independently. -/
theorem tape_both {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    ∃ f, TM.TuringLogspace f ∧ ∃ l r : List Bool, l ≠ [] ∧ r ≠ [] ∧
      ∀ w : List Bool, f w = packet (encoded M (i,inputTape w)).spatial ∧
      let words := unpack (f w)
      let row := (CA.Weak.Words.restore words).read
      let halt := ∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape w)
      words.1 = l ∧ words.2.2 = r ∧
      words.2.1.length ≤ 67108864 * (76032 * w.tail.length +
        (396 * bits (machineLeft M) + 760320*n + 123552) + 1) ∧
      (halt ↔ ∃ (t : Nat) (Y : Int), ∀ j : Fin 7114177158185,
        Rule54.steps t row (Y+j.val) = Literal.target j) ∧
      (halt ↔ ∃ (t : Nat) (X : Int), ∀ p ∈ Short.probes,
        Rule54.steps t row (X+p.1) = p.2) := by
  obtain ⟨l,r,hl,hr,periods⟩ := fixed_periods (inputSeed M i) (seed_nonempty M i)
  refine ⟨fun w => packet (encoded M (i,inputTape w)).spatial,
    (tape_words M i).2.2.2,l,r,hl,hr,fun w => ⟨rfl,?_⟩⟩
  dsimp only
  rw [unpack_packet, CA.Weak.Words.restore_spatial]
  refine ⟨(periods w).1,(periods w).2,?_,literal_occurrence M (i,inputTape w),?_⟩
  · simpa only [CA.Weak.Words.spatial,List.length_ofFn,inputTape,List.length_nil,Nat.zero_add]
      using middle_linear M (i,inputTape w)
  · rw [read_encoded]
    exact Short.eight M (i,inputTape w)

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
#check Detector.Unrestricted.literal_occurrence
#check Detector.Loader.tape_words
#check Detector.Loader.tape_both
#check Detector.Loader.tape_serialized
#check Detector.Loader.tape_eight
