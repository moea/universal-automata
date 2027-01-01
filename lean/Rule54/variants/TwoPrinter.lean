import Variant.CommonWord
import Variant.ShortDetector
import Variant.TuringLogspace
open Rule54Lean Detector Detector.Unrestricted

namespace Detector.Loader
open SourceMachine

/-- The upper bound counts the entire explicit middle in elementary
cells. The lengths of the outer words are fixed by queueWords. -/
theorem middle_linear {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    (encoded M z).m ≤ 67108864 * (152064 * (z.2.left.length + z.2.right.length)
      + (3168 * (machineLeft M).length + 1520640*n + 245124) + 1) := by
  rw [middle_length]
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (Nat.add_le_add_right (compact_linear M z) 1))

/-- The exact middle. Its width is the least exponent whose power of two
holds both rays of the compiled tape together. -/
theorem middle_exact {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    let t := UniversalCheckpoint.initialTape M z
    (encoded M z).m = 67108864 * (1584 * 2^(width t) + 2773) - 4 ∧
    t.left.length + t.right.length ≤ 2^(width t) ∧
    ∀ k, t.left.length + t.right.length ≤ 2^k → width t ≤ k := by
  intro t
  refine ⟨?_,width_sum t,fun k hk => ?_⟩
  · rw [middle_length]
    show 67108864 * ((compact t (width t)).length + 1) - 4 = _
    rw [compact_length,Nat.add_assoc]
  · unfold width
    split
    · exact Nat.zero_le k
    · rename_i big
      have ne : t.left.length + t.right.length - 1 ≠ 0 := by omega
      have lt : t.left.length + t.right.length - 1 < 2^k := by omega
      have := (Nat.log2_lt ne).mpr lt
      omega

/-- The separate words and their self-delimiting serialization are
printable by conventional transducers with a single work tape. -/
theorem tape_words {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    TapeThree (fun w => encoded M (i,inputTape w)) :=
  tape_compact M i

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

/-- The printer proof is shared by both markers. The bank-specific
obligation is the unrestricted occurrence equivalence for its literal word. -/
theorem tape_for {n k : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) (bitsAt : Fin k → Bool)
    (occurs : ∀ z : Fin n × Tape,
      (∃ t, Tag.StopsIn (U15Universal.sourceStep M) t z) ↔
      ∃ (t : Nat) (Y : Int), ∀ j : Fin k,
        Rule54.steps t (encoded M z).read (Y+j.val) = bitsAt j) :
    ∃ f, TM.TuringLogspace f ∧ ∃ l r : List Bool, l ≠ [] ∧ r ≠ [] ∧
      ∀ w : List Bool, f w = packet (encoded M (i,inputTape w)).spatial ∧
      let words := unpack (f w)
      let row := (CA.Weak.Words.restore words).read
      let halt := ∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape w)
      words.1 = l ∧ words.2.2 = r ∧
      words.2.1.length ≤ 67108864 * (152064 * w.tail.length +
        (3168 * (machineLeft M).length + 1520640*n + 245124) + 1) ∧
      (halt ↔ ∃ (t : Nat) (Y : Int), ∀ j : Fin k,
        Rule54.steps t row (Y+j.val) = bitsAt j) ∧
      (halt ↔ ∃ (t : Nat) (X : Int), ∀ p ∈ Short.probes,
        Rule54.steps t row (X+p.1) = p.2) := by
  obtain ⟨l,r,hl,hr,periods⟩ := fixed_periods (inputSeed M i) (seed_nonempty M i)
  refine ⟨fun w => packet (encoded M (i,inputTape w)).spatial,
    (tape_words M i).2.2.2,l,r,hl,hr,fun w => ⟨rfl,?_⟩⟩
  dsimp only
  rw [unpack_packet, CA.Weak.Words.restore_spatial]
  refine ⟨(periods w).1,(periods w).2,?_,occurs (i,inputTape w),?_⟩
  · simpa only [CA.Weak.Words.spatial,List.length_ofFn,inputTape,List.length_nil,Nat.zero_add]
      using middle_linear M (i,inputTape w)
  · rw [read_encoded]
    exact Short.eight M (i,inputTape w)

/-- The two outer words do not depend on the machine either. -/
theorem tape_fixed : ∃ l r : List Bool, l ≠ [] ∧ r ≠ [] ∧
    ∀ (n : Nat) (M : Tag.Machine (Fin n)) (i : Fin n) (w : List Bool),
      let words := unpack (packet (encoded M (i,inputTape w)).spatial)
      words.1 = l ∧ words.2.2 = r ∧
      words.2.1.length ≤ 67108864 * (152064 * w.tail.length +
        (3168 * (machineLeft M).length + 1520640*n + 245124) + 1) ∧
      (CA.Weak.Words.restore words).read =
        Stations.bit 0 (UniversalCheckpoint.initialTape M (i,inputTape w)) := by
  obtain ⟨l,_,r,_,_,layout⟩ := CA.Weak.PrintLayout.decomposition
  have h := periods_nonempty (CA.Weak.queueWords [true])
  rw [layout] at h
  refine ⟨l,r,h.1,h.2,fun n M i w => ?_⟩
  dsimp only
  rw [unpack_packet, CA.Weak.Words.restore_spatial]
  have periods : (encoded M (i,inputTape w)).spatial.1 = l ∧
      (encoded M (i,inputTape w)).spatial.2.2 = r := by
    change (CA.Weak.queueWords (inputSeed M i w)).spatial.1 = l ∧
      (CA.Weak.queueWords (inputSeed M i w)).spatial.2.2 = r
    cases he : inputSeed M i w with
    | nil => exact (seed_nonempty M i w he).elim
    | cons b bs => rw [layout]; exact ⟨rfl,rfl⟩
  refine ⟨periods.1,periods.2,?_,read_encoded M (i,inputTape w)⟩
  simpa only [CA.Weak.Words.spatial,List.length_ofFn,inputTape,List.length_nil,Nat.zero_add]
    using middle_linear M (i,inputTape w)

end Detector.Loader
