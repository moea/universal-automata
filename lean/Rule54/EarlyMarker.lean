import StationLookup
import EarlyRules

/-! A single station in the modified bank identifies phase 98. -/
namespace Detector.EarlyMarker
open Rule54Lean SourceMachine Weighted Manifest Stations

def bitsAt (p : Nat) := Weighted.encode (emit earlyRules (phaseLetter p))

def expected (p : Nat) : Word := if p == 98 then subtractor 4 else subtractor 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem lookup_all :
    (List.range 396).all (fun p =>
      FreePhase.lookup 8 1242 (fun _ => none) (bitsAt p) 2049 == some (expected p)) = true := by
  decide +kernel

/-- The first bit of the third digit at station 2049 identifies phase
98. This station lies within the current batch for every phase. -/
theorem phase_test {p : Nat} (hp : p < 396) :
    ∃ w, (stations 8 1242 (bitsAt p))[2049]? = some w ∧
      ((w[2]?.getD 13).getLsbD 3 = false ↔ p = 98) := by
  refine ⟨expected p,?_,?_⟩
  · have h := eq_of_beq (List.all_eq_true.mp lookup_all p (List.mem_range.mpr hp))
    have e := FreePhase.lookup_eq 8 1242 [] (bitsAt p) 2049
    simp only [List.getElem?_nil,List.append_nil] at e
    exact e.symm.trans h
  · by_cases h : p = 98
    · subst p; decide +kernel
    · rw [expected, if_neg (by simpa using h : ¬(p == 98) = true)]
      exact iff_of_false (by decide +kernel) h

end Detector.EarlyMarker
