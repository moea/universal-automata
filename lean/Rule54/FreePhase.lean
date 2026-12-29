import StationLookup
import Program

namespace Detector.FreePhase
open Rule54Lean Manifest Stations Program

def K : Nat := 106009
def atPhase (p : Nat) : Option Word :=
  lookup 8 1242 (lookup 8 1242 (fun _ => none) (phaseWord ((p+1)%396))) (phaseWord p) K

theorem atPhase_eq (p : Nat) :
    atPhase p = (bank.batch p ++ bank.batch ((p+1)%396))[K]? := by
  have h (w : List Bool) : lookup 8 1242 (fun _ => none) w = fun i => (stations 8 1242 w)[i]? := by
    funext i
    simpa using lookup_eq 8 1242 [] w i
  unfold atPhase
  rw [h, lookup_eq]
  rfl

def expected (p : Nat) : Word :=
  if p == 98 then subtractor 5 else if p == 92 then mask true
  else if p == 41 then mask false else subtractor 3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkCases : (List.range 152 ++ [395]).all (fun p => atPhase p == some (expected p)) = true := by
  decide +kernel
/-- All the padding phases except the last one share the same pair of batches. -/
theorem checkAll : (List.range 396).all (fun p => atPhase p == some (expected p)) = true := by
  rw [List.all_eq_true]
  intro p hp
  have h := List.all_eq_true.mp checkCases
  by_cases short : p < 152 ∨ p = 395
  · exact h p (by simpa using short)
  rw [List.mem_range] at hp
  have empty (q : Nat) (hq : 151 ≤ q) : phaseWord q = phaseWord 151 := by
    simp [phaseWord, Weighted.phaseLetter, Nat.not_lt.mpr hq]
  have same : atPhase p = atPhase 151 := by
    unfold atPhase
    rw [Nat.mod_eq_of_lt (show p + 1 < 396 by omega), empty p (by omega),
      empty (p+1) (by omega), empty ((151+1)%396) (by decide)]
  have sameExpected : expected p = expected 151 := by
    simp [expected, show p ≠ 98 by omega, show p ≠ 92 by omega, show p ≠ 41 by omega]
  rw [same, sameExpected]
  exact h 151 (by simp)

/-- Read the tenth elementary bit of a station, most significant bit first. -/
def bit9 (w : Word) : Bool := (w[2]?.getD 13).getLsbD 2

/-- Exact station and phase test, with the wrap from phase 395 to 0. -/
theorem phase_test {p : Nat} (hp : p < 396) :
    ∃ w, (bank.batch p ++ bank.batch ((p+1)%396))[106009]? = some w ∧
      (bit9 w = false ↔ p = 98) := by
  refine ⟨expected p, ?_, ?_⟩
  · refine (atPhase_eq p).symm.trans ?_
    exact eq_of_beq (List.all_eq_true.mp checkAll p (List.mem_range.mpr hp))
  · unfold expected
    by_cases h : p = 98
    · subst p; decide +kernel
    · rw [if_neg (by simpa using h : ¬(p == 98) = true)]
      split
      · exact iff_of_false (by decide +kernel) h
      · split <;> exact iff_of_false (by decide +kernel) h

end Detector.FreePhase
#print axioms Detector.FreePhase.phase_test
