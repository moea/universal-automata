import LogspaceLoader
import FreePhase

/-! The loader uses its own periodic bank. Verify its distinguishing bit
directly from its new production table, including the 395-to-0 wrap. -/
namespace Detector.Loader
open Rule54Lean Manifest Stations
open FreePhase (K lookup lookup_eq expected bit9)

def appendant (p : Nat) :=
  Weighted.encode (Weighted.emit rules (Weighted.phaseLetter p))

def bank : Bank where
  batch p := stations 8 1242 (appendant p)
  positive p := by
    apply stations_nonempty
    obtain ⟨w,h⟩ := Weighted.appendant_ends rules (Weighted.phaseLetter p)
    unfold appendant
    rw [h]
    simp

private def atPhase (p : Nat) : Option Word :=
  lookup 8 1242 (lookup 8 1242 (fun _ => none) (appendant ((p+1)%396))) (appendant p) K

private theorem atPhase_eq (p : Nat) :
    atPhase p = (bank.batch p ++ bank.batch ((p+1)%396))[K]? := by
  have h (w : List Bool) : lookup 8 1242 (fun _ => none) w = fun i => (stations 8 1242 w)[i]? := by
    funext i
    simpa using lookup_eq 8 1242 [] w i
  unfold atPhase
  rw [h, lookup_eq]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkCases : (List.range 151 ++ [395]).all
    (fun p => atPhase p == some (expected p)) = true := by
  decide +kernel

/-- At offset 106009 the new bank has the same station as the original
for every phase, even when the offset continues into the next batch. -/
theorem same_probe {p : Nat} (hp : p < 396) :
    (bank.batch p ++ bank.batch ((p+1)%396))[106009]? =
      (Program.bank.batch p ++ Program.bank.batch ((p+1)%396))[106009]? := by
  have h : atPhase p = FreePhase.atPhase p := by
    by_cases active : p < 151 ∨ p = 395
    · have a := eq_of_beq (List.all_eq_true.mp checkCases p (by simpa using active))
      have b := eq_of_beq (List.all_eq_true.mp FreePhase.checkAll p (List.mem_range.mpr hp))
      exact a.trans b.symm
    · have padding (q : Nat) (hq : 151 ≤ q) : appendant q = phaseWord q := by
        simp only [appendant,phaseWord,Weighted.phaseLetter,dif_neg (Nat.not_lt.mpr hq)]
        rfl
      unfold atPhase FreePhase.atPhase
      rw [Nat.mod_eq_of_lt (show p+1 < 396 by omega), padding p (by omega), padding (p+1) (by omega)]
  rw [atPhase_eq,FreePhase.atPhase_eq] at h
  exact h

theorem phase_test {p : Nat} (hp : p < 396) :
    ∃ w, (bank.batch p ++ bank.batch ((p+1)%396))[106009]? = some w ∧
      (bit9 w = false ↔ p = 98) := by
  rw [same_probe hp]
  exact FreePhase.phase_test hp

#print axioms phase_test
end Detector.Loader
