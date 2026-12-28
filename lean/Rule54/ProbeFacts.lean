import Offsets
import ReadPhase
/-! Checked local facts for the proposed one-probe observation. -/
namespace Census.ProbeFacts
open Rule54 Rule54Lean Manifest Detector

theorem sample (x : BRow) (p : Int) :
    ungroup x (4*p - 6) = (x (p-2)).getLsbD 1 := by
  rw [ungroup, show (4*p-6)/4 = p-2 by omega, show (4*p-6)%4 = 2 by omega]
  rfl

theorem blank (d : Nibble) (h : d ∈ [1,4,5,12,13]) : d.getLsbD 1 = false := by
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide

theorem direction (a b : Bool) :
    (Rule54.east a b).getLsbD 1 = false ∧ (Rule54.west b).getLsbD 1 = false := by
  cases a <;> cases b <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem candidate :
    (Rule54Lean.Stations.phaseWord 98).take 2 = [false,false] ∧
    (Program.bank.batch 98)[413]? = some (hex "c7ee1" ++ Manifest.T 2) ∧
    (Program.bank.batch 98)[414]? = some (term false 14) ∧
    (Program.bank.batch 98)[415]? = some (subtractor 3) := by decide +kernel

theorem grid (j : Int) : Program.bank.slot j - 413 = -20829431 - 413 - j*56897671 := by
  rw [Bank.slot,Program.offsets.1,Program.offsets.2]
  omega

theorem positive (j : Int) (h : j < 0) : 36067827 ≤ Program.bank.slot j - 413 := by
  rw [grid]
  omega

open Rule54Lean.Encounters

private theorem size : ceilPow 1152 = 2048 := by
  have lo : 10 ≤ Nat.log2 1151 := (Nat.le_log2 (by decide : 1151 ≠ 0)).mpr (by decide)
  have hi : Nat.log2 1151 < 11 := (Nat.log2_lt (by decide : 1151 ≠ 0)).mpr (by decide)
  unfold ceilPow
  rw [show 1152 - 1 = 1151 by decide, show Nat.log2 1151 = 10 by omega]

theorem first_writer (x : Bool) :
    let w := writerF false 8 6 (if x then 1 else 0)
    w.ticks = 2048 ∧ w.before = [(0,hex "c7ee1" ++ T 2), (288,B (if x then 9 else 1))] := by
  cases x <;> exact ⟨size, rfl⟩

theorem returning_writer (x : Bool) :
    let w := writerF false 8 6 (if x then 5 else 4)
    let reply := if x then run 1 24 else run 1 54 ++ run 13 8 ++ hex "1d1"
    w.ticks = 2048 ∧ w.before = [(0,T 2), (-288, Manifest.east reply)] ∧
    (markAt (written 0 false) w).atPos = 5 := by
  cases x <;> exact ⟨size, rfl, rfl⟩

theorem rejected_empty :
    (markAt (written 0 false) (writerF false 8 6 4)).new = [] := by decide +kernel

end Census.ProbeFacts
