import Orbit
import Rule54Lean.Stations

/-! The detector uses the original station program. Calculate its two offsets
without evaluating the physical station pictures. -/
namespace Detector.Program
open Rule54Lean Manifest Stations

def bank : Bank where
  batch p := stations 8 1242 (phaseWord p)
  positive p := stations_nonempty (phase_word_nonempty p)

theorem header (p : Nat) : (bank.batch p).head? = some (subtractor 3) := by
  have h := phase_word_nonempty p
  change (stations 8 1242 (phaseWord p)).head? = _
  cases e : phaseWord p with
  | nil => contradiction
  | cons b bs => cases b <;> rfl

/-- Count slots without allocating the entire bank. -/
def count (d low : Nat) : List Bool → Nat
  | [] => 0
  | bit :: rest =>
    let next := d + Native.weight bit
    let h := if rest.isEmpty then 2 else 6
    (low - Native.base bit)/3 + 2 + count next (1241-h-next) rest

theorem count_ok (w : List Bool) (d low : Nat) :
    (stations d low w).length = count d low w := by
  have red (n : Nat) : (charges n).length = n/3 := by
    unfold charges
    split
    · simp; omega
    · rw [List.length_append,List.length_replicate,List.length_singleton]; omega
  induction w generalizing d low with
  | nil => rfl
  | cons b bs ih => simp [stations, count, red, ih]; omega

def slots (p : Nat) := ((List.range p).map fun k => count 8 1242 (phaseWord k)).sum

theorem slots_ok (p : Nat) : bank.offset p = (slots p : Int) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have h : bank.offset (p+1) = bank.offset p + (bank.batch p).length := by
      simp [Bank.offset,Bank.leading,List.range_succ]
    rw [h,ih]
    change (slots p:Int) + ((stations 8 1242 (phaseWord p)).length:Int) = _
    rw [count_ok]
    simp [slots,List.range_succ]

end Detector.Program
