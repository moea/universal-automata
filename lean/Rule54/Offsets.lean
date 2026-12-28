import Program

/-! Check the phase offsets used in the fixed detector against the station program. -/
namespace Detector.Program

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem offsets : bank.offset 396 = 56897671 ∧ bank.offset 98 = 20829431 := by
  rw [slots_ok, slots_ok]
  decide +kernel
end Detector.Program
