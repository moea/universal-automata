import Variant.Program
import PlanarSource

/-! The compact program has a different number of slots from the
ordinary compiler. Compute both affine coefficients for this program. -/
namespace Compact.Detector.Program

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem offsets : bank.offset 396 = 56933154 ∧ bank.offset 98 = 20864914 := by
  rw [slots_ok, slots_ok]
  decide +kernel

theorem coordinate (j : Int) :
    4 * _root_.Detector.origin (bank.slot j) + 3 = CA.Weak.PlanarSource.origin j := by
  rw [Bank.slot,offsets.1,offsets.2]
  unfold _root_.Detector.origin Rule54Lean.Layout.P CA.Weak.PlanarSource.origin
  omega

end Compact.Detector.Program
