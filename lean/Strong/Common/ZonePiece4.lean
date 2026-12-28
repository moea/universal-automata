import Zones
import Atlas
import HTable

/-! Each piece of the finite drawing has all its legs covered by
the certified spatial index or the checked shared time assignment. -/
namespace CA.Fabric.Path.Zones
open Table
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified12 : piece12.all (check owner atlas) = true := by decide +kernel
theorem verified13 : piece13.all (check owner atlas) = true := by decide +kernel
theorem verified14 : piece14.all (check owner atlas) = true := by decide +kernel
end CA.Fabric.Path.Zones
