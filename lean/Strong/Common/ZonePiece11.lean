import Zones
import Atlas
import HTable

/-! Each piece of the finite drawing has all its legs covered by
the certified spatial index or the checked shared time assignment. -/
namespace CA.Fabric.Path.Zones
open Table
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified33 : piece33.all (check owner atlas) = true := by decide +kernel
theorem verified34 : piece34.all (check owner atlas) = true := by decide +kernel
theorem verified35 : piece35.all (check owner atlas) = true := by decide +kernel
end CA.Fabric.Path.Zones
