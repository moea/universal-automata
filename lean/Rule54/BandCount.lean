import Counts
import BandTables

/-! BandTransfer adds 32 classes to the original 50 in the grid count.
For unrestricted occurrence, CA.Weak.sparse_finite_bound in SparseCount checks
the test and finite disagreement together for all 82 classes. -/
namespace Detector.Counts
open CA CA.Weak

def additions := Band.casesList.flatMap Band.Code.hosts
def bandStarts := fixedStarts ++ additions

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem band_count :
    additions.length = 32 ∧ (withExchanges additions).length = 54 ∧
    (∀ n ∈ additions, n ∈ extra) ∧
    bandStarts.length = 82 ∧ (withExchanges bandStarts).length = 152 ∧
    (bandStarts.map Strip54.representative).Nodup ∧ (withExchanges bandStarts).Nodup ∧
    (∀ n ∈ bandStarts, n ∈ allRules) ∧ (bandStarts.filter bounded).length = 42 ∧
    (bandStarts.filter fun n => !bounded n && (n == 453 || n == 461)) = [453, 461] ∧
    (bandStarts.filter fun n => !bounded n && n != 453 && n != 461).length = 38 ∧
    ((withExchanges bandStarts).filter bounded).length = 80 ∧
    ((withExchanges bandStarts).filter fun n => !bounded n).length = 72 ∧
    ((withExchanges bandStarts).filter fun n => !bounded n &&
      n != 453 && n != 461 && n != 1739 && n != 1227).length = 68 := by
  decide +kernel

end Detector.Counts
