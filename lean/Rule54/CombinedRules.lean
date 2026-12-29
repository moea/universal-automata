import EarlyRules
import LogspaceSchedule

/-! One program with both modifications. Keep the loader seed and change
the appendant only on the letter whose read already signals halting. -/
namespace Detector.Combined
open Rule54Lean Weighted

def rules : Rules := EarlyMarker.replaceHalt Loader.rules

theorem first_signal (q : Queue) :
    (∃ j, signal (run rules j q)) ↔ ∃ j, signal (run Loader.rules j q) :=
  EarlyMarker.invariant Loader.rules q

theorem emission : emit rules (phaseLetter 98) = [.real 4, .pad 1] := rfl

end Detector.Combined
