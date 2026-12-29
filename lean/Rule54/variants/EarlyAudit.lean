import Variant.UnrestrictedWords
open Rule54Lean Detector Detector.Unrestricted

-- These declarations fix both the tested dynamics and the modified row.
example (p : Nat) : Stations.phaseWord p =
    Weighted.encode (Weighted.emit (EarlyMarker.replaceHalt SourceMachine.codedRules)
      (Weighted.phaseLetter p)) := rfl
example (s t) : Stations.bit s t =
    Layout.bit Stations.cycle (Weighted.encode (SourceMachine.initial s t)) := rfl
example : length = 137539656746 := by decide
