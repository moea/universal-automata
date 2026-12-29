import Variant.UnrestrictedWords
import Variant.ShortDetector
open Rule54Lean Detector Detector.Unrestricted

-- These declarations fix both the tested dynamics and the modified row.
example (p : Nat) : Stations.phaseWord p =
    Weighted.encode (Weighted.emit (EarlyMarker.replaceHalt SourceMachine.codedRules)
      (Weighted.phaseLetter p)) := rfl
example (s t) : Stations.bit s t =
    Layout.bit Stations.cycle (Weighted.encode (SourceMachine.initial s t)) := rfl
example : length = 137539656746 := by decide
example : Short.probes =
    [(-4*2049*Layout.P+8,false),(0,true),(12,false),(43,false),
     (4*gap-4,true),(4*gap,false),(4*gap+39984-7,true),(4*gap+39984+1,false)] := by decide
