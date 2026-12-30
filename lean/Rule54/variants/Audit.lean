import Variant.UnrestrictedWords
import Variant.ShortDetector
import Lean.Util.CollectAxioms

#check Detector.Unrestricted.sparse
#check Detector.Unrestricted.three_words
#check Detector.Unrestricted.Short.eight

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000
run_cmd do
  let names := #[
    ``Detector.Unrestricted.bank_implementation, ``Detector.Unrestricted.bank_signal,
    ``Detector.full_geometry, ``Detector.Unrestricted.width, ``Detector.Unrestricted.support,
    ``Detector.Unrestricted.sparse, ``Detector.Unrestricted.contiguous,
    ``Detector.Unrestricted.Short.size, ``Detector.Unrestricted.Short.eight,
    ``Detector.Unrestricted.middle_length, ``Detector.Unrestricted.three_words]
  let (_, s) := ((names.forM CollectAxioms.collect).run (← getEnv)).run {}
  for ax in s.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Variant axioms: {s.axioms}"
