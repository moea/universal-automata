import PlanarLogspace
import Lean.Util.CollectAxioms

#check CA.Weak.Planar.Both
#check CA.Weak.Planar.bound
#check CA.Weak.Planar.finite_bound

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000
run_cmd do
  let names := #[
    ``Compact.Detector.Program.offsets, ``Compact.Detector.Program.coordinate,
    ``Compact.Alignment.source, ``Compact.Alignment.printed,
    ``CA.Weak.Planar.window, ``CA.Weak.Planar.intrinsic, ``CA.Weak.Planar.pair,
    ``CA.Weak.Planar.bound, ``CA.Weak.Planar.finite_bound]
  let (_, s) := ((names.forM CollectAxioms.collect).run (← getEnv)).run {}
  for ax in s.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Planar axioms: {s.axioms}"
