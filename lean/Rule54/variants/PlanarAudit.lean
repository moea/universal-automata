import PlanarLogspace
import Lean.Util.CollectAxioms

#check CA.Weak.Planar.Both
#check CA.Weak.Planar.bound
#check CA.Weak.Planar.finite_bound
#check CA.Weak.Planar.Filled
#check CA.Weak.Planar.pair_exact
#check CA.Weak.Planar.filled_bound
#check CA.Weak.Planar.filled_finite_bound

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000
run_cmd do
  let names := #[
    ``Compact.Detector.Program.offsets, ``Compact.Detector.Program.coordinate,
    ``Compact.Alignment.source, ``Compact.Alignment.printed,
    ``Compact.Alignment.printed_display, ``Compact.Alignment.valid,
    ``CA.Weak.Planar.window, ``CA.Weak.Planar.intrinsic, ``CA.Weak.Planar.pair,
    ``CA.Weak.Planar.window_filled, ``CA.Weak.Planar.intrinsic_filled, ``CA.Weak.Planar.pair_filled,
    ``CA.Weak.Planar.pair_exact, ``CA.Weak.ObserverCounts.cumulative,
    ``CA.Weak.Planar.filled_bound, ``CA.Weak.Planar.filled_finite_bound,
    ``CA.Weak.Planar.bound, ``CA.Weak.Planar.finite_bound]
  let (_, s) := ((names.forM CollectAxioms.collect).run (← getEnv)).run {}
  for ax in s.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Planar axioms: {s.axioms}"
