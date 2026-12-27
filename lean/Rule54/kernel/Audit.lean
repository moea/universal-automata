import Cone
import Rule54WeakUniversality
import Counts
import UniversalCount
import Lean.Util.CollectAxioms

/- Use the same dependency collector as #print axioms. Sharing its visited set
   lets us audit the entire family in one traversal of all 56 proof batches. -/
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000
run_cmd do
  let names := #[
    ``Rule54Lean.KernelReplay.all_collisions,
    ``Rule54Lean.WeakUniversality.simulation_iff,
    ``Rule54Lean.WeakUniversality.halting_observation,
    ``Rule54Lean.WeakUniversality.halting_iff,
    ``Rule54Lean.WeakUniversality.infinite_run,
    ``Rule54Lean.WeakUniversality.simulated_at_clock,
    ``Rule54Lean.WeakUniversality.weak_universality,
    ``Rule54Lean.WeakUniversality.rule54_simulates,
    ``Rule54Lean.UniversalCheckpoint.common_tails,
    ``Detector.rule54_grid_range, ``Detector.Window.sample, ``Detector.Window.valid,
    ``Detector.rule54_fixed_grid, ``Detector.full_geometry, ``Detector.nine_fixed_grid,
    ``Detector.nine_weak, ``Detector.exchanged, ``Detector.Periodic.additional,
    ``Detector.Pairs.additional, ``Detector.Pairs.total, ``Detector.Pairs.numbered,
    ``Detector.Counts.catalogue, ``Detector.Counts.comparison, ``Detector.Counts.box,
    ``CA.Strip54.geometry_counts, ``CA.Strip54.strip_conditions,
    ``CA.Strip54.Cone.four_ticks, ``CA.even_931, ``CA.Weak.strip, ``CA.Weak.strip931, ``CA.Weak.strip3156_universal,
    ``CA.R453.universal453, ``CA.R453.universal1739,
    ``CA.R461.universal461, ``CA.R461.universal1227, ``CA.table_A, ``CA.theorem_A_all,
    ``CA.Weak.Staggered.valid, ``CA.Weak.Staggered.sample, ``CA.Weak.Staggered.universal,
    ``CA.Weak.Staggered.Double.valid, ``CA.Weak.Staggered.Double.sample,
    ``CA.Weak.Staggered.Double.universal, ``CA.Weak.staggered_counts,
    ``CA.Weak.rule54_bound, ``CA.Weak.unconditional_bound, ``CA.Weak.lower_bound]
  let env ← getEnv
  for n in names do
    unless (env.checked.get.find? n).isSome do throwError "Missing declaration {n}"
    IO.println s!"Auditing {n}"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Combined axioms: {s.axioms}"
