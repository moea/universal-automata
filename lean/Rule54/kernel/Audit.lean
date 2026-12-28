import Normaliser
import ProbeFacts
import Universal.Stripe81.Two
import Box
import CookTransfer
import Cone
import Rule54WeakUniversality
import Offsets
import BandTransfer
import BandCount
import UniversalCount
import Lean.Util.CollectAxioms

#check CA.Weak.census_bound
#check CA.Weak.unconditional_bound
#check CA.Band.extra
#check Detector.Counts.band_count
#check CA.Weak.separation
#check CA.Weak.lower_bound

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
    ``Census.Normaliser.all_prefixes, ``Census.Normaliser.phase98,
    ``Census.ProbeFacts.sample, ``Census.ProbeFacts.blank, ``Census.ProbeFacts.direction,
    ``Census.ProbeFacts.candidate, ``Census.ProbeFacts.grid, ``Census.ProbeFacts.positive,
    ``Census.ProbeFacts.first_writer, ``Census.ProbeFacts.returning_writer,
    ``Census.ProbeFacts.rejected_empty,
    ``Detector.Program.offsets, ``Detector.rule54_grid_range, ``Detector.Window.sample, ``Detector.Window.valid,
    ``Detector.rule54_fixed_grid, ``Detector.full_geometry, ``Detector.nine_fixed_grid,
    ``Detector.nine_weak, ``Detector.exchanged, ``Detector.Periodic.additional,
    ``Detector.Pairs.additional, ``Detector.Pairs.total, ``Detector.Pairs.numbered,
    ``CA.Weak.queue_agrees, ``Detector.Counts.fixed_counts,
    ``CA.Band.step, ``CA.Band.orbit, ``CA.Band.all_cases, ``CA.Band.advance,
    ``CA.Band.readout, ``CA.Band.agrees, ``CA.Band.bounded_change,
    ``CA.Band.detects, ``CA.Band.extra, ``Detector.Counts.band_count,
    ``Detector.Counts.TwoStep.more, ``Detector.Counts.TwoStep.total,
    ``CA.Stripe.Two.readout, ``CA.Stripe.Two.runs, ``CA.Stripe.Two.exchanged, ``CA.Weak.circuit,
    ``Detector.Counts.confined, ``CA.Weak.Staggered.certified, ``CA.Weak.Staggered.full_read, ``CA.Weak.Staggered.count,
    ``Detector.Counts.catalogue, ``Detector.Counts.extended, ``Detector.Counts.comparison, ``Detector.Counts.box,
    ``CA.Strip54.geometry_counts, ``CA.Strip54.strip_conditions, ``CA.Strip54.timing_conditions,
    ``CA.Strip54.Cone.four_ticks, ``CA.even_931, ``CA.Weak.strip, ``CA.Weak.strip931, ``CA.Weak.strip3156_universal,
    ``CA.R252Tiles.runs, ``CA.R252Tiles.binary_cross,
    ``CA.R252Tiles.universal252, ``CA.R252Tiles.universal3087,
    ``CA.R453.universal453, ``CA.R453.universal1739,
    ``CA.R461.universal461, ``CA.R461.universal1227, ``CA.table_A, ``CA.theorem_A_all,
    ``CA.Weak.Staggered.valid, ``CA.Weak.Staggered.sample, ``CA.Weak.Staggered.universal,
    ``CA.Weak.Staggered.Double.valid, ``CA.Weak.Staggered.Double.sample,
    ``CA.Weak.Staggered.Double.universal, ``CA.Weak.staggered_counts,
    ``CA.Stripe.rule81, ``CA.Stripe.rule1887, ``CA.Stripe.rule81_54, ``CA.Stripe.rule1887_54,
    ``CA.Tower.Valid.runs, ``CA.runs54_of_tower, ``CA.Weak.circuit54, ``CA.Weak.circuits,
    ``CA.Weak.circuits_exchange, ``CA.Weak.all_towers54, ``CA.PairTile.two,
    ``CA.Direct110.orbit, ``CA.Direct110.injective, ``CA.Direct110.sample, ``CA.Direct110.exchange_orbit,
    ``CA.Direct110.Shield.orbit, ``CA.Direct110.Shield.sample, ``CA.Weak.strip110_outside,
    ``CA.Weak.strip110_read, ``CA.Weak.strip110_universal, ``CA.Weak.separation,
    ``CA.Weak.rule54_bound, ``CA.Weak.census_bound, ``CA.Weak.unconditional_bound, ``CA.Weak.lower_bound]
  let env ← getEnv
  for n in names do
    unless (env.checked.get.find? n).isSome do throwError "Missing declaration {n}"
    IO.println s!"Auditing {n}"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Combined axioms: {s.axioms}"
