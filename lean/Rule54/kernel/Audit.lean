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
import Diamond
import GridDecision
import UniversalCount
import UnrestrictedDirect
import ShortDetector
import Logspace
import LogspaceSize
import LogspacePascal
import LogspaceLower
import LogspaceMachine
import TuringLogspace
import TuringLower
import UnrestrictedIntrinsic
import FourCells
import Unrestricted110
import UnrestrictedWords
import CommonWord
import LogspacePhase
import EarlyMarker
import SparsePattern
import CircuitStamp
import CircuitWire
import Lean.Util.CollectAxioms

#check CA.Weak.three_grid_bound
#check CA.Weak.census_bound
#check CA.Weak.unconditional_bound
#check CA.Band.extra
#check Detector.Counts.band_count
#check Detector.Counts.Diamond.total
#check Detector.Counts.Diamond.covered
#check CA.FiniteOrbit.semidecide
#check Detector.Counts.Diamond.decisions
#check Detector.Counts.Diamond.not_strong
#check CA.Weak.separation
#check CA.Weak.lower_bound
#check Detector.Unrestricted.Short.eight
#check Detector.Unrestricted.sparse
#check Detector.Unrestricted.contiguous
#check CA.Weak.Occurrence.unrestricted
#check CA.Weak.Alarm.periodic
#check Detector.Unrestricted.literal_occurrence
#check CA.Weak.FourCells.four
#check CA.Weak.FourCells.four_aligned
#check CA.Weak.Unrestricted110.unrestricted
#check Detector.Loader.print_compact
#check Detector.InputSize.no_small_printer
#check Detector.Loader.Printable.to_turing
#check Detector.Loader.tape_compact
#check Detector.InputSize.not_turing_logspace

/- Use the same dependency collector as #print axioms. Sharing its visited set
   lets us audit the entire family in one traversal of all 56 proof batches. -/
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000
run_cmd do
  let names := #[
    ``Detector.Unrestricted.batch_literal, ``Detector.Unrestricted.batch_length,
    ``Detector.Unrestricted.padded_literal, ``Detector.Unrestricted.target_literal,
    ``Detector.Unrestricted.literal_occurrence,
    ``Detector.Unrestricted.bank_implementation, ``Detector.Unrestricted.bank_signal,
    ``Detector.BankModel.phase98, ``Detector.BankModel.first_signal,
    ``Detector.BankModel.long_target, ``Detector.BankModel.short_target,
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
    ``Detector.Bank.detect, ``Detector.halting_iff, ``CA.Weak.probe_hit,
    ``Detector.Bank.View, ``Detector.Bank.Geometry, ``Detector.coast_all, ``Detector.audit_route,
    ``Detector.CrossingDuring, ``Detector.indexed_crossing,
    ``Detector.first_debit, ``Detector.classify, ``Detector.prefix_all, ``Detector.geometry,
    ``Detector.rule54_fixed_grid, ``Detector.full_geometry, ``Detector.nine_fixed_grid,
    ``Detector.Unrestricted.Short.size, ``Detector.Unrestricted.Short.supported,
    ``Detector.Unrestricted.Short.sound, ``Detector.Unrestricted.Short.complete, ``Detector.Unrestricted.Short.eight,
    ``Detector.Unrestricted.sparse, ``Detector.Unrestricted.contiguous, ``Detector.Unrestricted.width,
    ``Detector.FreePhase.phase_test, ``CA.Weak.Occurrence.direct, ``CA.Weak.Occurrence.unrestricted,
    ``Detector.InputSize.middle_lower, ``Detector.Loader.table, ``Detector.Loader.step_fold,
    ``Detector.Loader.initial_sweep, ``Detector.Loader.double_sweep, ``Detector.Loader.release_sweep,
    ``Detector.Loader.initial_word, ``Detector.Loader.planned_input, ``Detector.Loader.planned_length,
    ``Detector.Loader.compact_linear, ``Detector.Loader.pascal_loop, ``Detector.Loader.pascal_short,
    ``CA.Weak.PrintLayout.decomposition, ``Detector.Loader.generates_layout, ``Detector.Loader.printable_compact,
    ``CA.Weak.Words.restore_spatial, ``Detector.Loader.unpack_packet,
    ``Detector.Loader.Execution.writes, ``Detector.Loader.Execution.represented,
    ``Detector.Loader.Execution.encoded_states, ``Detector.Loader.Printable.logspace,
    ``Detector.Loader.print_compact, ``Detector.Transducer.Runs.length_lt,
    ``Detector.InputSize.obstruction, ``Detector.InputSize.no_small_printer, ``Detector.InputSize.not_logspace,
    ``Detector.TM.Prog.sound, ``Detector.TM.Tracks.assign_exec, ``Detector.TM.writer,
    ``Detector.TM.init_sim, ``Detector.TM.lookup_sim, ``Detector.TM.rounding_sim,
    ``Detector.TM.literal_sim, ``Detector.TM.lookupTable_sim, ``Detector.TM.Exec.sim,
    ``Detector.TM.capacity, ``Detector.TM.space, ``Detector.TM.assemble_exec,
    ``Detector.TM.writer_logspace, ``Detector.Loader.Printable.to_turing, ``Detector.Loader.tape_compact,
    ``Detector.Loader.Logspace.to_turing, ``Detector.Loader.Three.to_turing,
    ``Detector.TM.TuringLogspace.bounded, ``Detector.TM.TuringLogspace.output_bound,
    ``Detector.InputSize.not_turing_logspace,
    ``CA.Weak.AlarmMachine.simulation, ``CA.Weak.AlarmMachine.stop, ``CA.Weak.AlarmMachine.once,
    ``CA.Weak.Alarm.SquareAt, ``CA.Weak.Alarm.transferSquareAt, ``CA.Weak.Alarm.periodic_at,
    ``CA.Weak.Alarm.periodic_of_bound, ``CA.Weak.Alarm.periodic, ``CA.Weak.Alarm.intrinsic,
    ``CA.Weak.Unrestricted110.tiles_length, ``CA.Weak.Unrestricted110.tile_sites,
    ``CA.Weak.Unrestricted110.aligned_word, ``CA.Weak.Unrestricted110.aligned_word_exchange,
    ``CA.Weak.Unrestricted110.detects_word, ``CA.Weak.Unrestricted110.detects_word_exchange,
    ``CA.Weak.Alarm.catalogue, ``CA.Weak.Unrestricted110.unrestricted,
    ``Detector.Unrestricted.three_words, ``Detector.Unrestricted.middle_length,
    ``Detector.Loader.width_spec, ``Detector.Loader.width_bound, ``Detector.Loader.tape_upper,
    ``Detector.Loader.compact_guarded, ``Detector.Loader.compact_queue, ``Detector.Loader.Signal.halting_iff,
    ``Detector.Loader.phase_test, ``Detector.Loader.same_probe,
    ``Detector.EarlyMarker.halting, ``Detector.EarlyMarker.phase_test, ``Detector.Unrestricted.support,
    ``CA.Weak.Observes.direct, ``CA.Weak.Observes.circuit, ``CA.Weak.census_numbers,
    ``CA.Weak.CircuitOccurrence.show_row, ``CA.Weak.CircuitOccurrence.recover_row,
    ``CA.Weak.CircuitOccurrence.guarded_rows, ``CA.Weak.CircuitOccurrence.GuardedRows.flip,
    ``CA.Weak.CircuitOccurrence.Chart.probes_nodup, ``CA.Weak.CircuitOccurrence.Chart.probes_length,
    ``CA.Weak.CircuitOccurrence.Chart.flip_probes_iff, ``CA.Weak.CircuitOccurrence.transfer_mixed,
    ``CA.Weak.CircuitOccurrence.transfer, ``CA.Weak.CircuitOccurrence.halting,
    ``CA.Weak.CircuitOccurrence.PackedMasks.aligned, ``CA.Weak.CircuitOccurrence.Wire.verified,
    ``CA.Weak.CircuitOccurrence.Wire.model, ``CA.Weak.CircuitOccurrence.wire,
    ``CA.Weak.CircuitOccurrence.Stripe81.unrestricted, ``CA.Weak.CircuitOccurrence.Stripe81.exchanged,
    ``CA.Weak.FourCells.alarm_witness, ``CA.Weak.FourCells.four, ``CA.Weak.FourCells.four_aligned,
    ``CA.Weak.CircuitOccurrence.stripe, ``CA.Weak.CircuitOccurrence.Recognises.exchange,
    ``Detector.nine_weak, ``Detector.exchanged, ``Detector.Periodic.additional,
    ``Detector.Pairs.additional, ``Detector.Pairs.total, ``Detector.Pairs.numbered,
    ``CA.Weak.queue_agrees, ``Detector.Counts.fixed_counts,
    ``CA.Band.step, ``CA.Band.orbit, ``CA.Band.all_cases, ``CA.Band.advance,
    ``CA.Band.readout, ``CA.Band.agrees, ``CA.Band.bounded_change,
    ``CA.Band.detects, ``CA.Band.extra, ``Detector.Counts.band_count,
    ``Detector.Counts.TwoStep.more, ``Detector.Counts.TwoStep.total,
    ``Detector.Counts.Diamond.confined, ``Detector.Counts.Diamond.square,
    ``Detector.Counts.Diamond.covered, ``Detector.Counts.Diamond.total,
    ``CA.FiniteOrbit.cell_eq, ``CA.FiniteOrbit.cone, ``CA.FiniteOrbit.scan_iff,
    ``CA.FiniteOrbit.start_false, ``CA.FiniteOrbit.start_true, ``CA.FiniteOrbit.semidecide,
    ``CA.GridCarry.solve_iff, ``CA.GridCarry.Grid.meets_iff,
    ``CA.FiniteOrbit.cycle_spec, ``CA.FiniteOrbit.recurrence, ``CA.FiniteOrbit.representative,
    ``CA.FiniteOrbit.checkFrame_iff, ``CA.FiniteOrbit.checkOrbit_iff,
    ``Detector.Counts.Diamond.checkGrid_iff, ``Detector.Counts.Diamond.occurrenceDecidable,
    ``Detector.Counts.Diamond.decisions, ``Detector.Counts.Diamond.source_decider,
    ``Detector.Counts.Diamond.not_strong,
    ``CA.Stripe.Two.readout, ``CA.Stripe.Two.runs, ``CA.Stripe.Two.exchanged, ``CA.Weak.circuit,
    ``Detector.Counts.confined, ``CA.Weak.Staggered.certified, ``CA.Weak.Staggered.full_read, ``CA.Weak.Staggered.count,
    ``Detector.Counts.catalogue, ``Detector.Counts.extended, ``Detector.Counts.comparison, ``Detector.Counts.box,
    ``CA.Strip54.geometry_counts, ``CA.Strip54.strip_conditions, ``CA.Strip54.timing_conditions,
    ``CA.Strip54.Cone.four_ticks, ``CA.even_931, ``CA.Weak.strip, ``CA.Weak.strip931, ``CA.Weak.strip3156_universal,
    ``CA.R252Tiles.runs, ``CA.R252Tiles.binary_cross,
    ``CA.R252Tiles.universal252, ``CA.R252Tiles.universal3087,
    ``CA.R453.universal453, ``CA.R453.universal1739,
    ``CA.R461.universal461, ``CA.R461.universal1227, ``CA.intrinsic_exchange_table, ``CA.thirteen_universal_classes,
    ``CA.Weak.Staggered.valid, ``CA.Weak.Staggered.sample, ``CA.Weak.Staggered.universal,
    ``CA.Weak.Staggered.Double.valid, ``CA.Weak.Staggered.Double.sample,
    ``CA.Weak.Staggered.Double.universal, ``CA.Weak.staggered_counts,
    ``CA.Stripe.rule81, ``CA.Stripe.rule1887, ``CA.Stripe.rule81_54, ``CA.Stripe.rule1887_54,
    ``CA.Tower.Valid.runs, ``CA.runs54_of_tower, ``CA.Weak.circuit54, ``CA.Weak.circuits,
    ``CA.Weak.circuits_exchange, ``CA.Weak.all_towers54, ``CA.PairTile.two,
    ``CA.Direct110.orbit, ``CA.Direct110.injective, ``CA.Direct110.sample, ``CA.Direct110.exchange_orbit,
    ``CA.Direct110.Shield.orbit, ``CA.Direct110.Shield.sample, ``CA.Weak.strip110_outside,
    ``CA.Weak.strip110_read, ``CA.Weak.strip110_universal, ``CA.Weak.separation,
    ``CA.Weak.ThreeGrid, ``CA.Weak.three_grid_rules, ``CA.Weak.three_grid_bound,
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
