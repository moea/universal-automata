import Universal
import TheoremA
import BalancedHosts
import Universal.CompactHosts
import Universal.Drift
import TheoremD
import GroupedHosts
import Universal.TransferHosts
import Universal.ShowmanHosts
import MeshHosts
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Check the headline results together. The Rule 54 and finite-start
proofs have separate audits in their respective Lean 4.23 builds. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let roots := #[
    ``CA.thirteen_universal_classes, ``CA.universal_wire_classes, ``CA.shared_tiles, ``CA.waveRealizes, ``CA.street_vn_exact,
    ``CA.intrinsic_numbered_hosts, ``CA.intrinsic_exchange_table, ``CA.banks_binary_exact,
    ``CA.Compact.h_step, ``CA.Compact.v_step, ``CA.Compact.waveRealizes, ``CA.Compact.street_vn_exact,
    ``CA.Compact.wave_kinds, ``CA.Compact.eight_examples, ``CA.Compact.planar_vn_exact, ``CA.Compact.planar_binary_exact,
    ``CA.Compact.dimensions, ``CA.Compact.host_vn_exact, ``CA.Compact.banks_vn_exact,
    ``CA.Compact.banks_binary_exact, ``CA.Compact.timed_binary_exact,
    ``CA.still_wire_geometry, ``CA.still_wire_independence,
    ``CA.BlockLower.hard_target, ``CA.BlockLower.hard_target_explicit,
    ``CA.BlockLower.hard_target_drift, ``CA.BlockLower.hard_target_drift_explicit,
    ``CA.BlockLower.hard_target_sharp, ``CA.BlockLower.hard_target_drift_sharp,
    ``CA.BlockLower.count_bits, ``CA.BlockLower.area_bound_sharp, ``CA.BlockLower.quintic_area_bound,
    ``CA.BlockLower.hard_target_sharp_explicit, ``CA.BlockLower.hard_target_drift_sharp_explicit,
    ``CA.Balanced.side_bound, ``CA.Balanced.cost_bound, ``CA.Balanced.envOf_ok,
    ``CA.Balanced.h_step, ``CA.Balanced.v_step, ``CA.Balanced.street_vn_exact, ``CA.Balanced.planar_vn_exact,
    ``CA.Balanced.host_vn_exact, ``CA.Balanced.host_vn_bounds, ``CA.Balanced.uniform_costs_for_thirteen_classes,
    ``CA.Typical.binary_typical, ``CA.Balanced.typical_costs,
    ``CA.BlockLower.runsDrift_comp, ``CA.Balanced.optimal_costs_in_universal_hosts,
    ``CA.banks_signal_rules, ``CA.wide_signal_rules, ``CA.two_phase_rules,
    ``CA.absorber, ``CA.planar_street_universal, ``CA.planar_binary_exact,
    ``CA.Clock.Compiled.bound, ``CA.Clock.Compiled.binary_budget,
    ``CA.Radius42.bound, ``CA.Radius42.binary,
    ``CA.Radius37.bound, ``CA.Radius37.binary,
    ``CA.SmallStreet.small_universal, ``CA.SmallStreet.universal_64_runs,
    ``CA.SmallStreet.noSingleKind, ``CA.SmallStreet.Four.universal_four,
    ``CA.SmallStreet.Six.universal_six, ``CA.TileSet.runs_U,
    ``CA.theorem_D, ``CA.table_D, ``CA.tableD_rules, ``CA.tableD_delay,
    ``CA.Stripe.rule81, ``CA.Stripe.rule1887, ``CA.Stripe.rule81_54, ``CA.Stripe.rule1887_54,
    ``CA.SmallStreet.Checker.sixBits, ``CA.SmallStreet.Checker.rule64,
    ``CA.SmallStreet.Storage.two_pictures, ``CA.SmallStreet.Checker.universal_64_states,
    ``CA.SmallStreet.Four.fixed, ``CA.SmallStreet.Six.fixed, ``CA.SmallStreet.Six.checker,
    ``CA.SmallStreet.Six.numbered_checker,
    ``CA.SmallStreet.Storage.binary, ``CA.wave_kinds, ``CA.Balanced.wave_kinds, ``CA.nine_examples,
    ``CA.WaveExample.lookup3312, ``CA.WaveExample.example_layout, ``CA.WaveExample.example_timing,
    ``CA.WaveExample.example_update, ``CA.WaveExample.west_projection, ``CA.drift_separates,
    ``CA.RadiusThree.binary, ``CA.R252Tiles.binary_cross,
    ``CA.planar_vn_exact, ``CA.Route.runs, ``CA.Route.size, ``CA.universal_of_vn, ``CA.R252Tiles.universal3087, ``CA.R453.universal1739, ``CA.R461.universal1227,
    ``CA.printed_costs, ``CA.hostCosts_distinct, ``CA.rows_valid, ``CA.planar_exact,
    ``CA.Widths.thin, ``CA.Widths.all_widths, ``CA.Widths.signal_rules,
    ``CA.Independence.independent, ``CA.Independence.low_bits,
    ``CA.Independence.count, ``CA.Independence.simple,
    ``CA.SmallStreet.noSingleKindU, ``CA.blocks13_exact, ``CA.BlinkTiles.runs_U,
    ``CA.Stripe.Two.readout, ``CA.Stripe.Two.runs, ``CA.Stripe.Two.exchanged,
    ``CA.freezing_no_shifted_switching, ``CA.freezing_not_intrinsically_universal,
    ``CA.TargetGrouping.runs_grouped_iff, ``CA.TargetGrouping.grouped_vn,
    ``CA.TargetGrouping.grouped_area_lower,
    ``CA.Conveyor.round, ``CA.Conveyor.written_eq, ``CA.Conveyor.conveyor_runs,
    ``CA.Conveyor.cell_count, ``CA.Conveyor.cellCode_full,
    ``CA.Readout.CornerSim.reach, ``CA.Readout.orbit_agree, ``CA.Readout.corner_of_runs,
    ``CA.ReadoutFamily.read, ``CA.ReadoutFamily.shift_short, ``CA.ReadoutFamily.se_same,
    ``CA.ReadoutFamily.ne_same, ``CA.ReadoutFamily.sw_same, ``CA.ReadoutFamily.rigid,
    ``CA.ReadoutFamily.rigid_orbit, ``CA.ReadoutFamily.view_of_runs,
    ``CA.ReadoutFamily.few_small, ``CA.ReadoutFamily.few_fast,
    ``CA.GroupedLower.hard_member, ``CA.GroupedLower.hard_costs,
    ``CA.Layers.apart, ``CA.Layers.across, ``CA.Layers.slowdown_per_step,
    ``CA.Grouped.conveyor_in_universal_hosts, ``CA.Grouped.grouped_cells_logarithmic,
    ``CA.Grouped.costs_survive_grouping, ``CA.Grouped.group_size_lower,
    ``CA.Transfer.exclude, ``CA.Transfer.transfer_of_sim, ``CA.Transfer.transfer,
    ``CA.Transfer.transfer_eca, ``CA.Transfer.thirteen_classes, ``CA.Transfer.thirteen_classes_eca,
    ``CA.Transfer.transfer_under, ``CA.Transfer.transfer_pattern,
    ``CA.Transfer.plane_finite, ``CA.Transfer.plane_period,
    ``CA.Transfer.obstruction, ``CA.Transfer.obstruction_single, ``CA.Transfer.obstruction_finite,
    ``CA.Transfer.columns_step, ``CA.Transfer.columns_reach,
    ``CA.Transfer.square_simulated, ``CA.Transfer.no_transfer_001,
    ``CA.HalfStep.two_steps, ``CA.HalfStep.not_transferred, ``CA.HalfStep.two_encodings,
    ``CA.Transfer.thirteen_classes_two_encodings,
    ``CA.Wide.transfer_pattern, ``CA.Wide.not_transferred, ``CA.Wide.planar_transfer,
    ``CA.Showman.two_turns, ``CA.Showman.listed_lists, ``CA.Showman.sign_iff,
    ``CA.Showman.opening_finite, ``CA.Showman.window_in_room, ``CA.Showman.room_in_opening,
    ``CA.Showman.window_decides, ``CA.Showman.all_or_nothing,
    ``CA.Showman.halting_depends_on_encoding, ``CA.Showman.single_finite,
    ``CA.Showman.SimulationHides.no_transfer, ``CA.Showman.seeker_mixed,
    ``CA.Showman.thirteen_classes_halting, ``CA.Showman.halting_depends_on_encoding_wide,
    ``CA.Showman.halting_hidden, ``CA.Showman.words_all_or_nothing, ``CA.Showman.patterns_as_words,
    ``CA.Mesh.fullsort_sorted, ``CA.Mesh.flood_good, ``CA.Mesh.batch_value,
    ``CA.Mesh.round_run, ``CA.Mesh.does_sort, ``CA.Mesh.load_rep, ``CA.Mesh.mesh_round,
    ``CA.Mesh.mesh_runs, ``CA.Mesh.mesh_costs, ``CA.Mesh.cellCode_size,
    ``CA.Grouped.grouped_costs, ``CA.Grouped.grouped_costs_optimal]
  for root in roots do
    let axioms ← collectAxioms root
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {root}"
  IO.println s!"Audited {roots.size} declarations in the main project."
