import Universal
import TheoremA
import BalancedHosts
import Universal.CompactHosts
import Universal.Drift
import TheoremD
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
    ``CA.planar_vn_exact, ``CA.Route.size, ``CA.R252Tiles.universal3087, ``CA.R453.universal1739, ``CA.R461.universal1227,
    ``CA.printed_costs, ``CA.hostCosts_distinct, ``CA.rows_valid, ``CA.planar_exact,
    ``CA.Widths.thin, ``CA.Widths.all_widths, ``CA.Widths.signal_rules,
    ``CA.Independence.independent, ``CA.Independence.low_bits,
    ``CA.Independence.count, ``CA.Independence.simple,
    ``CA.SmallStreet.noSingleKindU, ``CA.blocks13_exact, ``CA.BlinkTiles.runs_U,
    ``CA.Stripe.Two.readout, ``CA.Stripe.Two.runs, ``CA.Stripe.Two.exchanged,
    ``CA.freezing_no_shifted_switching, ``CA.freezing_not_intrinsically_universal]
  for root in roots do
    let axioms ← collectAxioms root
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {root}"
  IO.println s!"Audited {roots.size} declarations in the main project."
