"""Extract current result numbers and pages, and check the Lean audit coverage."""
import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import re
import wolfram

ROOT = Path(__file__).resolve().parent
LEAN = ROOT.parent / "lean"
DOCUMENTS = {
    "finite-start": ("Finite-start computation", "finite-start/finite-start"),
    "finite-start-supplement": ("Finite-start supplement", "finite-start/supplement"),
    "intrinsic": ("Intrinsic universality", "intrinsic/intrinsic"),
    "optimisations": ("Intrinsic supplement", "intrinsic/optimisations"),
    "rule54": ("Elementary Rule 54", "rule54/rule54"),
    "rule54-supplement": ("Rule 54 supplement", "rule54/supplement"),
    "census": ("Pattern occurrence", "census/census"),
    "supplement": ("Census supplement", "census/supplement"),
    "rule110": ("Rule 110 and prediction", "census/rule110"),
    "clock": ("Separate clock for Rule 54", "census/clock"),
}
AUDITS = {
    "Main": "Audit.lean",
    "Joint": "Rule54/kernel/Audit.lean",
    # These scripts extend the joint and variant audit lists at build time.
    "Occurrence": "Rule54/check.py",
    "Planar": "Rule54/variants/PlanarAudit.lean",
    "Printed": "Computability/TheoremL.lean",
    "Loader": "Rule54/variants.py",
    "Early": "Rule54/variants.py",
    "Combined": "Rule54/variants.py",
    "453": "Strong/Rule453/AuditStrong.lean",
    "461": "Strong/Rule461/AuditStrong.lean",
    "Serial": "Strong/Serial/SerialAudit.lean",
    "Library": "Strong/Client.lean",
    "Mathlib": "Computability/Strong.lean",
    "Marker": "Computability/Marker.lean",
    "Bounds": "Strong/Common/OptimalAudit.lean",
}
# Each row identifies a typeset label, a checker and one public entry point.
# A declaration may be written relative to an enclosing namespace.
RESULTS = {
    "finite-start": [
        ("thm:anytick", "Library", "Strong/Strong", "CA.Strong.correct"),
        ("thm:anytick", "Library", "Strong/Strong", "CA.Strong.binary"),
        ("cor:complete", "Mathlib", "Computability/Reductions", "CA.Effective.complete_for"),
        ("cor:complete", "Mathlib", "Computability/Reductions", "CA.Effective.rule453_complete"),
        ("cor:complete", "Mathlib", "Computability/Reductions", "CA.Effective.rule461_complete"),
        ("cor:complete", "Mathlib", "Computability/Reductions", "CA.Effective.site_reduction"),
        ("thm:anywhere", "Serial", "Strong/Serial/MarkerReduction", "CA.SerialLine.Planar.Marked.first"),
        ("thm:anywhere", "Library", "Strong/Strong", "CA.Strong.marker_large"),
        ("thm:anywhere", "Library", "Strong/Strong", "CA.Strong.marker_binary"),
        ("thm:anywhere", "Marker", "Computability/Marker", "CA.Effective.marker_reduction"),
        ("thm:anywhere", "Marker", "Computability/Marker", "CA.Effective.marker_complete"),
        ("sec:methods", "Mathlib", "Computability/Source", "CA.Effective.fixed_machine"),
        ("sec:methods", "Mathlib", "Computability/Source", "CA.Effective.haltingCode_hard"),
        ("sec:methods", "Mathlib", "Computability/Strong", "CA.Effective.haltingCode_complete"),
        ("sec:methods", "Mathlib", "Computability/Strong", "CA.Effective.binarySites_prim"),
        ("sec:methods", "Mathlib", "Computability/Strong", "CA.Effective.serialized_reduction"),
        ("sec:reduction", "Joint", "Rule54/FiniteOrbit", "CA.FiniteOrbit.cell_eq"),
        ("sec:reduction", "Joint", "Rule54/FiniteOrbit", "CA.FiniteOrbit.cone"),
        ("sec:reduction", "Joint", "Rule54/FiniteOrbit", "CA.FiniteOrbit.scan_iff"),
        ("sec:reduction", "Joint", "Rule54/FiniteOrbit", "CA.FiniteOrbit.semidecide"),
        ("prop:confined", "Joint", "Rule54/Counts", "Detector.Counts.confined"),
        ("prop:confined", "Joint", "Rule54/FiniteOrbit", "CA.FiniteOrbit.cycle_spec"),
        ("prop:confined", "Joint", "Rule54/FiniteOrbit", "CA.FiniteOrbit.recurrence"),
        ("prop:confined", "Joint", "Rule54/FiniteOrbit", "CA.FiniteOrbit.representative"),
        ("prop:confined", "Joint", "Rule54/GridCarry", "CA.GridCarry.solve_iff"),
        ("prop:confined", "Joint", "Rule54/GridCarry", "CA.GridCarry.Grid.meets_iff"),
        ("prop:confined", "Joint", "Rule54/GridDecision", "CA.FiniteOrbit.checkFrame_iff"),
        ("prop:confined", "Joint", "Rule54/GridDecision", "CA.FiniteOrbit.checkOrbit_iff"),
        ("lem:diagonal", "453", "Strong/Common/Pair", "CA.Diagonal.Pair.advance"),
        ("lem:diagonal", "453", "Strong/Common/Pair", "CA.Diagonal.Pair.alternate"),
        ("lem:echo", "453", "Strong/Common/PairEcho", "CA.Diagonal.Pair.Echo.tap_spec"),
        ("lem:echo", "453", "Strong/Common/PairEcho", "CA.Diagonal.Pair.Echo.probe"),
        ("sec:port", "453", "Strong/Common/Epoch", "CA.Echo.Port.read_shift"),
        ("sec:port", "453", "Strong/Common/Epoch", "CA.Echo.Port.transactionGap"),
        ("lem:assembly", "453", "Strong/Common/Fabric", "CA.Fabric.compose"),
        ("lem:certificate", "453", "Strong/Common/Fabric", "CA.Fabric.protect"),
        ("lem:certificate", "453", "Strong/Common/ZoneProof", "CA.Fabric.Path.Zones.safe"),
        ("lem:certificate", "461", "Strong/Common/ZoneProof", "CA.Fabric.Path.Zones.safe"),
        ("lem:assembly", "453", "Strong/Common/GateAggregate", "CA.Fabric.together"),
        ("lem:assembly", "453", "Strong/Common/GateSystem", "CA.Gate.Node.System.execute"),
        ("lem:assembly", "453", "Strong/Common/GateRealize", "CA.Gate.Node.System.matching"),
        ("lem:assembly", "453", "Strong/Common/GateReality", "CA.Gate.Node.System.full"),
        ("lem:assembly", "453", "Strong/Common/GateReality", "CA.Gate.Node.System.autonomous"),
        ("sec:beacon", "453", "Strong/Common/Interior", "CA.AnyTick.terminal_only"),
        ("fig:impact", "453", "Strong/Common/Beacon", "CA.AnyTick.impact_trace"),
        ("sec:beacon", "453", "Strong/Common/RunBeacon", "CA.AnyTick.first_hit"),
        ("thm:diamond", "Joint", "Rule54/Box", "Detector.Counts.TwoStep.more"),
        ("thm:diamond", "Joint", "Rule54/Diamond", "Detector.Counts.Diamond.confined"),
        ("thm:diamond", "Joint", "Rule54/Diamond", "Detector.Counts.Diamond.covered"),
        ("thm:diamond", "Joint", "Rule54/Diamond", "Detector.Counts.Diamond.total"),
        ("thm:diamond", "Joint", "Rule54/GridDecision", "Detector.Counts.Diamond.checkGrid_iff"),
        ("thm:diamond", "Joint", "Rule54/GridDecision", "Detector.Counts.Diamond.occurrenceDecidable"),
        ("thm:diamond", "Joint", "Rule54/GridDecision", "Detector.Counts.Diamond.decisions"),
        ("thm:diamond", "Joint", "Rule54/GridDecision", "Detector.Counts.Diamond.source_decider"),
        ("thm:diamond", "Joint", "Rule54/GridDecision", "Detector.Counts.Diamond.not_strong"),
        ("prop:serial", "453", "Strong/Common/NoLast", "Stream15.NoLast.extended"),
        ("prop:serial", "453", "Strong/OnePort", "CA.OnePort.port_read"),
        ("lem:schedule", "453", "Strong/Common/Together", "CA.Together.clock"),
        ("lem:schedule", "453", "Strong/Common/Together", "CA.Together.prefixQuiet"),
        ("lem:schedule", "453", "Strong/Common/Together", "CA.Together.data"),
        ("lem:schedule", "453", "Strong/Common/Together", "CA.Together.blank"),
        ("lem:schedule", "Serial", "Strong/Common/Together", "CA.Together.timing"),
        ("prop:serial", "Serial", "Strong/Common/Serial", "Stream15.Serial.round"),
        ("prop:serial", "453", "Strong/Common/SerialSlots", "Stream15.Serial.block"),
        ("prop:serial", "453", "Strong/Common/SerialClock", "Stream15.Serial.timer"),
        ("prop:serial", "Serial", "Strong/Common/SerialCompact", "Stream15.Serial.compact"),
        ("prop:serial", "Serial", "Strong/Common/SerialRegister", "Stream15.Serial.register"),
        ("prop:serial", "Serial", "Strong/Common/SerialTiming", "CA.SerialLine.least"),
        ("prop:serial", "Serial", "Strong/Common/SerialTiming", "CA.SerialLine.aligned"),
        ("prop:serial", "Serial", "Strong/Common/SerialTiming", "CA.SerialLine.next_write"),
        ("prop:serial", "453", "Strong/Common/SerialTiming", "CA.SerialLine.scan"),
        ("prop:serial", "Serial", "Strong/Common/SerialFeedback", "CA.SerialLine.feedback"),
        ("prop:serial", "453", "Strong/Common/SerialMachine", "CA.SerialLine.consistent"),
        ("prop:serial", "453", "Strong/Common/SerialMachine", "CA.SerialLine.universal"),
        ("prop:serial", "453", "Strong/Common/SerialHandover", "CA.SerialLine.Handover.slot"),
        ("prop:serial", "453", "Strong/Common/SerialHandover", "CA.SerialLine.Handover.reply_bit"),
        ("prop:serial", "453", "Strong/Common/SerialHandover", "CA.SerialLine.Handover.universal"),
        ("prop:serial", "461", "Strong/Common/SerialHandover", "CA.SerialLine.Handover.universal"),
        ("prop:autonomous", "Serial", "Strong/Serial/Logic", "CA.SerialLine.Logic.register_count"),
        ("prop:installation", "Serial", "Strong/Serial/SerialHardware", "CA.SerialLine.Planar.hardware"),
        ("prop:autonomous", "Serial", "Strong/Serial/Logic", "CA.SerialLine.Logic.outputs"),
        ("sec:list", "Serial", "Strong/Serial/SerialStart", "CA.SerialLine.Planar.starts"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialObserve", "CA.SerialLine.Planar.draw_sites"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialObserve", "CA.SerialLine.Planar.any_correct"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialObserve", "CA.SerialLine.Planar.anySites"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialObserve", "CA.SerialLine.Planar.cellAtAnyTick"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialObserve", "CA.SerialLine.Planar.cellAtAnyTick_correct"),
        ("sec:count", "Serial", "Strong/Serial/SerialCount", "CA.SerialLine.Planar.count"),
        ("sec:count", "Serial", "Strong/Serial/SerialCount", "CA.SerialLine.Planar.startup_bound"),
        ("sec:count", "Serial", "Strong/Serial/SerialCount", "CA.SerialLine.Planar.radius_bound"),
        ("sec:count", "Serial", "Strong/Serial/SerialCount", "CA.SerialLine.Planar.any_radius_bound"),
        ("prop:installation", "Serial", "Strong/Serial/SerialFinal", "CA.SerialLine.Planar.autonomous"),
        ("prop:installation", "Serial", "Strong/Common/Interior", "CA.AnyTick.terminal_only"),
        ("prop:installation", "Serial", "Strong/Common/Patch", "CA.AnyTick.local_at"),
        ("prop:installation", "Serial", "Strong/Common/GateClocked", "CA.Gate.Movie.gate_before"),
        ("prop:installation", "Serial", "Strong/Serial/SerialObserve", "CA.SerialLine.Planar.alarm_wire"),
        ("prop:installation", "Serial", "Strong/Serial/SerialObserve", "CA.SerialLine.Planar.unpatched"),
        ("sec:beacon", "Serial", "Strong/Common/Patch", "CA.AnyTick.patch_at"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialFinal", "CA.SerialLine.Planar.even"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialFinal", "CA.SerialLine.Planar.even_dual"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialFinal", "CA.SerialLine.Planar.any_tick"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialFinal", "CA.SerialLine.Planar.any_tick_dual"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialFinal", "CA.SerialLine.Planar.first_even"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialFinal", "CA.SerialLine.Planar.first_time"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialFinal", "CA.SerialLine.Planar.first_time_dual"),
        *[("thm:anytick" if test == "anyTick" else "cor:even", "Serial",
           f"Strong/Rule{host}/SerialPair", f"CA.SerialLine.{test}{rule}")
          for host, dual in ((453, 1739), (461, 1227))
          for rule in (host, dual) for test in ("anyTick", "rule")],
        ("prop:stride", "Bounds", "Strong/Common/SerialStride", "CA.SerialLine.Stride.rigid"),
        ("prop:stride", "Bounds", "Strong/Common/SerialStride", "CA.SerialLine.Stride.minimum"),
        ("prop:stride", "Bounds", "Strong/Common/SerialStride", "CA.SerialLine.Stride.minimum_overlap"),
        ("prop:stride", "Bounds", "Strong/Common/SerialStride", "CA.SerialLine.Stride.optimal"),
        ("prop:stride", "Bounds", "Strong/Common/SerialStride", "CA.SerialLine.Stride.overlap_attained"),
        ("prop:stride", "Bounds", "Strong/Common/FieldCount", "CA.SerialLine.FieldCount.minimum"),
        ("prop:stride", "Bounds", "Strong/Common/FieldCount", "CA.SerialLine.FieldCount.attained"),
        ("prop:stride", "Bounds", "Strong/Common/FieldCount", "CA.SerialLine.FieldCount.actual"),
        ("prop:stride", "Bounds", "Strong/Common/FieldCount", "CA.SerialLine.FieldCount.pair_bound"),
        ("prop:stride", "Bounds", "Strong/Common/FieldCount", "CA.SerialLine.FieldCount.pair_bound_overlap"),
        ("prop:radius", "Bounds", "Strong/Common/RadiusLower", "CA.RadiusLower.same_spec"),
        ("prop:radius", "Bounds", "Strong/Common/RadiusLower", "CA.RadiusLower.first_spec"),
        ("prop:radius", "Bounds", "Strong/Common/RadiusLower", "CA.RadiusLower.separate"),
        ("prop:radius", "Bounds", "Strong/Common/RadiusLower", "CA.RadiusLower.capacity"),
        ("prop:radius", "Bounds", "Strong/Common/RadiusLower", "CA.RadiusLower.bounds"),
        ("prop:radius", "Bounds", "Strong/Common/RadiusLower", "CA.RadiusLower.budget"),
        ("prop:radius", "Bounds", "Strong/Common/WidthLower", "CA.RadiusLower.frame_size"),
        ("prop:radius", "Bounds", "Strong/Common/WidthLower", "CA.RadiusLower.queue_size"),
        ("prop:radius", "Bounds", "Strong/Common/WidthLower", "CA.RadiusLower.width_lower"),
        ("prop:radius", "Bounds", "Strong/Common/InputWidth", "CA.RadiusLower.width_exact"),
        ("prop:radius", "Bounds", "Strong/Common/InputWidth", "CA.RadiusLower.input_width"),
        ("prop:radius", "Serial", "Strong/Serial/SerialSpace", "CA.SerialLine.Planar.space"),
        ("prop:radius", "Serial", "Strong/Serial/SerialSpace", "CA.SerialLine.Planar.any_space"),
        ("prop:radius", "Serial", "Strong/Serial/SerialSpace", "CA.SerialLine.Planar.required"),
        ("prop:flight", "453", "Strong/Common/Flight", "CA.Gate.Flight.unique"),
    ],
    "finite-start-supplement": [
        ("app:panel", "453", "Strong/Rule453/StrongPair", "CA.Strong.rule453"),
        ("app:panel", "453", "Strong/Rule453/StrongPair", "CA.Strong.rule1739"),
        ("app:panel", "461", "Strong/Rule461/StrongPair", "CA.Strong.rule461"),
        ("app:panel", "461", "Strong/Rule461/StrongPair", "CA.Strong.rule1227"),
        ("app:panel", "453", "Strong/Rule453/StrongPair", "CA.Strong.anyTick453"),
        ("app:panel", "453", "Strong/Rule453/StrongPair", "CA.Strong.anyTick1739"),
        ("app:panel", "461", "Strong/Rule461/StrongPair", "CA.Strong.anyTick461"),
        ("app:panel", "461", "Strong/Rule461/StrongPair", "CA.Strong.anyTick1227"),
        ("app:panel", "453", "Strong/Common/FirstHit", "CA.AnyTick.first_even"),
        ("app:panel", "461", "Strong/Common/FirstHit", "CA.AnyTick.first_even"),
        ("lem:recover", "453", "Strong/Common/Slots", "CA.Echo.recover"),
        ("lem:recover", "453", "Strong/Common/Bank", "CA.Echo.Bank.read"),
        ("lem:control", "453", "Strong/Common/Launch", "CA.Board.stops_iff"),
        ("lem:control", "453", "Strong/Common/Reduction", "CA.Board.Program.consistent"),
        ("lem:control", "453", "Strong/Common/Reduction", "CA.Board.Program.fires_at"),
        ("lem:strip", "453", "Strong/Common/HEntrance", "CA.Wire.guarded_ok"),
        ("lem:strip", "461", "Strong/Common/HEntrance", "CA.Wire.guarded_ok"),
        ("app:panel", "453", "Strong/Common/AnyTick", "CA.AnyTick.sites"),
        ("app:panel", "453", "Strong/Common/AnyTick", "CA.AnyTick.cell"),
        ("app:panel", "453", "Strong/Common/AnyTick", "CA.AnyTick.new_encoder"),
        ("app:panel", "453", "Strong/Common/AnyTick", "CA.AnyTick.cell_correct"),
        ("app:panel", "453", "Strong/Common/FirstHit", "CA.AnyTick.first_time"),
        ("app:panel", "453", "Strong/Common/FirstHit", "CA.AnyTick.first_time_dual"),
        ("app:panel", "461", "Strong/Common/FirstHit", "CA.AnyTick.first_time"),
        ("app:panel", "461", "Strong/Common/FirstHit", "CA.AnyTick.first_time_dual"),
        ("app:example", "453", "Strong/Common/OneState", "CA.Strong.Example.operation_lengths"),
        ("app:example", "453", "Strong/Common/OneState", "CA.Strong.Example.queue_lengths"),
        ("app:panel", "453", "Strong/Common/DistinctPackets", "CA.Strong.live_count"),
        ("app:panel", "453", "Strong/Common/DistinctPackets", "CA.AnyTick.extra_sites"),
        ("app:panel", "461", "Strong/Common/DistinctPackets", "CA.AnyTick.extra_sites"),
        ("prop:storage", "Bounds", "Strong/Common/MemoryLower", "CA.MemoryLower.Controller.periodic"),
        ("prop:storage", "Bounds", "Strong/Common/MemoryLower", "CA.MemoryLower.Controller.decide_hit"),
        ("prop:storage", "Bounds", "Strong/Common/MemoryLower", "CA.MemoryLower.no_finite_reduction"),
        ("app:parallel", "Bounds", "Strong/Common/MemoryLower", "CA.MemoryLower.nine_clock"),
        ("prop:storage", "Bounds", "Strong/Common/MemoryLower", "CA.MemoryLower.single_clock"),
        ("prop:storage", "Bounds", "Strong/Common/MemoryLower", "CA.MemoryLower.write_bound"),
        ("app:parallel", "Bounds", "Strong/Common/MemoryLower", "CA.MemoryLower.nine_full"),
        ("app:panel", "453", "Strong/Common/NineSpace", "CA.Strong.space"),
        ("app:panel", "453", "Strong/Common/NineSpace", "CA.Strong.any_space"),
        ("app:panel", "453", "Strong/Common/NineSpace", "CA.Strong.required"),
        ("app:panel", "461", "Strong/Common/NineSpace", "CA.Strong.space"),
        ("app:panel", "461", "Strong/Common/NineSpace", "CA.Strong.any_space"),
        ("app:panel", "461", "Strong/Common/NineSpace", "CA.Strong.required"),
        *(("tab:installation" if audit == "Serial" else "app:panel", audit, file, name)
          for audit in ("453", "461", "Serial")
          for file, name in [
              ("Strong/Common/StationSpec", "CA.Gate.Node.Row.StationSpec.model_law"),
              ("Strong/Common/GatePanel", "CA.Gate.Node.Row.table_valid"),
              ("Strong/Serial/StationLayout" if audit == "Serial" else "Strong/Common/StationLayout",
               "CA.Gate.Node.Row.Run.laws"),
          ]),
        *(("app:panel", audit, "Strong/Common/AnyTick", "CA.AnyTick.physical")
          for audit in ("453", "461")),
        ("tab:installation", "Serial", "Strong/Serial/SerialAssembly", "CA.SerialLine.Planar.PinsAt"),
        ("tab:installation", "Serial", "Strong/Serial/SerialAssembly", "CA.SerialLine.Planar.PinsOK"),
        ("tab:installation", "Serial", "Strong/Serial/SerialFinal", "CA.SerialLine.Planar.pins"),
        ("app:panel", "453", "Strong/Common/SeedList", "CA.Strong.sites_eq"),
        ("app:panel", "453", "Strong/Common/SeedList", "CA.Strong.cell_correct"),
        ("app:panel", "453", "Strong/Common/SeedList", "CA.Loader.Smaller.packet_count"),
    ],
    "intrinsic": [
        ("thm:A", "Main", "TheoremA", "CA.thirteen_universal_classes"),
        ("thm:A", "Main", "TheoremA", "CA.universal_wire_classes"),
        ("thm:A", "Main", "TheoremA", "CA.shared_tiles"),
        ("thm:A", "Main", "TheoremA", "CA.intrinsic_numbered_hosts"),
        ("thm:A", "Main", "TheoremA", "CA.intrinsic_exchange_table"),
        ("thm:A", "Main", "TheoremA", "CA.hostCosts_distinct"),
        ("thm:A", "Main", "TheoremA", "CA.rows_valid"),
        ("thm:A", "Main", "TheoremA", "CA.printed_costs"),
        ("thm:A", "Main", "TheoremA", "CA.banks_binary_exact"),
        ("cor:compact", "Main", "Universal/Compact", "CA.Compact.planar_vn_exact"),
        ("cor:compact", "Main", "Universal/Compact", "CA.Compact.planar_binary_exact"),
        ("cor:compact", "Main", "Universal/CompactHosts", "CA.Compact.dimensions"),
        ("cor:compact", "Main", "Universal/CompactHosts", "CA.Compact.host_vn_exact"),
        ("cor:compact", "Main", "Universal/CompactHosts", "CA.Compact.banks_vn_exact"),
        ("cor:compact", "Main", "Universal/CompactHosts", "CA.Compact.banks_binary_exact"),
        ("cor:compact", "Main", "Universal/CompactHosts", "CA.Compact.timed_binary_exact"),
        ("sec:2.5", "Main", "Universal/Drift", "CA.drift_separates"),
        ("tab:optimal", "Main", "BalancedHosts", "CA.Balanced.uniform_costs_for_thirteen_classes"),
        ("tab:optimal", "Main", "BalancedHosts", "CA.Balanced.host_vn_exact"),
        ("tab:optimal", "Main", "BalancedHosts", "CA.Balanced.host_vn_bounds"),
        ("thm:universal-cost", "Main", "BalancedHosts", "CA.Balanced.optimal_costs_in_universal_hosts"),
        ("thm:universal-cost", "Main", "Universal/BlockLower", "CA.BlockLower.runsDrift_comp"),
        ("thm:typical", "Main", "BalancedHosts", "CA.Balanced.typical_costs"),
        ("sec:typical", "Main", "Universal/TypicalLower", "CA.Typical.binary_typical"),
        ("lem:balanced", "Main", "Universal/BalancedCost", "CA.Balanced.side_bound"),
        ("lem:balanced", "Main", "Universal/BalancedCost", "CA.Balanced.cost_bound"),
        ("lem:lookup", "Main", "Universal/BalancedTable", "CA.Balanced.envOf_ok"),
        ("tab:balanced", "Main", "Universal/BalancedMacro", "CA.Balanced.h_step"),
        ("tab:balanced", "Main", "Universal/BalancedMacro", "CA.Balanced.v_step"),
        ("lem:balanced", "Main", "Universal/BalancedPlane", "CA.Balanced.street_vn_exact"),
        ("lem:balanced", "Main", "Universal/BalancedPlane", "CA.Balanced.planar_vn_exact"),
        ("prop:periodic", "Mathlib", "Computability/Periodic", "CA.Effective.periodic_re"),
        ("prop:periodic", "Joint", "Rule54/IntrinsicAlarm", "CA.Weak.Alarm.SquareAt"),
        ("prop:periodic", "Joint", "Rule54/IntrinsicAlarm", "CA.Weak.Alarm.transferSquareAt"),
        ("prop:periodic", "Joint", "Rule54/UnrestrictedIntrinsic", "CA.Weak.Alarm.periodic_at"),
        ("prop:periodic", "Joint", "Rule54/UnrestrictedIntrinsic", "CA.Weak.Alarm.periodic_of_bound"),
        ("prop:periodic", "Joint", "Rule54/UnrestrictedIntrinsic", "CA.Weak.Alarm.periodic"),
        ("lem:2", "Main", "Universal/CrossingBlocks", "CA.blocks13_exact"),
        ("sec:nine", "Main", "Universal/WaveKinds", "CA.wave_kinds"),
        ("sec:nine", "Main", "Universal/WaveKinds", "CA.Balanced.wave_kinds"),
        ("sec:nine", "Main", "Universal/WaveKinds", "CA.nine_examples"),
        ("sec:radius", "Main", "Universal/Radius", "CA.Route.size"),
        ("thm:C", "Main", "Universal/Crossing", "CA.planar_street_universal"),
        ("thm:C", "Main", "Universal/Crossing", "CA.planar_exact"),
        ("thm:C", "Main", "Universal/Crossing", "CA.planar_vn_exact"),
        ("thm:C", "Main", "Universal/Crossing", "CA.planar_binary_exact"),
        ("sec:7", "Main", "Theorem252", "CA.R252Tiles.binary_cross"),
        ("lem:5", "Main", "Universal/Tiles", "CA.TileSet.runs_U"),
        ("lem:5", "Main", "Universal/BlinkTiles", "CA.BlinkTiles.runs_U"),
        ("eq:block-lower", "Main", "Universal/BlockLower", "CA.BlockLower.hard_target_sharp"),
        ("eq:block-lower", "Main", "Universal/BlockLower", "CA.BlockLower.hard_target_drift_sharp"),
        ("eq:block-lower", "Main", "Universal/BlockSize", "CA.BlockLower.count_bits"),
        ("eq:block-lower", "Main", "Universal/BlockSize", "CA.BlockLower.area_bound_sharp"),
        ("eq:block-lower", "Main", "Universal/BlockSize", "CA.BlockLower.quintic_area_bound"),
        ("eq:block-lower", "Main", "Universal/BlockSize", "CA.BlockLower.hard_target_sharp_explicit"),
        ("eq:block-lower", "Main", "Universal/BlockSize", "CA.BlockLower.hard_target_drift_sharp_explicit"),
        ("sec:10", "Main", "Universal/Clock/Bound", "CA.Clock.Compiled.bound"),
        ("sec:10", "Main", "Universal/Clock", "CA.Clock.Compiled.binary_budget"),
    ],
    "optimisations": [
        ("sec:8", "Main", "Universal/Independence", "CA.Independence.simple"),
        ("sec:8", "Main", "Universal/Independence", "CA.Independence.independent"),
        ("sec:8", "Main", "Universal/Independence", "CA.Independence.low_bits"),
        ("sec:8", "Main", "Universal/Independence", "CA.Independence.count"),
        ("lem:1", "Main", "Universal/Widths", "CA.Widths.thin"),
        ("lem:1", "Main", "Universal/Widths", "CA.Widths.all_widths"),
        ("lem:1", "Main", "Universal/Widths", "CA.Widths.signal_rules"),
        ("lem:1", "Main", "Universal/Signals", "CA.banks_signal_rules"),
        ("lem:1", "Main", "Universal/Signals", "CA.wide_signal_rules"),
        ("lem:1", "Main", "Universal/Signals", "CA.two_phase_rules"),
        ("tab:3312", "Main", "Universal/WaveKinds", "CA.WaveExample.lookup3312"),
        ("fig:3312", "Main", "Universal/WaveKinds", "CA.WaveExample.example_layout"),
        ("fig:3312", "Main", "Universal/WaveKinds", "CA.WaveExample.example_timing"),
        ("fig:3312", "Main", "Universal/WaveKinds", "CA.WaveExample.example_update"),
        ("fig:3312", "Main", "Universal/WaveKinds", "CA.WaveExample.west_projection"),
        ("sec:small", "Main", "Universal/SmallStreet", "CA.SmallStreet.small_universal"),
        ("sec:small", "Main", "Universal/SmallStreet", "CA.SmallStreet.universal_64_runs"),
        ("sec:small", "Main", "Universal/SmallStreet", "CA.SmallStreet.noSingleKind"),
        ("sec:small", "Main", "Universal/Single", "CA.SmallStreet.noSingleKindU"),
        ("sec:targets", "Main", "Universal/Checker", "CA.SmallStreet.Storage.two_pictures"),
        ("sec:targets", "Main", "Universal/Checker", "CA.SmallStreet.Checker.sixBits"),
        ("sec:targets", "Main", "Universal/Checker", "CA.SmallStreet.Checker.rule64"),
        ("sec:targets", "Main", "Universal/Checker", "CA.SmallStreet.Checker.universal_64_states"),
        ("prop:42", "Main", "Universal/Radius37", "CA.Radius37.bound"),
        ("prop:42", "Main", "Universal/Radius37", "CA.Radius37.binary"),
        ("prop:42", "Main", "Universal/RadiusThree", "CA.RadiusThree.binary"),
        ("prop:42", "Main", "Universal/Radius42", "CA.Radius42.binary"),
        ("prop:42", "Main", "Universal/Radius42", "CA.Radius42.bound"),
        ("prop:targets", "Main", "Universal/Four", "CA.SmallStreet.Four.universal_four"),
        ("prop:targets", "Main", "Universal/Six", "CA.SmallStreet.Six.universal_six"),
        ("prop:targets", "Main", "Universal/Four", "CA.SmallStreet.Four.fixed"),
        ("prop:targets", "Main", "Universal/Six", "CA.SmallStreet.Six.fixed"),
        ("prop:targets", "Main", "Universal/Six", "CA.SmallStreet.Six.checker"),
        ("prop:targets", "Main", "Universal/Six", "CA.SmallStreet.Six.numbered_checker"),
        ("prop:targets", "Main", "Universal/Four", "CA.SmallStreet.Storage.binary"),
        ("lem:wave", "Main", "Universal/Plane", "CA.waveRealizes"),
        ("lem:wave", "Main", "Universal/Plane", "CA.street_vn_exact"),
        ("cor:compact-tables", "Main", "Universal/Compact", "CA.Compact.h_step"),
        ("cor:compact-tables", "Main", "Universal/Compact", "CA.Compact.v_step"),
        ("cor:compact-tables", "Main", "Universal/Compact", "CA.Compact.waveRealizes"),
        ("cor:compact-tables", "Main", "Universal/Compact", "CA.Compact.street_vn_exact"),
        ("cor:compact-tables", "Main", "Universal/Compact", "CA.Compact.wave_kinds"),
        ("cor:compact-tables", "Main", "Universal/Compact", "CA.Compact.eight_examples"),
        ("thm:B", "Main", "Universal/Signals", "CA.still_wire_geometry"),
        ("thm:B", "Main", "Universal/Signals", "CA.still_wire_independence"),
    ],
    "rule54": [
        ("cor:fixed54", "Loader", "Rule54/variants/LoaderAudit", "Detector.Loader.tape_both"),
        ("cor:fixed54", "Planar", "Rule54/LoaderAlignment", "Compact.Alignment.printed_display"),
        ("cor:fixed54", "Printed", "Computability/Interpreter", "CA.Effective.fixed_interpreter"),
        ("thm:E", "Joint", "Rule54/Complete", "Detector.rule54_fixed_grid"),
        ("lem:observe", "Joint", "Rule54/Orbit", "Detector.Bank.detect"),
        ("lem:signal", "Joint", "Rule54/Halting", "Detector.halting_iff"),
        ("thm:E", "Joint", "Rule54/Offsets", "Detector.Program.offsets"),
        ("lem:geometry", "Joint", "Rule54/Orbit", "Detector.Bank.View"),
        ("lem:geometry", "Joint", "Rule54/Orbit", "Detector.Bank.Geometry"),
        ("lem:geometry", "Joint", "Rule54/Transit", "Detector.coast_all"),
        ("lem:geometry", "Joint", "Rule54/RouteAudit", "Detector.audit_route"),
        ("lem:geometry", "Joint", "Rule54/Amplitudes", "Detector.first_debit"),
        ("lem:geometry", "Joint", "Rule54/ReadPhase", "Detector.classify"),
        ("lem:geometry", "Joint", "Rule54/Physical", "Detector.prefix_all"),
        ("lem:geometry", "Joint", "Rule54/RouteAudit", "Detector.CrossingDuring"),
        ("lem:geometry", "Joint", "Rule54/Physical", "Detector.indexed_crossing"),
        ("lem:geometry", "Joint", "Rule54/Physical", "Detector.geometry"),
        ("lem:geometry", "Joint", "Rule54/Complete", "Detector.full_geometry"),
        ("thm:word", "Joint", "Rule54/ShortDetector", "Detector.Unrestricted.Short.size"),
        ("thm:word", "Joint", "Rule54/ShortDetector", "Detector.Unrestricted.Short.supported"),
        ("thm:word", "Joint", "Rule54/ShortDetector", "Detector.Unrestricted.Short.eight"),
        ("thm:word", "Joint", "Rule54/Unrestricted", "Detector.Unrestricted.contiguous"),
        ("thm:word", "Joint", "Rule54/Unrestricted", "Detector.Unrestricted.width"),
        ("thm:word", "Joint", "Rule54/UnrestrictedWords", "Detector.Unrestricted.three_words"),
        ("thm:loader", "Joint", "Rule54/BankModel", "Detector.BankModel.phase98"),
        ("thm:loader", "Joint", "Rule54/BankModel", "Detector.BankModel.first_signal"),
        ("thm:loader", "Joint", "Rule54/BankModel", "Detector.BankModel.long_target"),
        ("thm:word", "Joint", "Rule54/CommonWord", "Detector.Unrestricted.bank_implementation"),
        ("thm:word", "Joint", "Rule54/CommonWord", "Detector.Unrestricted.bank_signal"),
        ("thm:loader", "Loader", "Rule54/CommonWord", "Detector.Unrestricted.bank_implementation"),
        ("thm:loader", "Loader", "Rule54/CommonWord", "Detector.Unrestricted.bank_signal"),
        ("thm:word", "Joint", "Rule54/CommonWord", "Detector.Unrestricted.padded_literal"),
        ("thm:word", "Joint", "Rule54/CommonWord", "Detector.Unrestricted.literal_occurrence"),
        ("thm:loader", "Loader", "Rule54/CommonWord", "Detector.Unrestricted.padded_literal"),
        ("thm:loader", "Loader", "Rule54/CommonWord", "Detector.Unrestricted.literal_occurrence"),
        ("thm:loader", "Joint", "Rule54/LogspaceCompile", "Detector.Loader.printable_compact"),
        ("thm:loader", "Joint", "Rule54/TuringLogspace", "Detector.Loader.Printable.to_turing"),
        ("thm:loader", "Joint", "Rule54/TuringLogspace", "Detector.Loader.tape_compact"),
        ("thm:loader", "Loader", "Rule54/variants/LoaderAudit", "Detector.Loader.tape_eight"),
        ("thm:loader", "Loader", "Rule54/variants/LoaderPrinter", "Detector.Loader.middle_linear"),
        ("thm:loader", "Loader", "Rule54/variants/LoaderPrinter", "Detector.Loader.tape_words"),
        ("thm:loader", "Loader", "Rule54/variants/LoaderAudit", "Detector.Loader.tape_both"),
        ("thm:loader", "Loader", "Rule54/variants/LoaderAudit", "Detector.Loader.tape_serialized"),
        ("prop:output", "Joint", "Rule54/Logspace", "Detector.InputSize.middle_lower"),
        ("prop:output", "Joint", "Rule54/TuringLower", "Detector.InputSize.not_turing_logspace"),
        ("thm:marked-row", "Planar", "Rule54/variants/PlanarAudit", "Detector.BankModel.same_observers"),
        ("thm:marked-row", "Planar", "Rule54/variants/PlanarAudit", "Detector.BankModel.compact_display"),
        ("thm:marked-row", "Planar", "Rule54/LoaderGrid", "Compact.Detector.Program.offsets"),
        ("thm:marked-row", "Planar", "Rule54/LoaderGrid", "Compact.Detector.Program.coordinate"),
        ("thm:marked-row", "Planar", "Rule54/LoaderAlignment", "Compact.Alignment.source"),
        ("thm:marked-row", "Planar", "Rule54/LoaderAlignment", "Compact.Alignment.display"),
        ("thm:marked-row", "Planar", "Rule54/LoaderAlignment", "Compact.Alignment.printed"),
        ("thm:marked-row", "Planar", "Rule54/LoaderAlignment", "Compact.Alignment.printed_display"),
    ],
    "rule54-supplement": [
        ("cor:short-marker", "Joint", "Rule54/BankModel", "Detector.BankModel.short_target"),
        ("cor:short-marker", "Early", "Rule54/CommonWord", "Detector.Unrestricted.bank_implementation"),
        ("cor:short-marker", "Early", "Rule54/CommonWord", "Detector.Unrestricted.bank_signal"),
        ("cor:short-marker", "Combined", "Rule54/CommonWord", "Detector.Unrestricted.bank_implementation"),
        ("cor:short-marker", "Combined", "Rule54/CommonWord", "Detector.Unrestricted.bank_signal"),
        ("cor:short-marker", "Joint", "Rule54/EarlyMarker", "Detector.EarlyMarker.phase_test"),
        ("cor:short-marker", "Early", "Rule54/ShortDetector", "Detector.Unrestricted.Short.eight"),
        ("cor:short-marker", "Early", "Rule54/Unrestricted", "Detector.Unrestricted.contiguous"),
        ("cor:short-marker", "Early", "Rule54/CommonWord", "Detector.Unrestricted.literal_occurrence"),
        ("cor:short-marker", "Combined", "Rule54/CombinedRules", "Detector.Combined.first_signal"),
        ("cor:short-marker", "Combined", "Rule54/CombinedRules", "Detector.Combined.emission"),
        ("cor:short-marker", "Combined", "Rule54/CommonWord", "Detector.Unrestricted.padded_literal"),
        ("cor:short-marker", "Combined", "Rule54/CommonWord", "Detector.Unrestricted.literal_occurrence"),
        ("cor:short-marker", "Combined", "Rule54/variants/LoaderPrinter", "Detector.Loader.middle_linear"),
        ("cor:short-marker", "Combined", "Rule54/variants/CombinedAudit", "Detector.Combined.offsets"),
        ("cor:short-marker", "Combined", "Rule54/variants/CombinedAudit", "Detector.Combined.tape_both"),
    ],
    "census": [
        ("cor:exterior", "Joint", "Rule54/BandCount", "Detector.Counts.band_count"),
        ("cor:exterior", "Printed", "Computability/TheoremL", "CA.Weak.Literal.theorem_L"),
        ("cor:exterior", "Occurrence", "Rule54/WalkDecision", "CA.Walk.uniform_decisions"),
        ("thm:F", "Joint", "Rule54/Direct54", "CA.Weak.Staggered.certified"),
        ("thm:F", "Joint", "Rule54/Direct54", "CA.Weak.Staggered.full_read"),
        ("thm:F", "Joint", "Rule54/LowerBound", "CA.Weak.rule54_bound"),
        ("cor:direct-queries", "Occurrence", "Rule54/MixedDirect", "CA.Weak.MixedDirect.mixed_bound"),
        ("cor:direct-queries", "Occurrence", "Rule54/MixedDirect", "CA.Weak.MixedDirect.all_bound"),
        ("cor:direct-queries", "Occurrence", "Rule54/MixedDirect", "CA.Weak.MixedDirect.subsets"),
        ("thm:tower54", "Joint", "Rule54/LowerBound", "CA.Weak.circuits"),
        ("thm:tower54", "Joint", "Rule54/LowerBound", "CA.Weak.all_towers54"),
        ("thm:planar-logspace", "Joint", "Rule54/LowerBound", "CA.Weak.census_bound"),
        ("thm:planar-logspace", "Joint", "Rule54/QueueTransfer", "CA.Weak.ThreeGrid"),
        ("thm:planar-logspace", "Joint", "Rule54/LowerBound", "CA.Weak.three_grid_rules"),
        ("thm:planar-logspace", "Joint", "Rule54/LowerBound", "CA.Weak.three_grid_bound"),
        ("thm:planar-logspace", "Joint", "Rule54/LowerBound", "CA.Weak.unconditional_bound"),
        ("prop:2", "Main", "Universal/Freezing", "CA.freezing_no_shifted_switching"),
        ("prop:2", "Main", "Universal/Freezing", "CA.freezing_not_intrinsically_universal"),
        ("prop:2", "Joint", "Rule54/UniversalCount", "CA.Weak.separation"),
        ("prop:four", "Joint", "Rule54/FourCells", "CA.Weak.FourCells.four"),
        ("prop:four", "Joint", "Rule54/FourCells", "CA.Weak.FourCells.alarm_witness"),
        ("prop:four", "Joint", "Rule54/FourCells", "CA.Weak.FourCells.four_aligned"),
        ("sec:direct-guards", "Occurrence", "Rule54/SparseOccurrence", "CA.Weak.Occurrence.Sparse.transfer"),
        ("sec:direct-guards", "Occurrence", "Rule54/SparseCatalogue", "CA.Weak.Occurrence.Sparse.allPeriodic"),
        ("sec:direct-guards", "Occurrence", "Rule54/SparseCatalogue", "CA.Weak.Occurrence.Sparse.catalogueExact"),
        ("sec:direct-guards", "Occurrence", "Rule54/SparseCatalogue", "CA.Weak.Occurrence.Sparse.histogram"),
        ("sec:direct-guards", "Occurrence", "Rule54/ObserverCounts", "CA.Weak.ObserverCounts.shortened"),
        ("thm:planar-logspace", "Occurrence", "Rule54/ObserverCounts", "CA.Weak.ObserverCounts.cumulative"),
        ("thm:planar-logspace", "Occurrence", "Rule54/ObserverCounts", "CA.Weak.ObserverCounts.above_ten"),
        ("thm:planar-logspace", "Occurrence", "Rule54/ObserverCounts", "CA.Weak.ObserverCounts.ten_counts"),
        ("sec:direct-guards", "Occurrence", "Rule54/SparseCount", "CA.Weak.sparse_direct_bound"),
        ("sec:anywhere", "Occurrence", "Rule54/SparseCount", "CA.Weak.sparse_bound"),
        ("thm:planar-logspace", "Printed", "Computability/TheoremL", "CA.Weak.Literal.theorem_L"),
        ("thm:planar-logspace", "Printed", "Computability/TheoremL", "CA.Weak.Literal.literal_bound"),
        ("thm:planar-logspace", "Printed", "Computability/TheoremL", "CA.Weak.Literal.literal_finite_bound"),
        ("thm:planar-logspace", "Printed", "Computability/TheoremL", "CA.Weak.Literal.literal_pair"),
        ("thm:planar-logspace", "Printed", "Computability/TheoremL", "CA.Weak.Literal.literal_pair_exact"),
        ("thm:planar-logspace", "Printed", "Computability/TheoremL", "CA.Weak.Literal.literal_ten"),
        ("thm:planar-logspace", "Printed", "Rule54/DistinctObservers", "CA.Weak.Literal.chart_distinct"),
        ("thm:planar-logspace", "Printed", "Computability/TheoremL", "CA.Weak.Literal.OnTapes.uniform"),
        ("thm:planar-logspace", "Printed", "Rule54/PlanarPrinter", "CA.Weak.Literal.pair"),
        ("thm:planar-logspace", "Printed", "Rule54/PlanarPrinter", "CA.Weak.Literal.serialized"),
        ("thm:planar-logspace", "Printed", "Rule54/PlanarPrinter", "CA.Weak.Literal.intrinsic"),
        ("thm:planar-logspace", "Planar", "Rule54/PlanarLogspace", "CA.Weak.Planar.bound"),
        ("thm:planar-logspace", "Planar", "Rule54/PlanarLogspace", "CA.Weak.Planar.finite_bound"),
        ("thm:planar-logspace", "Planar", "Rule54/PlanarLogspace", "CA.Weak.Planar.pair"),
        ("lem:readout", "Joint", "Rule54/Complete", "Detector.rule54_grid_range"),
        ("lem:readout", "Joint", "Rule54/QueueTransfer", "CA.Weak.probe_hit"),
        ("thm:planar-logspace", "Occurrence", "Rule54/PlanarRows", "CA.Weak.PlanarRows.direct"),
        ("thm:planar-logspace", "Occurrence", "Rule54/PlanarRows", "CA.Weak.PlanarRows.circuits"),
        ("thm:planar-logspace", "Occurrence", "Rule54/PlanarRows", "CA.Weak.PlanarRows.exteriorCounts"),
        ("thm:planar-logspace", "Occurrence", "Rule54/AlarmGrid", "CA.Weak.FourCells.both"),
        ("thm:planar-logspace", "Occurrence", "Rule54/AlarmPrinter", "CA.Weak.FourCells.printed"),
        ("thm:planar-logspace", "Occurrence", "Rule54/AlarmGrid", "CA.Weak.FourCells.input_exterior"),
        ("thm:planar-logspace", "Planar", "Rule54/PlanarLogspace", "CA.Weak.Planar.filled_bound"),
        ("thm:planar-logspace", "Planar", "Rule54/PlanarLogspace", "CA.Weak.Planar.filled_finite_bound"),
        ("thm:planar-logspace", "Planar", "Rule54/PlanarLogspace", "CA.Weak.Planar.pair_exact"),
        ("thm:planar-logspace", "Occurrence", "Rule54/PlanarRows", "CA.Weak.PlanarRows.direct_filled"),
        ("thm:planar-logspace", "Occurrence", "Rule54/PlanarRows", "CA.Weak.PlanarRows.circuits_filled"),
        ("thm:planar-logspace", "Occurrence", "Rule54/FourCells", "CA.Weak.FourCells.four_filled"),
        ("sec:finite", "Occurrence", "Rule54/SparseCount", "CA.Weak.sparse_finite_bound"),
        ("sec:anywhere", "Joint", "Rule54/UnrestrictedDirect", "CA.Weak.Occurrence.unrestricted"),
        ("sec:anywhere", "Joint", "Rule54/UnrestrictedIntrinsic", "CA.Weak.Alarm.catalogue"),
        ("sec:anywhere", "Occurrence", "Rule54/UnrestrictedCensus", "CA.Weak.unrestricted_census"),
        ("sec:anywhere", "Occurrence", "Rule54/UnrestrictedCount", "CA.Weak.unrestricted_bound"),
        ("lem:guarded-rows", "Joint", "Rule54/CircuitOccurrence", "CA.Weak.CircuitOccurrence.show_row"),
        ("lem:guarded-rows", "Joint", "Rule54/CircuitOccurrence", "CA.Weak.CircuitOccurrence.recover_row"),
        ("thm:circuit-patterns", "Joint", "Rule54/CircuitOccurrence", "CA.Weak.CircuitOccurrence.transfer_mixed"),
        ("thm:circuit-patterns", "Joint", "Rule54/CircuitOccurrence", "CA.Weak.CircuitOccurrence.transfer"),
        ("thm:circuit-patterns", "Occurrence", "Rule54/CircuitRectangles", "CA.Weak.CircuitOccurrence.word_rectangle"),
        ("thm:circuit-patterns", "Occurrence", "Rule54/CircuitRectangles", "CA.Weak.CircuitOccurrence.wordReads"),
        ("thm:circuit-patterns", "Occurrence", "Rule54/CircuitCatalogue", "CA.Weak.CircuitOccurrence.PatternTransfer.sparse"),
        ("thm:circuit-patterns", "Occurrence", "Rule54/CircuitCatalogue", "CA.Weak.CircuitOccurrence.cataloguePatterns"),
        ("sec:10", "Occurrence", "Rule54/UnrestrictedCount", "CA.Weak.unrestricted_lower_bound"),
        ("sec:finite", "Joint", "Rule54/Band", "CA.Band.step"),
        ("sec:finite", "Occurrence", "Rule54/SparseBand", "CA.Weak.Occurrence.Sparse.splice_models"),
        ("sec:finite", "Joint", "Rule54/BandTransfer", "CA.Band.extra"),
        ("sec:finite", "Joint", "Rule54/BandCount", "Detector.Counts.band_count"),
        ("sec:limits", "Joint", "Rule54/Diamond", "Detector.Counts.Diamond.covered"),
        ("sec:limits", "Joint", "Rule54/Diamond", "Detector.Counts.Diamond.total"),
        ("thm:direct-transfer", "Joint", "Rule54/DirectOccurrence", "CA.Weak.Occurrence.direct"),
    ],
    "supplement": [
        ("app:printing", "Occurrence", "Rule54/InstanceBinary", "CA.Weak.InstanceBinary.decode_iff"),
        ("app:printing", "Occurrence", "Rule54/InstanceBinary", "CA.Weak.InstanceBinary.read_halts"),
        ("app:printing", "Occurrence", "Rule54/InstancePrinter", "CA.Weak.InstanceBinary.printed"),
        ("app:printing", "Occurrence", "Rule54/AlarmRectangles", "CA.Weak.Rectangles.Strip.represents"),
        ("app:printing", "Occurrence", "Rule54/AlarmRectanglePrinter", "CA.Weak.Rectangles.intrinsic"),
        ("app:printing", "Printed", "Computability/Interpreter", "CA.Effective.fixed_interpreter"),
        ("app:printing", "Printed", "Rule54/LogspaceAccess", "Detector.Loader.Generates.comp"),
        ("app:printing", "Printed", "Rule54/LogspaceAccess", "Detector.Loader.Generates.tabulate"),
        ("app:printing", "Printed", "Rule54/WindowRectangles", "CA.Weak.Rectangles.Window.layout"),
        ("app:printing", "Printed", "Rule54/WindowRectangles", "CA.Weak.Rectangles.Window.represents"),
        ("app:printing", "Printed", "Rule54/WindowPrinter", "CA.Weak.Rectangles.Window.generates"),
        ("app:printing", "Printed", "Rule54/ChangePrinter", "CA.Weak.Literal.changePrinter"),
        ("lem:affine", "Occurrence", "Rule54/AffineRules", "CA.Affine.affine"),
        ("lem:affine", "Occurrence", "Rule54/AffineRules", "CA.Affine.propagates"),
        ("lem:affine", "Occurrence", "Rule54/AffineRules", "CA.Affine.section_iter"),
        ("lem:affine", "Occurrence", "Rule54/TiledSections", "CA.Affine.read_tame"),
        ("lem:affine", "Occurrence", "Rule54/TiledSections", "CA.Affine.unpack_pack"),
        ("lem:affine", "Occurrence", "Rule54/TiledSections", "CA.Affine.cells_eq"),
        ("lem:affine", "Occurrence", "Rule54/AffineAutomaton", "CA.Affine.finite_states"),
        ("lem:affine", "Occurrence", "Rule54/AffineAutomaton", "CA.Affine.digits_cover"),
        ("lem:affine", "Occurrence", "Rule54/AffineAutomaton", "CA.Affine.automatic"),
        ("lem:affine", "Occurrence", "Rule54/GridAutomaton", "CA.GridCarry.acceptsGrid_iff"),
        ("lem:affine", "Occurrence", "Rule54/AffineDecision", "CA.Affine.rectangles_iff"),
        ("lem:affine", "Occurrence", "Rule54/AffineDecision", "CA.Affine.source_decider"),
        ("lem:affine", "Occurrence", "Rule54/AffineDecision", "CA.Affine.not_weak"),
        ("lem:affine", "Occurrence", "Rule54/AffineRules", "CA.Affine.classification"),
        ("lem:affine", "Occurrence", "Rule54/AffineDecision", "CA.Affine.decisions"),
        ("sec:decidable", "Occurrence", "Rule54/WalkRules", "CA.Walk.spreading_iff"),
        ("sec:decidable", "Occurrence", "Rule54/WalkRules", "CA.Walk.frontier"),
        ("sec:decidable", "Occurrence", "Rule54/WalkDecision", "CA.Walk.additional"),
        ("sec:decidable", "Occurrence", "Rule54/WalkDecision", "CA.Walk.classification"),
        ("sec:decidable", "Occurrence", "Rule54/WalkDecision", "CA.Walk.tiled_decisions"),
        ("sec:decidable", "Occurrence", "Rule54/WalkDecision", "CA.Walk.uniform_decisions"),
        ("sec:decidable", "Occurrence", "Rule54/WalkDecision", "CA.Walk.not_weak"),
        ("tab:cuts", "Occurrence", "Rule54/SparseBand", "CA.Weak.Occurrence.Sparse.seam_models"),
        ("tab:cuts", "Occurrence", "Rule54/SparseBand", "CA.Weak.Occurrence.Sparse.band_models"),
        ("tab:cuts", "Joint", "Rule54/BandTables", "CA.Band.all_cases"),
        ("app:short-orbits", "Occurrence", "Rule54/ShortRules", "CA.Short.numbering"),
        ("app:short-orbits", "Occurrence", "Rule54/ShortRules", "CA.Short.idempotent"),
        ("app:short-orbits", "Occurrence", "Rule54/ShortRules", "CA.Short.orbit"),
        ("app:short-orbits", "Occurrence", "Rule54/ShortDecision", "CA.Short.search_iff"),
        ("app:short-orbits", "Occurrence", "Rule54/ShortDecision", "CA.Short.rectangles_iff"),
        ("app:equal-pairs", "Occurrence", "Rule54/FrozenRules", "CA.Frozen.propagation"),
        ("app:equal-pairs", "Occurrence", "Rule54/FrozenRules", "CA.Frozen.reached_iff"),
        ("app:equal-pairs", "Occurrence", "Rule54/FrozenRules", "CA.Frozen.colour"),
        ("app:equal-pairs", "Occurrence", "Rule54/GridAutomaton", "CA.GridCarry.acceptsNFA_iff"),
        ("app:equal-pairs", "Occurrence", "Rule54/FrozenAutomaton", "CA.Frozen.advance_iff"),
        ("app:equal-pairs", "Occurrence", "Rule54/FrozenDecision", "CA.Frozen.rectangles_iff"),
    ],
    "rule110": [
        ("prop:two81", "Main", "Universal/Stripe81/Two", "CA.Stripe.Two.readout"),
        ("prop:two81", "Main", "Universal/Stripe81/Two", "CA.Stripe.Two.runs"),
        ("prop:two81", "Main", "Universal/Stripe81/Two", "CA.Stripe.Two.exchanged"),
        ("thm:D", "Main", "TheoremD", "CA.theorem_D"),
        ("tab:110", "Main", "TheoremD", "CA.table_D"),
        ("tab:110", "Main", "TheoremD", "CA.tableD_rules"),
        ("tab:110", "Main", "TheoremD", "CA.tableD_delay"),
        ("prop:strip110", "Joint", "Rule54/Shield", "CA.Direct110.Shield.orbit"),
        ("prop:strip110", "Joint", "Rule54/Shield", "CA.Direct110.Shield.sample"),
        ("prop:strip110", "Joint", "Rule54/ShieldTransfer", "CA.Weak.strip110_read"),
        ("sec:cook", "Joint", "Rule54/ShieldTransfer", "CA.Weak.strip110_universal"),
        ("sec:cook", "Joint", "Rule54/UniversalCount", "CA.Weak.lower_bound"),
        ("sec:cook", "Joint", "Rule54/CookTransfer", "CA.Weak.circuit"),
        ("sec:repeated110", "Joint", "Rule54/Direct110", "CA.Direct110.orbit"),
        ("sec:repeated110", "Joint", "Rule54/Direct110", "CA.Direct110.sample"),
        ("sec:repeated110", "Joint", "Rule54/Direct110", "CA.Direct110.exchange_orbit"),
        ("sec:repeated110", "Joint", "Rule54/Unrestricted110", "CA.Weak.Unrestricted110.tile_sites"),
        ("sec:repeated110", "Joint", "Rule54/Unrestricted110", "CA.Weak.Unrestricted110.aligned_word"),
        ("sec:repeated110", "Joint", "Rule54/Unrestricted110", "CA.Weak.Unrestricted110.aligned_word_exchange"),
        ("sec:repeated110", "Joint", "Rule54/Unrestricted110", "CA.Weak.Unrestricted110.detects_word"),
        ("sec:repeated110", "Joint", "Rule54/Unrestricted110", "CA.Weak.Unrestricted110.detects_word_exchange"),
        ("sec:repeated110", "Joint", "Rule54/Unrestricted110", "CA.Weak.Unrestricted110.unrestricted"),
    ],
    "clock": [
        ("sec:separate", "Joint", "Rule54/FreeWord", "Detector.Unrestricted.support"),
        ("sec:separate", "Joint", "Rule54/Unrestricted", "Detector.Unrestricted.sparse"),
    ],
}
KINDS = {"app": "Appendix", "thm": "Theorem", "lem": "Lemma", "prop": "Proposition", "sec": "Section",
         "fig": "Figure", "tab": "Table"}


def link(file, name, audit):
    path = LEAN / (file + ".lean")
    source = path.read_text()
    pattern = (r"^(?:theorem|def|structure|inductive) ((?:\w+\.)*" +
               re.escape(name.split(".")[-1]) + r")(?![\w.'])")
    matches = [d for d in re.finditer(pattern, source, re.M)
               if name == d[1] or name.endswith("." + d[1])]
    if len(matches) > 1:
        # WaveKinds gives both layouts a theorem named wave_kinds. Identify
        # its explicit enclosing namespace instead of linking both to the first.
        def qualified(d):
            scopes = re.findall(r"^namespace ([\w.]+)$", source[:d.start()], re.M)
            return scopes and f"{scopes[-1]}.{d[1]}" == name
        matches = [d for d in matches if qualified(d)]
    if len(matches) != 1:
        raise ValueError(f"Cannot uniquely locate {name} in {path}")
    line = 1 + source.count("\n", 0, matches[0].start())
    checker = LEAN / AUDITS[audit]
    roots = checker.read_text()
    if audit in {"Early", "Loader", "Combined"}:
        roots += (LEAN / "Rule54/variants/Audit.lean").read_text()
    if audit == "Serial" and path.stem == "SerialPair":
        if "let names := CA.SerialLine.pairRoots ++" not in roots:
            raise ValueError("SerialAudit no longer includes the host-specific theorem roots")
        roots = path.read_text().split("def pairRoots", 1)[1]
    if not re.search("``" + re.escape(name) + r"\b", roots):
        raise ValueError(f"{name} missing from {checker}")
    # Companion replays import the same declaration names in different banks.
    if audit in {"Early", "Loader", "Combined"} or file == "Rule54/CommonWord":
        name = f"{audit} · {name}"
    return f"[{name}](../lean/{file}.lean#L{line})"


def check_census_directory():
    """Match the directory and its direct probe rows to the catalogue and cut tables."""
    cuts = (ROOT / "census/band-cuts.tex").read_text()
    cut_rows = re.findall(r"^([\d, ]+) &.*&\s*(\d+)\s*&\s*(\d+)\\\\", cuts, re.M)
    positions = [(int(n), f"${h},{c}$") for row, h, c in cut_rows for n in row.split(",")]
    cut_hosts = dict(positions)
    if len(positions) != 43 or len(cut_hosts) != 43:
        raise ValueError("Expected 43 distinct direct hosts in the cut tables")
    expected = []
    direct = {}
    with (LEAN / "Rule54/aliases.csv").open() as f:
        for row in csv.DictReader(f):
            if row["weak_proof"] == "Cook":
                continue
            host = wolfram.from_lean(int(row["host"]))
            other = wolfram.from_lean(int(row["exchange"]))
            kind = {"A": "a", "G": "c", "F": "b" if host in cut_hosts else "d"}[row["weak_proof"]]
            expected.append((kind, str(host) if host == other else f"{host}/{other}"))
            if row["weak_proof"] == "F":
                direct[host] = cut_hosts.get(host, "---")
    directory = (ROOT / "census/census-directory.tex").read_text()
    printed = re.findall(r"\\host([abcd])\{([\d/]+)\}", directory)
    if len(printed) != 335 or sorted(printed) != sorted(expected):
        raise ValueError("The census directory differs from the catalogue or cut tables")
    index = (ROOT / "census/census-index.tex").read_text()
    targets = re.findall(r"\\probe(?:nums|targets)\{([\d,\s]+)\}[^&]*&[^&]*&([^&]*)&"
                         r"(?:[^&]*&){3}\s*(\d+)\\\\", index)
    probes = [(int(n), cut.strip(), int(k)) for row, cut, k in targets for n in row.split(",")]
    if sorted((n, cut) for n, cut, _ in probes) != sorted(direct.items()):
        raise ValueError("Direct hosts must each have one probe row with the catalogue cut")
    check_direct_histogram(index, {n: k for n, _, k in probes})


def check_direct_histogram(index, sites):
    """Check the direct histogram and cumulative totals against the Lean theorems."""
    tex = (ROOT / "census/host-guards.tex").read_text()
    lean = (LEAN / "Rule54/SparseCatalogue.lean").read_text()
    statement = lean.split("theorem histogram", 1)[1].split(":= by", 1)[0]
    sizes, counts = (list(map(int, row.split(",")))
                     for row in re.findall(r"\[([\d,\s]+)\]", statement))
    if len(sizes) != len(counts) or not counts:
        raise ValueError("Malformed Sparse.histogram")
    expected = [(k, count) for k, count in zip(sizes, counts) if count]

    def cells(table, label):
        row = table.split(label, 1)[1].split(r"\\", 1)[0]
        return [int(value) for value in row.split("&")[1:]]

    if (sorted(Counter(sites.values()).items()) != expected or
            cells(tex, "Specified cells") != [k for k, _ in expected] or
            cells(tex, "Direct classes") != [count for _, count in expected]):
        raise ValueError("The printed direct witness counts differ from Sparse.histogram")

    lean = (LEAN / "Rule54/ObserverCounts.lean").read_text()
    statement = lean.split("theorem shortened", 1)[1].split(":= by", 1)[0]
    shortened = re.findall(r"\((\d+),\s*(\d+)\)", statement)
    if not shortened or any(sites.get(wolfram.from_lean(int(n))) != int(k) for n, k in shortened):
        raise ValueError("The printed probe rows differ from ObserverCounts.shortened")

    table = index.split(r"\runin{Cumulative counts.}", 1)[1]
    statement = lean.split("theorem cumulative", 1)[1].split(":= by", 1)[0]
    limits = list(map(int, re.search(r"\[([\d,\s]+)\]", statement)[1].split(",")))
    totals = [tuple(map(int, row.split(","))) for row in re.findall(r"\(([\d,\s]+)\)", statement)]
    rows = ["Classes", "Rules", "Bitmap classes", "Bitmap rules"]
    if (cells(table, "Site limit") != limits or len(limits) != len(totals) or
            any(len(row) != len(rows) for row in totals) or
            [cells(table, key) for key in rows] != [list(row) for row in zip(*totals)]):
        raise ValueError("The printed cumulative counts differ from ObserverCounts.cumulative")


def check_rule110_table():
    """Compare the two columns and caption delays with all certified readout parameters."""
    paper = (ROOT / "census/rule110.tex").read_text()
    before, after = paper.split(r"\label{tab:110}", 1)
    caption = before.rsplit(r"\caption", 1)[1]
    delays = re.search(r"(\d+) in rule (\d+), (\d+) in rule (\d+) and (\d+) elsewhere",
                       " ".join(caption.replace("~", " ").split()))
    if not delays:
        raise ValueError("Cannot read the Rule 110 delays from the table caption")
    d1, r1, d2, r2, default = map(int, delays.groups())
    exceptions = {r1: d1, r2: d2}
    table = after.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    printed = []
    for row in table.strip().removesuffix(r"\\").split(r"\\"):
        cells = [cell.strip().strip("$") for cell in row.split("&")]
        if len(cells) != 14:
            raise ValueError(f"Malformed Rule 110 table row {row}")
        for col in (0, 7):
            rule, exchange = map(int, cells[col].split("/"))
            w, h, g, s, p, v = map(int, cells[col + 1:col + 7])
            printed.append((wolfram.to_lean(rule), wolfram.to_lean(exchange),
                            w, h, g, exceptions.get(rule, default), s, p, v))

    lean = (LEAN / "TheoremD.lean").read_text()
    rows = lean.split("def certifiedD", 1)[1].split("def tableD", 1)[0]
    certified = [(*map(int, params.split(",")), int(bit == "true"))
                 for params, bit in re.findall(r"⟨⟨([0-9,\s-]+),\s*(true|false)⟩", rows)]
    if len(certified) != 26 or sorted(printed) != sorted(certified):
        raise ValueError("The Rule 110 layout parameters differ from CA.certifiedD")


def check_intrinsic_tables():
    """Compare printed digits and physical dimensions with the audited literals."""
    paper = (ROOT / "intrinsic/intrinsic.tex").read_text()
    cubic = (ROOT / "intrinsic/cubic.tex").read_text()

    def table(source, label):
        text = source.split(r"\label{" + label + "}", 1)[1].split(r"\bottomrule", 1)[0]
        for row in text.splitlines():
            if "&" in row:
                yield [col.strip() for col in row.split(r"\\", 1)[0].split("&")]

    def plain(text):
        return re.sub(r"\\(?:textbf|lookupcell)\{([^{}]+)\}", r"\1", text)

    rows = []
    for j, digits, *cells in table(cubic, "tab:3312"):
        if not j.isdecimal():
            continue
        expected = format(len(rows), "03b")[::-1]
        if int(j) != len(rows) or digits != expected:
            raise ValueError(f"Unexpected lookup index {j} or binary digits {digits}")
        rows.append("".join(map(plain, cells)))

    lean = (LEAN / "Universal/WaveKinds.lean").read_text()
    witness = lean.split("theorem lookup3312", 1)[1].split(":= by", 1)[0]
    tested = ["".join(re.findall("[XD]", row))
              for row in re.findall(r"\[([XD,\s]+)\]", witness)]
    if rows != tested or len(rows) != 8 or any(len(row) != 8 for row in rows):
        raise ValueError("The printed veto matrix differs from CA.WaveExample.lookup3312")

    bits = ("0", "1", "2a", "2o", "3", "4")

    def cases(n, offset):
        return "".join(k for i, k in enumerate(bits) if n & (1 << (offset + i)))

    printed, groups = [], {}
    for rule, group, name, _signal, _wire, width, ticks, exchange in table(paper, "thm:A"):
        if not exchange.isdecimal():
            continue
        n = wolfram.to_lean(int(plain(rule)))
        if name != f"B{cases(n, 0)}/S{cases(n, 6)}":
            raise ValueError(f"Wrong rule name for {plain(rule)}")
        printed.append((n, wolfram.to_lean(int(exchange)), int(width), int(ticks)))
        groups.setdefault(int(group), []).append(n)

    source = (LEAN / "TheoremA.lean").read_text()
    costs = source.split("def hostCosts", 1)[1].split("theorem hostCosts_distinct", 1)[0]
    certified = [tuple(map(int, row.split(","))) for row in re.findall(r"⟨([0-9,\s]+)⟩", costs)]
    if len({n for n, *_ in certified}) != 13 or sorted(printed) != sorted(certified):
        raise ValueError("The rule numbers, exchanges or costs differ from CA.hostCosts")

    compact = paper.split(r"\label{cor:compact}", 1)[1].split(r"\end{corollary}", 1)[0]
    examples = [(int(rule), int(side), int(delay)) for side, delay, rule in
                re.findall(r"\$\((\d+),(\d+)\)\$\s+in\s+(\d+)", compact.replace("{,}", ""))]
    hosts = (LEAN / "Universal/CompactHosts.lean").read_text()
    binary = [(wolfram.from_lean(int(n)), int(side), int(delay)) for n, side, delay in
              re.findall(r"Runs \(Rule\.ofNat (\d+)\)\.ca\.step \(VN f\)\.step (\d+) (\d+)", hosts)]
    if len(binary) != 2 or sorted(examples) != sorted(binary):
        raise ValueError("The compact binary costs differ from CA.Compact's two host examples")

    shared = source.split("theorem shared_tiles :", 1)[1].split(":=", 1)[0]
    aliases = {int(n): int(rep) for n, rep in re.findall(r"T(\d+)\.tiles = T(\d+)\.tiles", shared)}
    if set(groups) != set(range(1, 10)):
        raise ValueError("Expected nine physical tile sets")
    # The entries that vary within a tile set are precisely the unused ones
    # in the replay of all 128 cases per host (data/replay_tiles.py).
    entries = [prefix + bit for prefix in "BS" for bit in bits]
    exceptions = []
    for group, hosts in sorted(groups.items()):
        if len({aliases.get(n, n) for n in hosts}) != 1:
            raise ValueError(f"Tile set {group} disagrees with CA.shared_tiles")
        varying = [entry for i, entry in enumerate(entries)
                   if len({(n >> i) & 1 for n in hosts}) == 2]
        if varying:
            exceptions.append(f"{' and '.join(varying)} in set~{group}")
    expected = "consult every entry except " + " and ".join(exceptions) + "."
    if expected not in " ".join(paper.split()):
        raise ValueError("The stated free entries differ from the rule variants in Theorem 2")


GUIDES = {
    "finite-start": """Use [`import Strong`](../lean/Strong/README.md#one-import-for-both-layouts)
for both hosts and layouts. `CA.Strong.correct` takes a machine and tape.
`CA.Strong.binary` uses the [binary instance format](../lean/Rule54/InstanceBinary.lean).
The [Mathlib supplement](../lean/Computability/README.md) proves completeness
under computable many-one reductions on arbitrary lists for both schedules
and both polarities.
It checks the reduction from a universal partial recursive evaluator
and primitive recursiveness of the exact list on all bit strings.
For the four-site test in Theorem 2, `CA.Strong.marker_large` adds a second terminal
to the serial start. `import Computability.Marker` gives completeness
for unrestricted search on either uniform background.

For the single diagonal of Theorem 1, use `CA.SerialLine.anyTick453`
or `anyTick461`. Every first hit on an encoded list is even, so `rule453` and `rule461` use
the same list `Planar.anySites`. Appendix B of the [finite-start supplement](#finite-start-supplement) gives the parallel benchmark
with `CA.AnyTick.sites`. The [source map](finite-start/builds.md) identifies the
modules in each of the [four builds](../lean/Strong/README.md#reproduce).
To follow a signal across a slot boundary, start with the
[finite strip](../lean/Strong/Common/HStrip.lean) and
[its repetition](../lean/Strong/Common/HRepeat.lean). The Common files
for `GateSystem`, `GateRealize` and `GateReality` describe the nine-diagonal
layout. The One columns link to the generators for the two-lane serial
loader. The links to `Interior` and `Patch` show the templates. Both serial builds
audit the [specialised proofs](../lean/Strong/Serial/geometry.py) for two lanes.
Colour exchange complements both start and observation. The paper
deduces sampling at powers of two from the exact time formula.

**Joint** checks finite-cone search and affine-grid decidability for the 804
confined classes of Theorem 3. Nonuniversality assumes source undecidability and effective
composition with the checker. Section 8.1 gives written proofs of the encoder's
space bound and completeness under logspace many-one reductions. With a
[fixed interpreter](../lean/Computability/Interpreter.lean) an $n$-bit
description gives initial radius $O(n+1)$ and $O((n+1)\\log(n+2))$
printed coordinate bits.
The general radius lower bound assumes the
source can run bounded searches using the proposed encoder.""",
    "finite-start-supplement": """Appendix A gives the packed delay and the clearance checks for the
single-diagonal controller. Appendix B gives the nine-diagonal installation.
Appendix C derives the counts for the one-state compiler example. Appendix D
proves the finite-memory obstruction and separates the checked burst and
spacing bounds from the written limiting-density argument. Zero limiting
density applies to the prescribed reference history. On a halting input,
the argument for the printed start ends at its first hit.""",
    "intrinsic": """**Main** checks the block simulations, costs and exact reset. Translating
rule 3506 separates stationary simulation from simulation with drift. The alternative
[common clock](../lean/Universal/Clock/README.md#routing) requires positive
size, a periodic program with local wires and single-use ports, an injective
code, legal register initialization and a schedule for every configuration.
The [per-host bounds](../lean/BalancedHosts.lean) in the verification table combine
the [balanced layout](../lean/Universal/BalancedPlane.lean) with the
[two-block count](../lean/Universal/BlockLower.lean) for 26 hosts. At the
constant 110, the Lean proof chooses a hard target for each host separately.
For each target alphabet of size at least four, the finite-torus lemma in
Section 3.2 computes one target giving the same bound across all 4,096
binary isotropic cross rules. This is the written lower bound in Theorem 3.
The pinned Lean comments use earlier lemma numbers. The operation tiles,
assembly and signal classification now appear in Lemmas 3, 4 and 5 respectively.
The [operation proofs](../lean/Universal/WaveKinds.lean) cover the original
cubic and balanced layouts. The [compact cubic layout](../lean/Universal/Compact.lean)
uses eight operations. Its [cost proof](../lean/Universal/CompactHosts.lean) applies
to every alphabet of at least two symbols in all 26 hosts.
Theorem 1 gives worst-case block side and delay of order
$q^{5/2}\\sqrt{\\log q}$ in every fixed universal host of Definition 1.
The block area counts host cells per encoded target cell, and the delay
counts host ticks per target step. The same target sequence
forces both lower bounds for all hosts, even with drift and unrestricted delay.
The paper applies the transfer to the grouped
[operations](../lean/Universal/Street.lean). The [Lean proof](../lean/BalancedHosts.lean)
uses rule 3506 as the reference host.
For Theorem 1A the [finite count](../lean/Universal/TypicalLower.lean)
limits the exceptions in any fixed binary host to $4q^{q^5-1}$ tables for
$q\\ge1024$. The [transfer from 3506](../lean/BalancedHosts.lean) gives one
family of density at least $1-4/q$ for all finite-alphabet hosts.
The direct two-block count for general alphabets, rectangular bounds and finite search
for hard targets on tori are also written arguments.
See the [intrinsic supplement](#intrinsic-supplement) for smaller alphabets
and the 64-run and 40-run tile tests.

For Proposition 2, **Joint** checks the reduction on a doubly periodic exterior.
Given the block code, side and time, `periodic_at` supplies the fixed square.
The [Mathlib supplement](../lean/Computability/Periodic.lean) checks
computable enumerability for finite changes to a doubly periodic plane.
The article proves hardness and gives the fixed-corner square and
unrestricted four-probe tests on the same start. It also gives a
counterexample with drift. Appendix E of the supplement treats drifting rectangles.
For uniform exteriors, see [finite-start computation](#finite-start-computation).""",
    "optimisations": """**Main** checks the radius-three constructions of Appendix A.
Each target gets its own 37-state rule, which shares states across phases.
The lower bounds for
disjoint record alphabets use written arguments and a separate
[enumeration for binary records](../data/binary_radius.py).

Appendix B traces a binary example in the original cubic layout. The
compact corollary shortens each side by twelve operations and proves
exact reset again at the new delay. **Main** checks the
64-run test for the projected street and the 40-run universality criterion
using the cubic storage exits, as well as the four- and six-state universal
rules. Appendix C states and proves Theorem 5 on still wires.
Appendix D compares three physical signal mechanisms. The [main article](#intrinsic-universality) gives the two-wave
invariant, balanced lookup and physical seam argument.""",
    "rule54": """Theorem 1 combines a fixed interpreter with the printer of Theorem 4.
The [alignment proof](../lean/Rule54/LoaderAlignment.lean) keeps both periods and
their phases fixed. Theorem 5 gives the marked row used by the
[planar census](#pattern-occurrence). Both the word and the eight probes
must work at every translation and time, including during loading.

The **Audit** column distinguishes [four programs](../lean/Rule54/Unrestricted.md#reproduction).
**Joint** and **Loader** check the [long word](../lean/Rule54/LiteralWord.lean).
**Early** and **Combined** change the signalling production and check the
[short word](../lean/Rule54/ShortLiteral.lean). All four use the same
[bank model](../lean/Rule54/BankModel.lean) and check two extra cells on
the left and one on the right. The [kernel replay](../lean/Rule54/kernel/README.md)
combines 28,314 collision cases in 56 batches with separate checks of
stationary words and subtractors. Lean checks the checkpoint induction
for the programs and seeds used in these builds. Section 3 proves the
invariant for every program and queue satisfying the stated hypotheses.
The [observer replay](../lean/Rule54/observer.py) checks the entire station
at index 106,009 in all 396 phases, the four train offsets and the station
probe search over 648 cases in §4. It also checks the station at index
2,049 for the shorter marker in Appendix C.

**Loader** and **Combined** check the input encoding of §5. Their
`tape_both` theorems give one packet for both tests with fixed periods and
$O(n+1)$ middle bits on $n$ input bits for a fixed machine. The tests
have separate existential witnesses. Lean checks release and the absence
of earlier signals.
The [checkpoint induction](../lean/Rule54/Physical.lean) locates a crossing
between successive reads. In the [planar audit](../lean/Rule54/variants/PlanarAudit.lean),
`same_observers` identifies the two programs' target patterns.
On a halt, `compact_display` locates the word with both margins on the
new orbit. In the paper, Lemma 2 gives the unique crossing within a
signalling read. The corollary in §4 extends each eight-probe match to
the padded word at that place and time. The resulting uniqueness in
Theorems 1 and 4 concerns the printed rows. This part of the proof
is written.""",
    "rule54-supplement": """[Appendix A](rule54/encounters.tex) gives the collision tables
and clearances. Appendix B derives the size of the one-state example
from the [same stack as finite-start](finite-start/supplement.tex)
and counts tag deletions, queue reads and elementary steps through
the release sweep. The elementary time bound ends when the interpreter's
leading frame reaches the head of the queue. Appendix C gives the
shorter marker checked by **Early** and **Combined**. The change of guard
for planar rules 909 and 3186 is a written calculation with a
[48-alignment replay](../lean/Rule54/observer.py). The census
certificates still use the long marker.
The [separate clock proof](#separate-clock-for-rule-54) uses nineteen sites.""",
    "census": """Theorem 1 transfers any finite query containing both colours to 26
circuit layouts and their exchanges. **Joint** recovers a whole source
row from a guarded nonconstant readout. The tests for the eight marked
source sites use ten probes on the wires and twelve on the stripe.
**Occurrence** checks [whole block interiors at the read tick](../lean/Rule54/CircuitPictures.lean)
and applies the general result to the [catalogue](../lean/Rule54/CircuitCatalogue.lean).
The same input table supports the two or four extra guards, filled
rectangles for contiguous mixed words and squares when the width covers
two block rows. See the [circuit calculations](../data/search/unrestricted-circuits.md)
and the separate [padded display proof](../lean/Rule54/CircuitSquare.lean).

For the corollary to Theorem 3, **Occurrence** checks [one probe per site](../lean/Rule54/MixedDirect.lean)
for every mixed query in 236 direct classes (470 rules). Together with the
26 circuit classes this gives 262 classes with equivalence for every mixed
query, independently of the marked row theorem or any computation in Rule 54.
In 88 direct classes (176 rules) monochromatic queries work too.
These direct codes repeat vertically.
The [bitmap witnesses](../lean/Rule54/SparseCatalogue.lean) use a separate
choice of layouts, including the paired code for 604. Compare the
[periodic and cut probe tables](../lean/Rule54/SparseTables.lean#L22-L67).

For Theorem 4, [`direct`](../lean/Rule54/DirectOccurrence.lean#L299)
asserts the existence of an encoding and pattern satisfying
[`Transfers`](../lean/Rule54/DirectOccurrence.lean#L29). To inspect the
[rectangle](../lean/Rule54/DirectOccurrence.lean#L100), follow the proofs
from [aligned source display to host match](../lean/Rule54/DirectOccurrence.lean#L107)
and from [arbitrary host match to masked source occurrence](../lean/Rule54/DirectOccurrence.lean#L130).

For Proposition 2, [`alarm_witness`](../lean/Rule54/FourCells.lean#L357) and
[`four_filled`](../lean/Rule54/FourCells.lean#L484) assume intrinsic universality
and obtain a block side and delay. The written argument applies whenever
the host simulates the specified 33-state automaton with the given parameters.
Appendix F of the supplement works out the column alarm in 3506. The
intrinsic paper uses a separate 34-state construction.

For Theorem 5 the [Rule 54 marked row](#elementary-rule-54) supplies the
source signal in the 296 direct and 26 circuit classes. The remaining
thirteen use the alarm. **Joint** checks three distinct grid sites in all
335 classes. **Occurrence** checks at most ten sites in every direct class.
**Planar** checks the packet and fixed decoder for each
source machine and initial state. **Printed** checks all three tests on
one plane, including [distinct coordinates](../lean/Rule54/DistinctObservers.lean)
for both colour choices. One printer per host takes arbitrary binary
strings, including malformed ones. [Ten sites](../lean/Computability/TheoremL.lean)
suffice in 334 classes (648 rules). Only the witnesses for 131 and 1775
use twelve. For 152 rules in 82 classes a second
printer outputs a bitmap of changes to a fixed reference plane.
The [printer specifications](../lean/Rule54/PrintedPlane.lean) cover the
single-work-tape space bound, the $O(n+1)$ bits of tiled description on
$n$ input bits and reconstruction from the bitmap. For both starts and
references, [partition validity](../lean/Rule54/PrintedRectangles.lean#L7)
checks that every rectangle is nonempty and exactly one record supplies
the colour at each site. In 42 of the 82 classes either uniform exterior
makes the same searches decidable. The entries for the exterior comparison
identify the ingredients of its written proof.

The [Rule 110 note](#rule-110-and-prediction) assumes Cook's compiler for
one additional rectangle class. The simultaneous tests still cover 335 classes.""",
    "supplement": """The [host index](census/census-index.tex) leads to the column,
circuit, guard and cut tables. [Appendix G](census/census-printing.tex)
gives the literal tile printers.

In Appendix H **Occurrence** checks an [affine decision procedure](../lean/Rule54/AffineDecision.lean)
on arbitrary piecewise-periodic planes. The four rules add three classes
to the confinement bound, giving 807 classes (1,580 rules) on finite
changes to either uniform plane. The combined procedures cover 809 classes
(1,584 rules) on uniform finite changes and 26 classes (46 rules) on
tiled starts. The short orbits and propagation of equal pairs cover
eighteen classes already passing confinement.""",
    "rule110": """**Main** checks the two-addition Rule 54 circuit for rule 131
and the Rule 110 simulations in Theorem 1. This index compares the
readout table and its caption with the [26 certified layouts](../lean/TheoremD.lean).
**Joint** checks the protected strip and repeated encoding in rule 1283.
The Rule 110 halting tests assume Cook’s compiler.

Section 4 gives written point-prediction reductions. Proposition 3 proves
P-completeness under logspace reductions for the thirteen intrinsic classes.
The published results for two freezing classes use NC reductions.
The transfer to 27 further classes assumes logspace hardness of Rule 110
point prediction, independently of Cook’s halting test.""",
    "clock": """**Joint** checks the separate clock and the resulting nineteen-site
test for the Rule 54 halt word. The [Rule 54 paper](#elementary-rule-54) uses
the eight-site test.""",
}


def check_references(paper, aux):
    """The shared bibliography selects entries from each article's previous run."""
    cited = {key.strip() for group in re.findall(r"\\citation\{([^}]+)\}", aux)
             for key in group.split(",")}
    listed = re.findall(r"\\bibcite\{([^}]+)\}", aux)
    if not cited or set(listed) != cited or len(listed) != len(cited):
        raise ValueError(f"{paper} bibliography differs from the citations. "
                         f"Missing {sorted(cited - set(listed))}, "
                         f"unused {sorted(set(listed) - cited)}, "
                         f"duplicates {sorted(k for k in set(listed) if listed.count(k) > 1)}")


def labels_for(paper):
    aux = (ROOT / DOCUMENTS[paper][1]).with_suffix(".aux").read_text()
    check_references(paper, aux)
    return {m[1]: (m[2], m[3]) for m in re.finditer(
        r"\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}", aux)}


def result_name(label, labels):
    if label == "cor:direct-queries":
        return "Corollary (one probe per site)"
    if label == "cor:fixed54":
        return f"Theorem {labels[label][0]} (ingredient)"
    if label == "cor:exterior":
        return "Corollary (exterior, ingredient)"
    if label == "cor:even":
        return "Even sampling"
    if label == "cor:complete":
        return f"Corollary {labels[label][0]} (completeness)"
    if label == "cor:short-marker":
        return "Corollary (shorter span)"
    if label == "cor:compact":
        return "Corollary (compact cubic layout)"
    if label == "cor:compact-tables":
        return "Corollary (compact cubic tables)"
    if label == "eq:block-lower":
        return f"Binary side and time ({labels[label][0]})"
    kind = KINDS[label.split(":")[0]]
    result = labels[label][0].replace("$", "").replace("''", "″").replace("'", "′")
    return f"{kind} {result}"


def strong_sources(nine, serial):
    """Cross-reference the paper with four actual check.py module selections."""
    papers = ("finite-start", "finite-start-supplement")
    labels, documents = {}, {}
    for paper in papers:
        pages = labels_for(paper)
        for key, *_ in RESULTS[paper]:
            labels[key] = pages[key]
            documents[key] = Path(DOCUMENTS[paper][1]).name
    manifests = {}
    for layout, folder in (("serial", serial), ("nine", nine)):
        for rule in (453, 461):
            build = folder / f"Rule{rule}"
            data = json.loads((build / "sources.json").read_text())
            if data["layout"] != layout or data["rule"] != rule:
                raise ValueError(f"Wrong layout or rule in {build}")
            for module, entry in data["sources"].items():
                path = Path(entry["path"])
                source = (build / path.name if path.parent == Path("generated")
                          else LEAN / "Strong" / path)
                if source.stem != module or hashlib.sha256(source.read_bytes()).hexdigest() != entry["sha256"]:
                    raise ValueError(f"{build}: stale source {source}")
            manifests[layout, rule] = data["sources"]

    uses = {"Host": [], "HitTimes": ["thm:anytick", "app:panel"]}
    for label, audit, file, _ in (*RESULTS["finite-start"], *RESULTS["finite-start-supplement"]):
        if audit == "Library" or not file.startswith("Strong/"):
            continue
        name = Path(file).name
        uses.setdefault(name, []).append(label)
        # In each indexed audit the linked file must be the selected one.
        for (layout, rule), sources in manifests.items():
            if audit in {"453", "461"} and (layout != "nine" or str(rule) != audit):
                continue
            if audit == "Serial" and layout != "serial":
                continue
            if "/Rule" in file and f"/Rule{rule}/" not in file:
                continue
            expected = file.removeprefix("Strong/") + ".lean"
            if audit == "Serial" and name in {"Interior", "Patch"}:
                expected = f"generated/{name}.lean"
            if sources[name]["path"] != expected:
                raise ValueError(f"{layout} {rule}: wrong source for {file}")

    yield "# Finite-start computation · sources by layout and host\n"
    yield ("Generated from the four retained [build manifests](../../lean/Strong/README.md#identifying-a-build). "
           "The [proof index](../proofs.md#finite-start-computation) gives declaration names and audits. "
           "A dash means the build does not import that module. A generated file is in "
           "the retained `Rule453` directory for Wolfram rule 595 or `Rule461` for rule 603. "
           "Its link goes to the generator. "
           "Each host also covers its colour exchange.\n")
    generators = {
        "GateSystem": "physical.py",
        "GateRealize": "physical.py",
        "GateReality": "geometry.py",
        "Interior": "geometry.py",
        "Patch": "geometry.py",
        "RunBeacon": "geometry.py",
    }
    yield "| Result | Module | One · 595 | One · 603 | Nine · 595 | Nine · 603 |"
    yield "|---|---|---|---|---|---|"
    for name, keys in sorted(uses.items(), key=lambda row: (min(
            ((documents[key], int(labels[key][1])) for key in row[1]), default=("", 0)), row[0])):
        results = ", ".join(f"[{result_name(k, labels)}]({documents[k]}.pdf#page={labels[k][1]})"
                            for k in dict.fromkeys(keys)) or "Rule number"
        cells = []
        for sources in manifests.values():
            if name not in sources:
                cells.append("—")
                continue
            path = Path(sources[name]["path"])
            group = str(path.parent)
            if group == "generated":
                script = generators[name]
                cells.append(f"generated by [{script}](../../lean/Strong/Serial/{script})")
            else:
                cells.append(f"[{group if group != '.' else 'Strong'}](../../lean/Strong/{path})")
        yield f"| {results} | `{name}` | " + " | ".join(cells) + " |"
    yield ""


def generate():
    wolfram.check()
    check_intrinsic_tables()
    check_census_directory()
    check_rule110_table()
    yield "# From each paper to Lean\n"
    yield ("[Finite-start computation](#finite-start-computation) · [Finite-start supplement](#finite-start-supplement) · "
           "[Intrinsic universality](#intrinsic-universality) · "
           "[Intrinsic supplement](#intrinsic-supplement) · "
           "[Elementary Rule 54](#elementary-rule-54) · [Rule 54 supplement](#rule-54-supplement) · "
           "[Pattern occurrence](#pattern-occurrence) · [Census supplement](#census-supplement) · "
           "[Rule 110 and prediction](#rule-110-and-prediction) · "
           "[Separate clock for Rule 54](#separate-clock-for-rule-54) · [Build instructions](README.md#build)\n")
    yield ("Generated by [proofs.py](proofs.py) with the page and result numbers "
           "from the LaTeX builds of the papers, supplements and notes. Each entry points to a declaration "
           "and the build that audits it. The [declaration export](declarations.json) "
           "gives the defining modules and types read from each Lean environment. "
           "The [manifest](manifest.json) identifies the sources and toolchains for the tagged edition.\n")
    yield ("Rule numbers in the papers and audit column follow [Wolfram](README.md#reading-a-rule-number). "
           "Names in Lean and file paths retain their original identifiers. For instance, "
           "`CA.SerialLine.anyTick453` concerns rule 595. "
           "[Convert between the two numberings](wolfram.py) with `python3 papers/wolfram.py 595` "
           "or `python3 papers/wolfram.py --from-lean 453`.\n")
    for paper, rows in RESULTS.items():
        heading, doc = DOCUMENTS[paper]
        labels = labels_for(paper)
        yield f"## {heading}\n"
        yield f"[Open {Path(doc).name}.pdf]({doc}.pdf) · [TeX source]({doc}.tex)\n"
        yield GUIDES[paper] + "\n"
        if paper == "census":
            page = labels["cor:mixed-size"][1]
            yield ("In each of the thirteen alarm classes, consider finite changes to the doubly "
                   "periodic blank tiling. A smallest fixed mixed pattern whose unrestricted occurrence "
                   "problem is $\\Sigma^0_1$-complete under logspace many-one reductions has "
                   f"[three or four sites]({doc}.pdf#page={page}). "
                   "The paper derives the lower bound from decidability for mixed pairs and the "
                   "upper bound from the four-site alarm after a change of reference plane.\n")
        if paper == "supplement":
            number, page = labels["app:452"]
            yield (f"[Appendix {number}]({doc}.pdf#page={page}) follows one input through rule 594. "
                   "[Replay its seam and alignment checks](../lean/Rule54/Circuits/replay_452.py).\n")
            appendix, start = labels["app:witnesses"]
            yield (f"The [index of 335 classes]({doc}.pdf) links each class "
                   f"to its construction in [Appendix {appendix}]({doc}.pdf#page={start}).\n")
        if paper == "rule110":
            number, page = labels["fig:14"]
            yield f"[Figure {number}]({doc}.pdf#page={page}) shows the circuit and its layout for rule 3376.\n"
        yield "| Result | Page | Declaration | Audit |"
        yield "|---|---:|---|---|"
        # A common source can be checked by several independent builds.
        links = {}
        for label, audit, file, name in sorted(rows, key=lambda row: int(labels[row[0]][1])):
            decl = link(file, name, audit)
            title = wolfram.from_lean(int(audit)) if audit.isdecimal() else audit
            links.setdefault((label, decl), []).append(f"[{title}](../lean/{AUDITS[audit]})")
        for (label, decl), audits in links.items():
            result, page = result_name(label, labels), labels[label][1]
            yield (f"| {result} | [{page}]({doc}.pdf#page={page}) | "
                   f"{decl} | {' · '.join(audits)} |")
        yield ""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strong-sources", type=Path, nargs=2, metavar=("NINE", "SERIAL"),
                        help="regenerate the finite-start source map from two retained builds")
    args = parser.parse_args()
    if args.strong_sources:
        rows = strong_sources(*args.strong_sources)
        (ROOT / "finite-start/builds.md").write_text("\n".join(rows))
    (ROOT / "proofs.md").write_text("\n".join(generate()))
