"""Extract current result numbers and pages, and check the Lean audit coverage."""
import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import re
import sys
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
    "Loader2": "Rule54/variants.py",
    "Early": "Rule54/variants.py",
    "Combined": "Rule54/variants.py",
    "Combined2": "Rule54/variants.py",
    "453": "Strong/Rule453/AuditStrong.lean",
    "461": "Strong/Rule461/AuditStrong.lean",
    "Serial": "Strong/Serial/SerialAudit.lean",
    "Zone": "Strong/Zone/ZoneAudit.lean",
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
        ("thm:diamond", "Joint", "Rule54/FiniteOrbit", "CA.FiniteOrbit.cycle_spec"),
        ("thm:diamond", "Joint", "Rule54/FiniteOrbit", "CA.FiniteOrbit.recurrence"),
        ("thm:diamond", "Joint", "Rule54/FiniteOrbit", "CA.FiniteOrbit.representative"),
        ("thm:diamond", "Joint", "Rule54/GridCarry", "CA.GridCarry.solve_iff"),
        ("thm:diamond", "Joint", "Rule54/GridCarry", "CA.GridCarry.Grid.meets_iff"),
        ("thm:diamond", "Joint", "Rule54/GridDecision", "CA.FiniteOrbit.checkFrame_iff"),
        ("thm:diamond", "Joint", "Rule54/GridDecision", "CA.FiniteOrbit.checkOrbit_iff"),
        ("prop:decoder", "Serial", "Strong/Common/PairDecode", "CA.Diagonal.Pair.Echo.decode_field"),
        ("prop:decoder", "Serial", "Strong/Common/PairDecode", "CA.Diagonal.Pair.Echo.field_top"),
        ("prop:decoder", "Serial", "Strong/Common/PairDecode", "CA.Diagonal.Pair.Echo.field_beyond"),
        ("prop:decoder", "Serial", "Strong/Common/PairDecode", "CA.Echo.Port.count_history"),
        ("prop:decoder", "Serial", "Strong/Common/PairDecode", "CA.Echo.Port.decode_execute"),
        ("prop:decoder", "Serial", "Strong/Common/PairDecode", "CA.Echo.Port.execute_top"),
        ("cor:decoder", "Serial", "Strong/Serial/SerialDecode", "CA.Echo.Port.Cross.Layout.Guard.trips_off"),
        ("cor:decoder", "Serial", "Strong/Serial/SerialDecode", "CA.AnyTick.memory_only"),
        ("cor:decoder", "Serial", "Strong/Serial/SerialDecode", "CA.Echo.Port.Cross.Layout.moved_quiet"),
        ("cor:decoder", "Serial", "Strong/Serial/SerialDecode", "CA.AnyTick.after_entry"),
        ("cor:decoder", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.hit_line"),
        ("cor:decoder", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.decode_at_hit"),
        ("cor:decoder", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.age_at_hit"),
        ("cor:decoder", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.decode_first"),
        ("cor:decoder", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.decode_cell"),
        ("cor:decoder", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.decode_row"),
        ("cor:decoder", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.marked_line"),
        ("cor:decoder", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.decode_marked"),
        ("cor:decoder", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.decode_dual"),
        ("lem:zones", "Serial", "Strong/Common/ZoneSchedule", "CA.Echo.Zone.good_next"),
        ("lem:herald", "Serial", "Strong/Common/ZoneTiming", "CA.Echo.Zone.no_offset_difference"),
        ("lem:zone-echoes", "Serial", "Strong/Common/ZoneTiming", "CA.Echo.Zone.herald"),
        ("lem:zone-echoes", "Serial", "Strong/Common/ZoneTiming", "CA.Echo.Zone.lag_ok"),
        ("lem:zone-echoes", "Serial", "Strong/Common/ZoneTiming", "CA.Echo.Zone.alternate_read"),
        ("lem:zone-echoes", "Serial", "Strong/Common/ZoneTiming", "CA.Echo.Zone.park_first"),
        ("lem:zone-echoes", "Serial", "Strong/Common/ZoneTiming", "CA.Echo.Zone.park_old"),
        ("lem:zone-echoes", "Serial", "Strong/Common/ZoneTiming", "CA.Echo.Zone.stop_first"),
        ("lem:herald", "Serial", "Strong/Common/ZoneTiming", "CA.Echo.Zone.zone_echo"),
        ("lem:zone-echoes", "Serial", "Strong/Common/ZoneEcho", "CA.Echo.Zone.hear_clock"),
        ("lem:zone-echoes", "Serial", "Strong/Common/ZoneEcho", "CA.Echo.Zone.hear_park"),
        ("lem:zone-echoes", "Serial", "Strong/Common/ZoneEcho", "CA.Echo.Zone.hear_stop"),
        ("lem:zone-echoes", "Serial", "Strong/Common/ZoneHerald", "CA.Echo.Zone.hear_herald"),
        ("lem:zone-echoes", "Serial", "Strong/Common/ZoneHerald", "CA.Echo.Zone.no_false_herald"),
        ("lem:zone-echoes", "Serial", "Strong/Common/ZoneData", "CA.Echo.Zone.hear_data"),
        ("lem:zone-echoes", "Serial", "Strong/Common/ZoneData", "CA.Echo.Zone.hear_parked"),
        ("prop:zone", "Serial", "Strong/Common/ZoneTheorem", "CA.Echo.Zone.zone_controller"),
        ("prop:zone", "Serial", "Strong/Common/ZoneTheorem", "CA.Echo.Zone.zone_controller_bound"),
        ("prop:zone", "Serial", "Strong/Common/ZoneTheorem", "CA.Echo.Zone.feedback"),
        ("prop:zone", "Serial", "Strong/Common/ZoneTheorem", "CA.Echo.Zone.closed_loop"),
        ("prop:zone", "Serial", "Strong/Common/ZoneTheorem", "CA.Echo.Zone.admissible"),
        ("prop:zone", "Serial", "Strong/Common/ZoneTheorem", "CA.Echo.Zone.physical"),
        ("prop:zone", "Serial", "Strong/Common/ZoneTheorem", "CA.Echo.Zone.alarm_iff"),
        ("prop:zone", "Serial", "Strong/Common/ZoneTheorem", "CA.Echo.Zone.halt_bound"),
        ("prop:zone", "Serial", "Strong/Common/ZoneTheorem", "CA.Echo.Zone.clean_samples"),
        ("prop:zone", "Serial", "Strong/Common/ZoneControl", "CA.Echo.Zone.run_phase"),
        ("prop:zone", "Serial", "Strong/Common/ZoneDevice", "CA.Echo.Zone.query_pin"),
        ("prop:zone", "Serial", "Strong/Common/ZoneDevice", "CA.Echo.Zone.s0_empty"),
        ("prop:zone", "Serial", "Strong/Common/ZoneDevice", "CA.Echo.Zone.choose_a0_3"),
        ("prop:zone", "Serial", "Strong/Common/ZoneDevice", "CA.Echo.Zone.device_on_port"),
        ("prop:zone", "Serial", "Strong/Common/ZoneDevice", "CA.Echo.Zone.within"),
        ("prop:zone", "Serial", "Strong/Common/ZoneDevice", "CA.Echo.Zone.zone_universal"),
        ("thm:polynomial", "Zone", "Strong/Rule453/ZonePair", "CA.ZoneLine.polynomial453"),
        ("thm:polynomial", "Zone", "Strong/Rule453/ZonePair", "CA.ZoneLine.polynomial1739"),
        ("thm:polynomial", "Zone", "Strong/Rule453/ZonePair", "CA.ZoneLine.anyTick453"),
        ("thm:polynomial", "Zone", "Strong/Rule453/ZonePair", "CA.ZoneLine.anyTick1739"),
        ("thm:polynomial", "Zone", "Strong/Rule461/ZonePair", "CA.ZoneLine.polynomial461"),
        ("thm:polynomial", "Zone", "Strong/Rule461/ZonePair", "CA.ZoneLine.polynomial1227"),
        ("thm:polynomial", "Zone", "Strong/Rule461/ZonePair", "CA.ZoneLine.anyTick461"),
        ("thm:polynomial", "Zone", "Strong/Rule461/ZonePair", "CA.ZoneLine.anyTick1227"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneTime", "CA.ZoneLine.Planar.polynomial_hit"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneTime", "CA.ZoneLine.Planar.polynomial_hit_dual"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneTime", "CA.ZoneLine.Planar.polynomial_marker"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneTime", "CA.ZoneLine.Planar.start_bound"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneFinal", "CA.ZoneLine.Planar.any_tick"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneFinal", "CA.ZoneLine.Planar.any_tick_dual"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneFinal", "CA.ZoneLine.Planar.first_time"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneFinal", "CA.ZoneLine.Planar.first_time_dual"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneFinal", "CA.ZoneLine.Planar.first_even"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneFinal", "CA.ZoneLine.Planar.time_bound"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneMarkerReduction", "CA.ZoneLine.Planar.marker_family"),
        ("thm:polynomial", "Zone", "Strong/Common/SourceTime", "Stream15.Moves.moves"),
        ("thm:polynomial", "Zone", "Strong/Common/SourceTime", "Stream15.Moves.width_le"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneLogicLatch", "CA.ZoneLine.Logic.latched"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneLogicLatch", "CA.ZoneLine.Logic.outs"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneBoard", "CA.ZoneLine.Logic.packed_state"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneBoard", "CA.ZoneLine.Logic.register_count"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneBoard", "CA.ZoneLine.Logic.pins"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZonePulse", "CA.ZoneLine.first_zone"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZonePulse", "CA.ZoneLine.alarm_slot"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZonePulse", "CA.ZoneLine.slot_bound"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneLoader", "CA.ZoneLoader.start_writes"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneAssembly", "CA.ZoneLine.Planar.autonomous"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneAssembly", "CA.ZoneLine.Planar.reduction"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneHardware", "CA.ZoneLine.Planar.hardware"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneCount", "CA.ZoneLine.Planar.count"),
        ("thm:polynomial", "Zone", "Strong/Zone/ZoneCount", "CA.ZoneLine.Planar.radius_bound"),
        ("cor:limit", "Zone", "Strong/Zone/ZoneTime", "CA.ZoneLine.Planar.time_limit"),
        ("cor:limit", "Zone", "Strong/Zone/ZoneTime", "CA.ZoneLine.Planar.time_limit_dual"),
        ("prop:value", "Serial", "Strong/Common/SourceValue", "Stream15.Value.halt_form"),
        ("prop:value", "Serial", "Strong/Common/SourceValue", "Stream15.Value.read_core"),
        ("prop:value", "Serial", "Strong/Common/SourceValue", "Stream15.Value.tape_at_halt"),
        ("prop:value", "Serial", "Strong/Common/SourceValue", "Stream15.Value.lost"),
        ("prop:value", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.row_at_hit"),
        ("prop:value", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.source_tape"),
        ("prop:value", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.source_tape_marked"),
        ("prop:value", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.decode_tape"),
        ("prop:value", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.decode_tape_marked"),
        ("prop:value", "Serial", "Strong/Serial/SerialDecode", "CA.SerialLine.Planar.decode_tape_dual"),
        ("prop:quiescent", "Serial", "Strong/Common/Quiescent", "CA.Quiescent.shadow"),
        ("prop:quiescent", "Serial", "Strong/Common/Quiescent", "CA.Quiescent.cone"),
        ("prop:quiescent", "Serial", "Strong/Common/Quiescent", "CA.Quiescent.arrival"),
        ("cor:quiescent", "Serial", "Strong/Common/Quiescent", "CA.Quiescent.ever_live"),
        ("cor:quiescent", "Serial", "Strong/Common/Quiescent", "CA.Quiescent.ever_dead"),
        ("prop:quiescent", "Serial", "Strong/Common/Quiescent", "CA.Quiescent.two_step"),
        ("prop:quiescent", "Serial", "Strong/Common/Quiescent", "CA.Quiescent.thin"),
        ("prop:quiescent", "Serial", "Strong/Common/Quiescent", "CA.Quiescent.orbit"),
        ("prop:quiescent", "Serial", "Strong/Common/Quiescent", "CA.Quiescent.closed"),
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
        ("prop:diamond", "Joint", "Rule54/Diamond", "Detector.Counts.Diamond.confined"),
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
        ("prop:autonomous", "Serial", "Strong/Serial/LogicLatch", "CA.SerialLine.Logic.latched"),
        ("sec:list", "Serial", "Strong/Serial/SerialStart", "CA.SerialLine.Planar.starts"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialObserve", "CA.SerialLine.Planar.draw_sites"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialObserve", "CA.SerialLine.Planar.any_correct"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialObserve", "CA.SerialLine.Planar.anySites"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialObserve", "CA.SerialLine.Planar.cellAtAnyTick"),
        ("sec:beacon", "Serial", "Strong/Serial/SerialObserve", "CA.SerialLine.Planar.cellAtAnyTick_correct"),
        ("lem:compiler", "Zone", "Strong/Common/SourceTime", "Stream15.Moves.width_le"),
        ("prop:cost", "Zone", "Strong/Common/SourceTime", "Stream15.Moves.width_le"),
        ("prop:cost", "Serial", "Strong/Serial/SerialCount", "CA.SerialLine.Planar.count"),
        ("prop:cost", "Serial", "Strong/Serial/SerialCount", "CA.SerialLine.Planar.startup_bound"),
        ("prop:cost", "Serial", "Strong/Serial/SerialCount", "CA.SerialLine.Planar.radius_bound"),
        ("prop:cost", "Serial", "Strong/Serial/SerialCount", "CA.SerialLine.Planar.any_radius_bound"),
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
        ("prop:cost", "Serial", "Strong/Serial/SerialFinal", "CA.SerialLine.Planar.first_time"),
        ("prop:cost", "Serial", "Strong/Serial/SerialFinal", "CA.SerialLine.Planar.first_time_dual"),
        *[("thm:anytick" if test == "anyTick" else "cor:even", "Serial",
           f"Strong/Rule{host}/SerialPair", f"CA.SerialLine.{test}{rule}")
          for host, dual in ((453, 1739), (461, 1227))
          for rule in (host, dual) for test in ("anyTick", "rule")],
        ("prop:flight", "453", "Strong/Common/Flight", "CA.Gate.Flight.unique"),
    ],
    "finite-start-supplement": [
        ("app:parallel", "453", "Strong/Rule453/StrongPair", "CA.Strong.rule453"),
        ("app:parallel", "453", "Strong/Rule453/StrongPair", "CA.Strong.rule1739"),
        ("app:parallel", "461", "Strong/Rule461/StrongPair", "CA.Strong.rule461"),
        ("app:parallel", "461", "Strong/Rule461/StrongPair", "CA.Strong.rule1227"),
        ("app:parallel", "453", "Strong/Rule453/StrongPair", "CA.Strong.anyTick453"),
        ("app:parallel", "453", "Strong/Rule453/StrongPair", "CA.Strong.anyTick1739"),
        ("app:parallel", "461", "Strong/Rule461/StrongPair", "CA.Strong.anyTick461"),
        ("app:parallel", "461", "Strong/Rule461/StrongPair", "CA.Strong.anyTick1227"),
        ("app:parallel", "453", "Strong/Common/FirstHit", "CA.AnyTick.first_even"),
        ("app:parallel", "461", "Strong/Common/FirstHit", "CA.AnyTick.first_even"),
        ("app:parallel", "453", "Strong/Common/Slots", "CA.Echo.recover"),
        ("app:parallel", "453", "Strong/Common/Bank", "CA.Echo.Bank.read"),
        ("app:parallel", "453", "Strong/Common/Launch", "CA.Board.stops_iff"),
        ("app:parallel", "453", "Strong/Common/Reduction", "CA.Board.Program.consistent"),
        ("app:parallel", "453", "Strong/Common/Reduction", "CA.Board.Program.fires_at"),
        ("lem:strip", "453", "Strong/Common/HEntrance", "CA.Wire.guarded_ok"),
        ("lem:strip", "461", "Strong/Common/HEntrance", "CA.Wire.guarded_ok"),
        ("app:parallel", "453", "Strong/Common/AnyTick", "CA.AnyTick.sites"),
        ("app:parallel", "453", "Strong/Common/AnyTick", "CA.AnyTick.cell"),
        ("app:parallel", "453", "Strong/Common/AnyTick", "CA.AnyTick.new_encoder"),
        ("app:parallel", "453", "Strong/Common/AnyTick", "CA.AnyTick.cell_correct"),
        ("app:parallel", "453", "Strong/Common/FirstHit", "CA.AnyTick.first_time"),
        ("app:parallel", "453", "Strong/Common/FirstHit", "CA.AnyTick.first_time_dual"),
        ("app:parallel", "461", "Strong/Common/FirstHit", "CA.AnyTick.first_time"),
        ("app:parallel", "461", "Strong/Common/FirstHit", "CA.AnyTick.first_time_dual"),
        ("app:example", "453", "Strong/Common/OneState", "CA.Strong.Example.operation_lengths"),
        ("app:example", "453", "Strong/Common/OneState", "CA.Strong.Example.queue_lengths"),
        ("app:parallel", "453", "Strong/Common/DistinctPackets", "CA.Strong.live_count"),
        ("app:parallel", "453", "Strong/Common/DistinctPackets", "CA.AnyTick.extra_sites"),
        ("app:parallel", "461", "Strong/Common/DistinctPackets", "CA.AnyTick.extra_sites"),
        ("prop:storage", "Bounds", "Strong/Common/MemoryLower", "CA.MemoryLower.Controller.periodic"),
        ("prop:storage", "Bounds", "Strong/Common/MemoryLower", "CA.MemoryLower.Controller.decide_hit"),
        ("prop:storage", "Bounds", "Strong/Common/MemoryLower", "CA.MemoryLower.no_finite_reduction"),
        ("app:parallel", "Bounds", "Strong/Common/MemoryLower", "CA.MemoryLower.nine_clock"),
        ("prop:storage", "Bounds", "Strong/Common/MemoryLower", "CA.MemoryLower.single_clock"),
        ("rem:rate", "Bounds", "Strong/Common/MemoryLower", "CA.MemoryLower.write_bound"),
        ("app:parallel", "Bounds", "Strong/Common/MemoryLower", "CA.MemoryLower.nine_full"),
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
        ("app:parallel", "453", "Strong/Common/NineSpace", "CA.Strong.space"),
        ("app:parallel", "453", "Strong/Common/NineSpace", "CA.Strong.any_space"),
        ("app:parallel", "453", "Strong/Common/NineSpace", "CA.Strong.required"),
        ("app:parallel", "461", "Strong/Common/NineSpace", "CA.Strong.space"),
        ("app:parallel", "461", "Strong/Common/NineSpace", "CA.Strong.any_space"),
        ("app:parallel", "461", "Strong/Common/NineSpace", "CA.Strong.required"),
        *(("tab:installation" if audit == "Serial" else "app:parallel", audit, file, name)
          for audit in ("453", "461", "Serial")
          for file, name in [
              ("Strong/Common/StationSpec", "CA.Gate.Node.Row.StationSpec.model_law"),
              ("Strong/Common/GatePanel", "CA.Gate.Node.Row.table_valid"),
              ("Strong/Serial/StationLayout" if audit == "Serial" else "Strong/Common/StationLayout",
               "CA.Gate.Node.Row.Run.laws"),
          ]),
        *(("app:parallel", audit, "Strong/Common/AnyTick", "CA.AnyTick.physical")
          for audit in ("453", "461")),
        ("tab:installation", "Serial", "Strong/Serial/SerialAssembly", "CA.SerialLine.Planar.PinsAt"),
        ("tab:installation", "Serial", "Strong/Serial/SerialAssembly", "CA.SerialLine.Planar.PinsOK"),
        ("tab:installation", "Serial", "Strong/Serial/SerialFinal", "CA.SerialLine.Planar.pins"),
        ("app:parallel", "453", "Strong/Common/SeedList", "CA.Strong.sites_eq"),
        ("app:parallel", "453", "Strong/Common/SeedList", "CA.Strong.cell_correct"),
        ("app:parallel", "453", "Strong/Common/SeedList", "CA.Loader.Smaller.packet_count"),
        ("lem:reuse", "Serial", "Strong/Common/DelayReuse", "CA.Echo.Reuse.reuse_read"),
        ("lem:reuse", "Serial", "Strong/Common/DelayReuse", "CA.Echo.Reuse.reuse_write"),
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
        ("thm:optimal", "Main", "BalancedHosts", "CA.Balanced.uniform_costs_for_thirteen_classes"),
        ("thm:optimal", "Main", "BalancedHosts", "CA.Balanced.host_vn_exact"),
        ("thm:optimal", "Main", "BalancedHosts", "CA.Balanced.host_vn_bounds"),
        ("thm:universal-cost", "Main", "BalancedHosts", "CA.Balanced.optimal_costs_in_universal_hosts"),
        ("thm:universal-cost", "Main", "Universal/BlockLower", "CA.BlockLower.runsDrift_comp"),
        ("thm:typical", "Main", "BalancedHosts", "CA.Balanced.typical_costs"),
        ("thm:grouped", "Main", "MeshHosts", "CA.Grouped.grouped_costs"),
        ("thm:grouped", "Main", "GroupedHosts", "CA.Grouped.grouped_cells_logarithmic"),
        ("thm:grouped", "Main", "Universal/TargetGrouping", "CA.TargetGrouping.grouped_area_lower"),
        ("thm:grouped-area", "Main", "GroupedHosts", "CA.Grouped.costs_survive_grouping"),
        ("thm:grouped-area", "Main", "Universal/GroupedLower", "CA.GroupedLower.hard_costs"),
        ("cor:group-size", "Main", "MeshHosts", "CA.Grouped.grouped_costs_optimal"),
        ("cor:group-size", "Main", "GroupedHosts", "CA.Grouped.group_size_lower"),
        ("lem:mesh", "Main", "Universal/MeshCost", "CA.Mesh.mesh_costs"),
        ("lem:mesh", "Main", "Universal/MeshCost", "CA.Mesh.mesh_runs"),
        ("lem:mesh", "Main", "Universal/MeshSim", "CA.Mesh.mesh_round"),
        ("lem:localisation", "Main", "Universal/SlowdownLower", "CA.ReadoutFamily.shift_short"),
        ("lem:localisation", "Main", "Universal/SlowdownLower", "CA.ReadoutFamily.se_same"),
        ("lem:localisation", "Main", "Universal/SlowdownLower", "CA.ReadoutFamily.ne_same"),
        ("lem:localisation", "Main", "Universal/SlowdownLower", "CA.ReadoutFamily.sw_same"),
        ("lem:readout", "Main", "Universal/SlowdownLower", "CA.ReadoutFamily.rigid"),
        ("lem:readout", "Main", "Universal/GroupedLower", "CA.ReadoutFamily.rigid_orbit"),
        ("prop:per-step", "Main", "Universal/StepLower", "CA.Layers.apart"),
        ("prop:per-step", "Main", "Universal/StepLower", "CA.Layers.across"),
        ("prop:per-step", "Main", "Universal/StepLower", "CA.Layers.slowdown_per_step"),
        ("sec:typical", "Main", "Universal/TypicalLower", "CA.Typical.binary_typical"),
        ("lem:balanced", "Main", "Universal/BalancedCost", "CA.Balanced.side_bound"),
        ("lem:balanced", "Main", "Universal/BalancedCost", "CA.Balanced.cost_bound"),
        ("lem:lookup", "Main", "Universal/BalancedTable", "CA.Balanced.envOf_ok"),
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
        ("prop:radius", "Main", "Universal/Radius", "CA.Route.size"),
        ("prop:radius", "Main", "Universal/Radius", "CA.Route.runs"),
        ("cor:X-universal", "Main", "Universal/Radius", "CA.universal_of_vn"),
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
        ("prop:invariant", "Main", "Universal/BalancedMacro", "CA.Balanced.h_step"),
        ("prop:invariant", "Main", "Universal/BalancedMacro", "CA.Balanced.v_step"),
        ("sec:sort-rule", "Main", "Universal/MeshCell", "CA.Mesh.cellCode_size"),
        ("sec:sort-order", "Main", "Universal/MeshCell", "CA.Mesh.round_run"),
        ("prop:sort-sort", "Main", "Universal/MeshSort", "CA.Mesh.fullsort_sorted"),
        ("prop:sort-sort", "Main", "Universal/MeshPhase", "CA.Mesh.does_sort"),
        ("lem:sort-share", "Main", "Universal/MeshBatch", "CA.Mesh.flood_good"),
        ("prop:sort-batch", "Main", "Universal/MeshBatch", "CA.Mesh.batch_value"),
        ("lem:sort-load", "Main", "Universal/MeshLoad", "CA.Mesh.load_rep"),
        ("lem:conveyor", "Main", "Universal/ConveyorTable", "CA.Conveyor.conveyor_runs"),
        ("lem:conveyor", "Main", "GroupedHosts", "CA.Grouped.conveyor_in_universal_hosts"),
        ("tab:conveyor", "Main", "Universal/ConveyorTable", "CA.Conveyor.cell_count"),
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
        ("cor:V", "Main", "Universal/SmallStreet", "CA.SmallStreet.small_universal"),
        ("prop:runs64", "Main", "Universal/SmallStreet", "CA.SmallStreet.universal_64_runs"),
        ("prop:both-kinds", "Main", "Universal/SmallStreet", "CA.SmallStreet.noSingleKind"),
        ("prop:both-kinds", "Main", "Universal/Single", "CA.SmallStreet.noSingleKindU"),
        ("prop:runs40", "Main", "Universal/Checker", "CA.SmallStreet.Storage.two_pictures"),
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
        ("cor:fixed54", "Combined", "Rule54/variants/TerminalCombined", "Detector.Combined.tape_word"),
        ("cor:fixed54", "Printed", "Computability/Interpreter", "CA.Effective.fixed_interpreter"),
        ("thm:E", "Joint", "Rule54/Complete", "Detector.rule54_fixed_grid"),
        ("lem:observe", "Joint", "Rule54/Orbit", "Detector.Bank.detect"),
        ("lem:signal", "Joint", "Rule54/Halting", "Detector.halting_iff"),
        ("thm:E", "Joint", "Rule54/Offsets", "Detector.Program.offsets"),
        ("lem:kinds", "Joint", "Rule54/Orbit", "Detector.Bank.View"),
        ("lem:kinds", "Joint", "Rule54/Orbit", "Detector.Bank.Geometry"),
        ("lem:geometry", "Joint", "Rule54/Transit", "Detector.coast_all"),
        ("lem:geometry", "Joint", "Rule54/RouteAudit", "Detector.audit_route"),
        ("lem:geometry", "Joint", "Rule54/Amplitudes", "Detector.first_debit"),
        ("lem:geometry", "Joint", "Rule54/ReadPhase", "Detector.classify"),
        ("lem:geometry", "Joint", "Rule54/Physical", "Detector.prefix_all"),
        ("lem:crossing", "Joint", "Rule54/RouteAudit", "Detector.CrossingDuring"),
        ("lem:crossing", "Joint", "Rule54/Physical", "Detector.indexed_crossing"),
        ("lem:kinds", "Joint", "Rule54/Physical", "Detector.geometry"),
        ("lem:kinds", "Joint", "Rule54/Complete", "Detector.full_geometry"),
        ("thm:word", "Joint", "Rule54/ShortDetector", "Detector.Unrestricted.Short.size"),
        ("thm:word", "Joint", "Rule54/ShortDetector", "Detector.Unrestricted.Short.supported"),
        ("thm:word", "Joint", "Rule54/ShortDetector", "Detector.Unrestricted.Short.eight"),
        ("thm:word", "Joint", "Rule54/Unrestricted", "Detector.Unrestricted.contiguous"),
        ("thm:word", "Joint", "Rule54/Unrestricted", "Detector.Unrestricted.width"),
        ("thm:word", "Joint", "Rule54/UnrestrictedWords", "Detector.Unrestricted.three_words"),
        ("cor:long", "Joint", "Rule54/BankModel", "Detector.BankModel.phase98"),
        ("cor:long", "Joint", "Rule54/BankModel", "Detector.BankModel.first_signal"),
        ("cor:long", "Joint", "Rule54/BankModel", "Detector.BankModel.long_target"),
        ("thm:word", "Joint", "Rule54/CommonWord", "Detector.Unrestricted.bank_implementation"),
        ("thm:word", "Joint", "Rule54/CommonWord", "Detector.Unrestricted.bank_signal"),
        ("cor:long", "Loader", "Rule54/CommonWord", "Detector.Unrestricted.bank_implementation"),
        ("cor:long", "Loader", "Rule54/CommonWord", "Detector.Unrestricted.bank_signal"),
        ("thm:word", "Joint", "Rule54/CommonWord", "Detector.Unrestricted.padded_literal"),
        ("thm:word", "Joint", "Rule54/CommonWord", "Detector.Unrestricted.literal_occurrence"),
        ("cor:long", "Loader", "Rule54/CommonWord", "Detector.Unrestricted.padded_literal"),
        ("cor:long", "Loader", "Rule54/CommonWord", "Detector.Unrestricted.literal_occurrence"),
        ("lem:signal", "Early", "Rule54/EarlyRules", "Detector.EarlyMarker.halting"),
        ("sec:single-signal", "Early", "Rule54/SingleDirect", "Detector.EarlyMarker.single"),
        ("lem:changed", "Early", "Rule54/TerminalHalting", "Detector.Terminal.marked"),
        ("lem:changed", "Combined", "Rule54/TerminalHalting", "Detector.Terminal.marked"),
        ("lem:changed", "Combined2", "Rule54/TerminalHalting", "Detector.Terminal.marked"),
        ("lem:terminal", "Combined", "Rule54/TerminalCollisions", "Detector.Terminal.transport"),
        ("lem:terminal", "Combined", "Rule54/TerminalCollisions", "Detector.Terminal.writing"),
        ("lem:terminal", "Combined", "Rule54/TerminalCollisions", "Detector.Terminal.subtract_word"),
        ("lem:terminal", "Combined", "Rule54/TerminalCollisions", "Detector.Terminal.low_none"),
        ("lem:terminal", "Combined", "Rule54/TerminalCollisions", "Detector.Terminal.high_once"),
        ("lem:terminal", "Combined", "Rule54/TerminalCollisions", "Detector.Terminal.high_occurs"),
        ("prop:short", "Early", "Rule54/TerminalHalting", "Detector.Terminal.decides"),
        ("prop:short", "Combined", "Rule54/TerminalHalting", "Detector.Terminal.decides"),
        ("prop:short", "Combined2", "Rule54/TerminalHalting", "Detector.Terminal.decides"),
        ("prop:short", "Early", "Rule54/variants/TerminalEarly", "Detector.Early.word"),
        ("thm:loader", "Combined", "Rule54/variants/TerminalCombined", "Detector.Combined.tape_word"),
        ("thm:loader", "Combined", "Rule54/variants/TerminalCombined", "Detector.Combined.prefixes"),
        ("thm:loader", "Combined", "Rule54/variants/LoaderPrinter", "Detector.Loader.tape_fixed"),
        ("thm:loader", "Combined", "Rule54/variants/LoaderPrinter", "Detector.Loader.middle_linear"),
        ("thm:loader", "Combined", "Rule54/SingleCompact", "Detector.Loader.Signal.single"),
        ("prop:both", "Combined2", "Rule54/variants/TerminalCombined2", "Detector.Combined.tape_word"),
        ("prop:both", "Combined2", "Rule54/variants/TerminalCombined2", "Detector.Combined.prefixes"),
        ("prop:both", "Combined2", "Rule54/variants/TwoPrinter", "Detector.Loader.tape_fixed"),
        ("prop:both", "Combined2", "Rule54/variants/TwoPrinter", "Detector.Loader.middle_exact"),
        ("thm:loader", "Joint", "Rule54/LogspaceCompile", "Detector.Loader.printable_compact"),
        ("thm:loader", "Joint", "Rule54/TuringLogspace", "Detector.Loader.Printable.to_turing"),
        ("thm:loader", "Joint", "Rule54/TuringLogspace", "Detector.Loader.tape_compact"),
        ("cor:long", "Loader", "Rule54/variants/LoaderAudit", "Detector.Loader.tape_eight"),
        ("cor:long", "Loader", "Rule54/variants/LoaderPrinter", "Detector.Loader.middle_linear"),
        ("cor:long", "Loader", "Rule54/variants/LoaderPrinter", "Detector.Loader.tape_words"),
        ("cor:long", "Loader", "Rule54/variants/LoaderAudit", "Detector.Loader.tape_both"),
        ("cor:long", "Loader", "Rule54/variants/LoaderAudit", "Detector.Loader.tape_serialized"),
        ("prop:output", "Joint", "Rule54/Logspace", "Detector.InputSize.middle_lower"),
        ("lem:batch98", "Joint", "Rule54/BankModel", "Detector.BankModel.phase98"),
        ("lem:batch98", "Joint", "Rule54/Offsets", "Detector.Program.offsets"),
        ("lem:stationK", "Joint", "Rule54/FreePhase", "Detector.FreePhase.phase_test"),
        ("rem:general", "Joint", "Rule54/CommonWord", "Detector.Unrestricted.bank_implementation"),
        ("rem:general", "Joint", "Rule54/CommonWord", "Detector.Unrestricted.bank_signal"),
        ("lem:schedule", "Joint", "Rule54/LogspaceSchedule", "Detector.Loader.planned_input"),
        ("lem:folding", "Joint", "Rule54/LogspaceLoader", "Detector.Loader.table"),
        ("lem:folding", "Joint", "Rule54/LogspaceLoader", "Detector.Loader.step_fold"),
        ("lem:loading", "Joint", "Rule54/LogspaceLoader", "Detector.Loader.initial_sweep"),
        ("lem:loading", "Joint", "Rule54/LogspaceLoader", "Detector.Loader.double_sweep"),
        ("lem:loading", "Joint", "Rule54/LogspaceLoader", "Detector.Loader.release_sweep"),
        ("lem:loading", "Joint", "Rule54/LogspaceLoader", "Detector.Loader.initial_word"),
        ("lem:loading", "Joint", "Rule54/LogspaceSchedule", "Detector.Loader.planned_input"),
        ("prop:tape", "Serial", "Strong/Common/SourceValue", "Stream15.Value.halt_form"),
        ("app:interpreter", "Printed", "Computability/Interpreter", "CA.Effective.fixed_interpreter"),
        ("prop:output", "Joint", "Rule54/TuringLower", "Detector.InputSize.not_turing_logspace"),
        ("prop:both", "Loader2", "Rule54/variants/Loader2Audit", "Detector.Loader.tape_both"),
        ("prop:both", "Loader2", "Rule54/variants/Loader2Audit", "Detector.Loader.tape_eight"),
        ("prop:both", "Loader2", "Rule54/variants/Loader2Audit", "Detector.Loader.tape_serialized"),
        ("prop:both", "Loader2", "Rule54/variants/TwoPrinter", "Detector.Loader.middle_exact"),
        ("prop:both", "Loader2", "Rule54/variants/TwoPrinter", "Detector.Loader.middle_linear"),
        ("prop:both", "Loader2", "Rule54/variants/TwoPrinter", "Detector.Loader.tape_words"),
        ("thm:marked-row", "Planar", "Rule54/variants/PlanarAudit", "Detector.BankModel.same_observers"),
        ("thm:marked-row", "Planar", "Rule54/variants/PlanarAudit", "Detector.BankModel.compact_display"),
        ("thm:marked-row", "Planar", "Rule54/LoaderGrid", "Compact.Detector.Program.offsets"),
        ("thm:marked-row", "Planar", "Rule54/LoaderGrid", "Compact.Detector.Program.coordinate"),
        ("thm:marked-row", "Planar", "Rule54/LoaderAlignment", "Compact.Alignment.source"),
        ("thm:marked-row", "Planar", "Rule54/LoaderAlignment", "Compact.Alignment.display"),
        ("thm:marked-row", "Planar", "Rule54/LoaderAlignment", "Compact.Alignment.printed"),
        ("thm:marked-row", "Planar", "Rule54/LoaderAlignment", "Compact.Alignment.printed_display"),
        ("thm:marked-row", "Planar", "Rule54/LoaderAlignment", "Compact.Alignment.valid"),
    ],
    "rule54-supplement": [
        ("lem:oneread", "Joint", "Rule54/RouteAudit", "Detector.audit_route"),
        ("lem:clearances", "Joint", "Rule54/Transit", "Detector.coast_all"),
        ("lem:worktape", "Joint", "Rule54/TuringLogspace", "Detector.Loader.Printable.to_turing"),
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
        ("lem:exterior", "Main", "Universal/Transfer", "CA.Transfer.exclude"),
        ("thm:univ-transfer", "Main", "Universal/Transfer", "CA.Transfer.transfer_of_sim"),
        ("thm:univ-transfer", "Main", "Universal/Transfer", "CA.Transfer.transfer"),
        ("thm:univ-transfer", "Main", "Universal/Obstruction", "CA.Transfer.transfer_under"),
        ("thm:univ-transfer", "Main", "Universal/Obstruction", "CA.Transfer.transfer_pattern"),
        ("thm:univ-transfer", "Main", "Universal/Obstruction", "CA.Transfer.plane_finite"),
        ("thm:univ-transfer", "Main", "Universal/TransferHosts", "CA.Transfer.thirteen_classes"),
        ("prop:obstruction", "Main", "Universal/Obstruction", "CA.Transfer.obstruction"),
        ("thm:dependence", "Main", "Universal/HalfStep", "CA.HalfStep.two_steps"),
        ("thm:dependence", "Main", "Universal/HalfStep", "CA.HalfStep.not_transferred"),
        ("thm:dependence", "Main", "Universal/HalfStep", "CA.HalfStep.two_encodings"),
        ("thm:dependence", "Main", "Universal/TransferHosts", "CA.Transfer.thirteen_classes_two_encodings"),
        ("ex:square", "Main", "Universal/Obstruction", "CA.Transfer.square_simulated"),
        ("ex:square", "Main", "Universal/Obstruction", "CA.Transfer.no_transfer_001"),
        ("cor:halting", "Main", "Universal/ShowmanRoom", "CA.Showman.halting_hidden"),
        ("thm:general", "Main", "Universal/WideTransfer", "CA.Wide.transfer_pattern"),
        ("thm:general", "Main", "Universal/WideTransfer", "CA.Wide.not_transferred"),
        ("thm:planar-source", "Main", "Universal/PlanarTransfer", "CA.Wide.planar_transfer"),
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
        ("rem:conditional", "Occurrence", "Rule54/UnrestrictedCount", "CA.Weak.unrestricted_lower_bound"),
        ("sec:finite", "Joint", "Rule54/Band", "CA.Band.step"),
        ("sec:finite", "Occurrence", "Rule54/SparseBand", "CA.Weak.Occurrence.Sparse.splice_models"),
        ("sec:finite", "Joint", "Rule54/BandTransfer", "CA.Band.extra"),
        ("sec:finite", "Joint", "Rule54/BandCount", "Detector.Counts.band_count"),
        ("sec:limits", "Joint", "Rule54/Diamond", "Detector.Counts.Diamond.covered"),
        ("sec:limits", "Joint", "Rule54/Diamond", "Detector.Counts.Diamond.total"),
    ],
    "supplement": [
        ("thm:direct-transfer", "Joint", "Rule54/DirectOccurrence", "CA.Weak.Occurrence.direct"),
        ("lem:gallery", "Main", "Universal/Showman", "CA.Showman.words_all_or_nothing"),
        ("thm:two-encodings", "Main", "Universal/ShowmanPatterns", "CA.Showman.halting_depends_on_encoding"),
        ("thm:two-encodings", "Main", "Universal/Showman", "CA.Showman.sign_iff"),
        ("thm:two-encodings", "Main", "Universal/ShowmanPatterns", "CA.Showman.patterns_as_words"),
        ("thm:two-encodings", "Main", "Universal/ShowmanPatterns", "CA.Showman.all_or_nothing"),
        ("thm:two-encodings", "Main", "Universal/ShowmanWide", "CA.Showman.halting_depends_on_encoding_wide"),
        ("thm:two-encodings", "Main", "Universal/ShowmanHosts", "CA.Showman.thirteen_classes_halting"),
        ("prop:2", "Main", "Universal/Freezing", "CA.freezing_no_shifted_switching"),
        ("prop:2", "Main", "Universal/Freezing", "CA.freezing_not_intrinsically_universal"),
        ("prop:2", "Joint", "Rule54/UniversalCount", "CA.Weak.separation"),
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
     "cor": "Corollary", "ex": "Example", "def": "Definition", "rem": "Remark",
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
    if audit in {"Early", "Loader", "Loader2", "Combined", "Combined2"}:
        roots += (LEAN / "Rule54/variants/Audit.lean").read_text()
    if audit == "Serial" and path.stem == "SerialPair":
        if "let names := CA.SerialLine.pairRoots ++" not in roots:
            raise ValueError("SerialAudit no longer includes the host-specific theorem roots")
        roots = path.read_text().split("def pairRoots", 1)[1]
    if audit == "Zone" and path.stem == "ZonePair":
        if "let names := CA.ZoneLine.pairRoots ++" not in roots:
            raise ValueError("ZoneAudit no longer includes the host-specific theorem roots")
        roots = path.read_text().split("def pairRoots", 1)[1]
    if not re.search("``" + re.escape(name) + r"\b", roots):
        raise ValueError(f"{name} missing from {checker}")
    # Companion replays import the same declaration names in different banks.
    if audit in {"Early", "Loader", "Loader2", "Combined", "Combined2"} or file == "Rule54/CommonWord":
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


def check_finite_tables():
    """Compare the printed controllers for finite starts with their netlists in Lean,
    and simulate the printed devices."""
    sys.path.insert(0, str(ROOT / "finite-start"))
    import controller
    import devices
    import zone
    controller.compare()
    zone.check_netlist()
    devices.main()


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


def check_balanced_table():
    """Compare the printed balanced layout with the coordinates and operations in Lean."""
    source = (ROOT / "intrinsic/balanced.tex").read_text()
    table = source.split(r"\label{tab:balanced}", 1)[1].split(r"\end{table}", 1)[0]
    lean = (LEAN / "Universal/BalancedMacro.lean").read_text()
    columns = dict(We="W", St="Z", Ce="O", Ra="R", Pa="Copy", Re="J", Di="D", Tu="T", No="N", Ea="E", So="S")
    kinds = {name: "c" + ("Out" if name == "St" else letter) for name, letter in columns.items()}
    lines = {"Own": ("Own", "own"), "Store": ("Store", "st"), "Clear rails": ("EndR", "endR"),
             "Decode": ("Dec", "dec"), "Clear II": ("EndB", "endB"), "II": ("B", "tabB"),
             "I": ("A", "tabA"), "Clear I": ("EndA", "endA"), "West": ("West", "we"),
             "South": ("South", "so"), "Back": ("Back", "back")}
    wire = r"\\mathsf\{(\w\w)\}"

    def value(text, i):
        text = re.sub(r"g\.(\w)", r"\1", text).replace("n", "q")
        text = re.sub(r"(\d)([a-zA-Z])", r"\1*\2", text)
        text = re.sub(r"\b[zcrjwodu]\b", str(i), text)
        out = []
        for q, M in ((2, 12), (3, 45), (11, 2178)):
            h = 2 + 16*q + 4*M
            out.append(eval(text, {"__builtins__": {}}, dict(q=q, M=M, h=h, L=2*h, B=2*h)))
        return out

    definitions = {name: (index, body) for name, index, body in
                   re.findall(r"^def ([xy]\w+)(?: \((\w) : Int\))? := (.+)$", lean, re.M)}

    def compare(name, printed):
        index, body = definitions[name]
        body = re.sub(rf"\b{index}\b", "z", body) if index else body
        if any(value(printed, i) != value(body, i) for i in (0, 1, 5)):
            raise ValueError(f"Table tab:balanced prints {printed} for {name}, Lean has {body}")

    seen = re.findall(r"\$" + wire + r"_\w\$ & \$([^$]+)\$", table)
    if sorted(name for name, _ in seen) != sorted(columns):
        raise ValueError("Table tab:balanced does not list each bundle once")
    for name, printed in seen:
        compare("x" + columns[name], printed)

    operations = {r"\mathrm{turn}_{\mathrm V}": "turnA", r"\mathrm{turn}_{\mathrm H}": "turnB",
                  r"\mathrm{fork}_{\mathrm H}": "forkA", r"\mathrm{fork}_{\mathrm V}": "forkB",
                  "join": "joinB", "test": "vetoA", "Stop": "onlyA"}
    printed, rows = {}, table.split("Operations in scan order", 1)[1].split(r"\bottomrule", 1)[0]
    found = re.findall(r"^([A-Z][\w~ ]*?)(?: \$\\(?:to|gets)\$)? & \$([^$]+)\$ & (.+)\\\\$", rows, re.M)
    if sorted(name.replace("~", " ") for name, *_ in found) != sorted(lines):
        raise ValueError("Table tab:balanced does not list each row once")
    for name, height, text in found:
        definition, row = lines[name.replace("~", " ")]
        compare("y" + definition, height)
        text = text.replace("on the rails", r"on $\mathsf{Ra}$")
        for part in re.split(r", (?=\$\\mathrm|tests|join)", text.rstrip(".")):
            operation = next(op for key, op in operations.items() if key in part)
            for column in re.findall(wire, part):
                printed.setdefault((row, kinds[column]), set()).add(operation)
    body = lean.split("def kindAt", 1)[1].split("variable (e : Env)", 1)[0]
    defined = {}
    for line in body.splitlines():
        left, _, right = line.partition("=>")
        used = set(re.findall(r"\.(turnA|turnB|forkA|forkB|onlyA|joinB|vetoA)\b", right))
        for row, column in re.findall(r"\.(\w+)(?: \w+)?, \.(\w+)", left):
            if used:
                defined[row, column] = used
    if printed != defined:
        raise ValueError(f"The operations in tab:balanced differ from CA.Balanced.kindAt: "
                         f"{sorted(set(map(str, printed.items())) ^ set(map(str, defined.items())))}")


# A label in double brackets is replaced by the name and number of the result.
GUIDES = {
    "finite-start": """Use [`import Strong`](../lean/Strong/README.md#one-import-for-both-layouts)
for both hosts and layouts. `CA.Strong.correct` takes a machine and tape.
`CA.Strong.binary` uses the [binary instance format](../lean/Rule54/InstanceBinary.lean).
The [Mathlib supplement](../lean/Computability/README.md) proves completeness
under computable many-one reductions on arbitrary lists for both schedules
and both polarities.
It checks the reduction from a universal partial recursive evaluator
and primitive recursiveness of the exact list on all bit strings.
For the pattern of four cells in [[thm:anywhere]], `CA.Strong.marker_large` adds a second terminal
to the serial start. `import Computability.Marker` gives completeness
for unrestricted search on either uniform background.

For the single diagonal of [[thm:anytick]], use `CA.SerialLine.anyTick453`
or `anyTick461`. Every first hit on an encoded list is even, so `rule453` and `rule461` use
the same list `Planar.anySites`. The [supplement](#finite-start-supplement) describes the variant
with nine diagonals, `CA.AnyTick.sites`. The [source map](finite-start/builds.md) identifies the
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

The controller of [[def:controller]] is realized by the netlist of
[[prop:autonomous]]. `latched` compares the drivers of all registers with the definition and `outputs`
compares the halt bit and the write request. `python3 -B papers/finite-start/controller.py`
compares the tables printed in the paper and its supplement with the netlist in Lean and
repeats the comparison with the definition for all states and inputs.
`python3 -B papers/finite-start/devices.py` simulates the printed devices, corners,
blocks and leading stages for both rules.

**Zone** checks the second controller on the same diagonal. For [[thm:polynomial]] use
`CA.ZoneLine.polynomial453` or `polynomial461`. The list is
`CA.ZoneLine.Planar.anySites`, and `check.py --serial --controller zone`
builds it alone. `time_limit` is the equivalence behind [[cor:limit]]. Membership
in the two classes and the space bound of the printer are written proofs. `polynomial_marker`
gives the same bound for the pattern of four cells.

**Joint** checks finite-cone search and affine-grid decidability for the 804
confined classes of [[thm:diamond]]. That these rules do not admit halting detection assumes that
halting of the source is undecidable and that the encoder composes effectively
with the checker. [[sec:logspace]] gives written proofs of the encoder's
space bound and completeness under logspace many-one reductions. With a
[fixed interpreter](../lean/Computability/Interpreter.lean) an $n$-bit
description gives initial radius $O(n+1)$ and $O((n+1)\\log(n+2))$
printed coordinate bits.
The general lower bound on the radius is in the [supplement](#finite-start-supplement).

[[prop:decoder]] is checked on the formal row (`decode_field`) and on the plane
that write and probe particles produce at one memory line
(`CA.Echo.Port.decode_execute`). [[cor:decoder]] is checked for both hosts on the installed
machine at the first hit (`CA.SerialLine.Planar.decode_at_hit`, with
`decode_marked` for the start of [[thm:anywhere]] and `decode_dual` for the
exchanged rules). `Stream15.Value.halt_form` gives the halting
configuration of the interpreter in [[prop:value]], `tape_at_halt` and
`CA.SerialLine.Planar.decode_tape` return the source tape on both sides of
the head, and `Stream15.Value.lost` is the pair of runs with different source
states and one halting configuration. The reading as a decoder in the sense
of the literature is written: the search for the coordinates of the start and a
Mathlib `Computable` statement are not formalized.

`CA.Echo.Zone.good_next` carries the bounds of [[lem:zones]] from one zone to the next.
[[lem:herald]] is checked as `no_offset_difference` and `zone_echo`, and [[lem:zone-echoes]] as the
statements `hear_clock` to `hear_parked`. [[prop:zone]] is checked at the level of slots:
`CA.Echo.Zone.zone_controller` collects admissibility, the fixed point, the
closed loop, the alarm slot and its bound, `clean_samples` is the statement
about samples, `physical` gives the replies on the memory diagonal of both rules, and
`device_on_port` restates the result for the device with its own phase
counter and enable latch. The Zone builds realize this device by gates and install it.
`python3 -B papers/finite-start/zone.py` compares its printed netlist with the one in Lean and
runs the controller from the printed definitions.
An earlier variant of the controller is run as a program,
[zone_controller.py](../data/search/zone_controller.py).

[[prop:quiescent]] is checked as `CA.Quiescent.shadow`, `arrival` and `closed`. The passage from the closed
form to decidability of grid occurrence in [[cor:quiescent]] is a written Presburger argument.""",
    "finite-start-supplement": """[[app:routing]] gives the packed delay and the clearance checks for the
single-diagonal controller. [[app:parallel]] gives the nine-diagonal installation.
[[app:encoding]] writes out the compiler and derives the counts for the one-state example. [[app:bounds]]
proves the finite-memory obstruction and separates the checked burst and
spacing bounds from the written limiting-density argument. Zero limiting
density applies to the prescribed reference history. On a halting input,
the argument for the printed start ends at its first hit. The lower bound of [[prop:radius]] assumes
that the source can run bounded searches using the proposed encoder. [[lem:reuse]] is checked as
`CA.Echo.Reuse.reuse_read` and `reuse_write`.
[[app:controllers]] prints the netlists of both controllers and the definition of the second. The
printed tables are compared with the formal ones by [controller.py](finite-start/controller.py)
and [zone.py](finite-start/zone.py).""",
    "intrinsic": """**Main** checks the block simulations, costs and exact reset. Translating
rule 3506 separates stationary simulation from simulation with drift. The alternative
[common clock](../lean/Universal/Clock/README.md#routing) requires positive
size, a periodic program with local wires and single-use ports, an injective
code, legal register initialization and a schedule for every configuration.
The [bounds for each simulator](../lean/BalancedHosts.lean) listed under Theorem 6.2 combine
the [balanced layout](../lean/Universal/BalancedPlane.lean) with the
[two-block count](../lean/Universal/BlockLower.lean) for 26 hosts. At the
constant 110, the Lean proof chooses a hard target for each host separately.
For each target alphabet of size at least four, the finite-torus lemma in
Section 3.2 computes one target giving the same bound across all 4,096
binary isotropic cross rules. This is Lemma 3.8, a written argument.
The pinned Lean comments use earlier numbers. The operation tiles are now
Lemma 6.5, the assembly of tiles Proposition 6.7 and the signal classification
Lemma C.3 of the supplement.
The [operation proofs](../lean/Universal/WaveKinds.lean) cover the original
cubic and balanced layouts. The [compact cubic layout](../lean/Universal/Compact.lean)
uses eight operations. Its [cost proof](../lean/Universal/CompactHosts.lean) applies
to every alphabet of at least two symbols in all 26 hosts.
Theorem 3.1 gives worst-case block side and delay of order
$q^{5/2}\\sqrt{\\log q}$ in every fixed universal host of Definition 2.1.
The block area counts host cells per encoded target cell, and the delay
counts host ticks per target step. The same target sequence
forces both lower bounds for all hosts, even with drift and unrestricted delay.
The paper compares all hosts with an arbitrary fixed universal one. The [Lean proof](../lean/BalancedHosts.lean)
uses rule 3506 as the reference host.
For Theorem 3.2 the [finite count](../lean/Universal/TypicalLower.lean)
limits the exceptions in any fixed binary host to $4q^{q^5-1}$ tables for
$q\\ge1024$. The [transfer from 3506](../lean/BalancedHosts.lean) gives one
family of density at least $1-4/q$ for all finite-alphabet hosts.
The paper counts in an arbitrary fixed universal automaton instead, for Theorem 3.14 as well.
The direct two-block count for general alphabets, the rectangular bounds of
Corollary 3.3 and the finite search for hard targets on tori are also written arguments.
Table 4 gives the coordinates and operations of the balanced layout. This index
compares them with [BalancedMacro.lean](../lean/Universal/BalancedMacro.lean), and
[a replay](../data/replay_balanced.py) checks the printed list of bits at every step.

Theorem 3.13(i) bounds four quantities of one simulation of a grouping: the area per
simulated cell, the block side, the delay and the group size. The
[proof](../lean/MeshHosts.lean) transfers them from the sorting automaton of Lemma 3.16
with 120 command streams. Theorem 3.14 bounds the block side and the delay from below for one
family of rules, also when several target steps are simulated at once. Corollary 3.15 combines
both theorems. In Lean its coefficient is a natural number. Proposition 3.19 bounds the delay
per simulated step for a second family, whose states consist of
[four independent layers](../lean/Universal/StepLower.lean). The rule and the proofs for the sorting automaton are in Appendix G of the supplement.
See the [intrinsic supplement](#intrinsic-supplement) for smaller alphabets
and the 64-run and 40-run tile tests.

For Proposition 7.1, **Joint** checks the reduction on a doubly periodic exterior.
Given the block code, side and time, `periodic_at` supplies the fixed square.
The [Mathlib supplement](../lean/Computability/Periodic.lean) checks
computable enumerability for finite changes to a doubly periodic plane.
The article proves hardness and gives the fixed-corner square and
unrestricted four-probe tests on the same start. It also gives a
counterexample with drift. Appendix E of the supplement treats occurrence with drifting rectangles
and proves on paper that no computable function bounds the constant in Theorem 3.1(i).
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
rules. Appendix C states and proves Theorem C.4 on wires in fixed points.
Appendix D compares three physical signal mechanisms and prints one gate of rule
3506 cell by cell. Appendix F gives the
two-wave invariant of the balanced layout and [draws it](intrinsic/figures/draw.py) for two states.
Appendix H prints the 52 squares of Lemma 6.5. Appendix G gives the sorting automaton
for groupings. Its [sort of records](../lean/Universal/MeshSort.lean) and
[batch of lookups](../lean/Universal/MeshBatch.lean) are proved for arrays, and
[one round](../lean/Universal/MeshSim.lean) for the automaton. The same appendix
contains the smaller [conveyor](../lean/Universal/Conveyor.lean) of the earlier
version of Theorem 3.13. The [main article](#intrinsic-universality)
gives the balanced lookup and the physical seam argument.""",
    "rule54": """[[thm:loader]] gives one word of 304 cells and two fixed periods for all
machines, and Theorem 36 combines it with a fixed machine. The
[word](../lean/Rule54/TerminalWord.lean) is the terminal for a one with
parameter 18, two digits of background and five particles of a train.
[[thm:marked-row]] gives the marked configurations used by the
[planar census](#pattern-occurrence), which use the long word. All words
and probes must work at every translation and time, including during loading.

The **Audit** column distinguishes [six programs](../lean/Rule54/Unrestricted.md#reproduction).
**Early**, **Combined** and **Combined2** change the production at the halting read.
Their replays take the [certificates for the rows inside the
collisions](../lean/Rule54/interior/README.md) and prove that the word of 304
cells occurs if and only if the machine halts, and then exactly once. In
**Combined** and **Combined2** the two outer words of the packet are
quantified before the machine. Each prefix of at least 285 cells has the same
occurrences. None of these theorems concerns the rows of the unchanged
program.

**Joint**, **Loader** and **Loader2** check the [long word](../lean/Rule54/LiteralWord.lean).
All six programs use the same [bank model](../lean/Rule54/BankModel.lean). The
[kernel replay](../lean/Rule54/kernel/README.md)
combines 28,314 collision cases in 56 batches with separate checks of
stationary words and subtractors. Lean checks the checkpoint induction
for the programs and seeds used in these builds. Section 4 proves the
invariant for every program and queue satisfying the stated hypotheses.
The [observer replay](../lean/Rule54/observer.py) checks the entire station
at index 106,009 in all 396 phases ([[lem:stationK]]), the four train offsets and the
station probe search over 648 cases in Section 8.5. The [terminal
script](../lean/Rule54/terminal.py) recomputes the finite facts of Section 5.
A [program in C++](../lean/Rule54/direct.cpp) evolves the full row of each of
the 32,052 encounters directly, without tables of blocks, and confirms
[[lem:terminal]] and the tables of the supplement.
[[tab:status]] of the article lists the status of every numbered result.

**Loader** and **Combined** check the input encoding of §6. For the long word
their `tape_both` theorems give one packet for both tests with fixed periods
and $O(n+1)$ middle bits on $n$ input bits for a fixed machine. The tests
have separate existential witnesses. Lean checks release and the absence
of earlier halting reads.
**Loader2** and **Combined2** repeat the replays for the program of
[[prop:both]], which loads both counters from binary expansions through
[four streams](../lean/Rule54/variants/TwoSchedule.lean). Its sweeps are
instances of a [lemma on deletion-two tag systems](../lean/Rule54/TagLoader/Main.lean).
The loading and halting times ([[prop:loading]], [[lem:moves]] and
[[cor:slowdown]]) and the decoding of the tape in [[prop:tape]] are written. Of the latter, `halt_form` of the **Serial** build
checks the form of the right tape half of the halted interpreter.
The [checkpoint induction](../lean/Rule54/Physical.lean) locates a crossing
between successive reads. In the [planar audit](../lean/Rule54/variants/PlanarAudit.lean),
`same_observers` identifies the two programs' target patterns.
On a halt, `compact_display` locates the word with both margins on the
new orbit. For the long word, [[lem:crossing]] gives the unique crossing within a
halting read, and [[rem:general]] extends each eight-probe match to
the padded word at that place and time. This uniqueness, also in
[[cor:long]], is written. For the short word uniqueness is checked.""",
    "rule54-supplement": """[Appendix A](rule54/encounters.tex) gives the collision tables
and clearances. The [encounter script](../lean/Rule54/encounters.py) recomputes
their lengths and margins and the three evolutions of Proposition A.4, which
detects halting by a single cell on a one-sided progression. Appendix B
describes the left tape half of the compiled machine, derives the size of the
one-state example, bounds the loading and halting times and the moves of the
interpreter, and proves the proposition on the second loader. Appendix C proves
the lemma of the article that the word of 304 cells occurs in one collision only, with
[certificates](../lean/Rule54/interior/InteriorClaims.lean) for every row
inside the collisions. The lemma is indexed for **Combined**. **Early** and
**Combined2** check the same declarations. [[cor:short-marker]] gives the eight
cells of smaller span for the changed programs. The
[observer replay](../lean/Rule54/observer.py) checks the station at index
2,049 that it uses and the two searches of [[lem:align]]. The census certificates
use the long word. Appendix D describes the builds, their commands and the
axioms. The [separate clock proof](#separate-clock-for-rule-54) uses nineteen
sites.""",
    "census": """Theorem 5.2 transfers any finite query containing both colours to 26
circuit layouts and their exchanges. **Joint** recovers a whole source
row from a guarded nonconstant readout. The tests for the eight marked
source sites use ten probes on the wires and twelve on the stripe.
**Occurrence** checks [whole block interiors at the read tick](../lean/Rule54/CircuitPictures.lean)
and applies the general result to the [catalogue](../lean/Rule54/CircuitCatalogue.lean).
The same input table supports the two or four extra guards, filled
rectangles for contiguous mixed words and squares when the width covers
two block rows. See the [circuit calculations](../data/search/unrestricted-circuits.md)
and the separate [padded display proof](../lean/Rule54/CircuitSquare.lean).

For Proposition 3.7, **Occurrence** checks [one probe per site](../lean/Rule54/MixedDirect.lean)
for every mixed query in 236 direct classes (470 rules). Together with the
26 circuit classes this gives 262 classes with equivalence for every mixed
query, independently of the marked row theorem or any computation in Rule 54.
In 88 direct classes (176 rules) monochromatic queries work too.
These direct codes repeat vertically.
The [bitmap witnesses](../lean/Rule54/SparseCatalogue.lean) use a separate
choice of layouts, including the paired code for 604. Compare the
[periodic and cut probe tables](../lean/Rule54/SparseTables.lean#L22-L67).

For Theorem S4 of the supplement, [`direct`](../lean/Rule54/DirectOccurrence.lean#L299)
asserts the existence of an encoding and pattern satisfying
[`Transfers`](../lean/Rule54/DirectOccurrence.lean#L29). To inspect the
[rectangle](../lean/Rule54/DirectOccurrence.lean#L100), follow the proofs
from [aligned source display to host match](../lean/Rule54/DirectOccurrence.lean#L107)
and from [arbitrary host match to masked source occurrence](../lean/Rule54/DirectOccurrence.lean#L130).

In Section 6, **Main** checks the results for an arbitrary intrinsically
universal host. [`transfer_pattern`](../lean/Universal/Obstruction.lean) gives
one encoding and one four-site pattern for each finite pattern of each
one-dimensional automaton, and `transfer_under` the same for a finite set of
patterns. The encoding is fixed before the row and depends on the pattern.
[`obstruction`](../lean/Universal/Obstruction.lean) is the necessary condition
on an encoding. [`not_transferred`](../lean/Universal/HalfStep.lean) gives, in
every such host, a block simulation of Rule 54 under which no set of patterns
transfers 0101 or 1001. In the smaller example with rule 766 the source is the
square of Rule 54 and not Rule 54. [WideTransfer](../lean/Universal/WideTransfer.lean)
repeats both results for simulations with rectangular blocks and a translation in
each generation. [`planar_transfer`](../lean/Universal/PlanarTransfer.lean) gives,
for each finite pattern of each planar automaton, an encoding that transfers it to
a filled rectangle. [`halting_hidden`](../lean/Universal/ShowmanRoom.lean) is
[[cor:halting]].

[[prop:searched]] rests on an [exhaustive search](../data/search/column_codes.cpp)
that is not formally verified. [One program](../data/search/check_column_search.py)
repeats it together with the searches of Section C.5 of the supplement.

For [[prop:four]], [`alarm_witness`](../lean/Rule54/FourCells.lean#L357) and
[`four_filled`](../lean/Rule54/FourCells.lean#L484) assume intrinsic universality
and obtain a block side and delay. The written argument applies whenever
the host simulates the specified 33-state automaton with the given parameters.
Appendix F of the supplement works out the column alarm in 3506. The
intrinsic paper uses a separate 34-state construction.

For Theorem 7.2 the [Rule 54 marked row](#elementary-rule-54) supplies the
source signal in the 296 direct and 26 circuit classes. The remaining
thirteen use the alarm. **Joint** checks three distinct grid sites in all
335 classes; for the alarm one of them suffices. **Occurrence** checks at most ten sites in every direct class.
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
eighteen classes already passing confinement.

In Appendix I **Main** checks [`halting_depends_on_encoding`](../lean/Universal/ShowmanPatterns.lean)
for galleries of every large size, and [ShowmanWide](../lean/Universal/ShowmanWide.lean)
repeats it for the wider notion of simulation. The bound on space for the initial rows is
proved in the text only. The [notes on this theorem](../data/search/showman/README.md)
relate the steps of the written proof to the declarations.""",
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
        return f"Proposition {labels[label][0]} (one probe per site)"
    if label == "cor:fixed54":
        return f"Theorem {labels[label][0]} (ingredient)"
    if label in {"app:interpreter", "sec:single-signal"}:
        return f"Lemma {labels[label][0]}"
    if label == "rem:general":
        return f"Proposition {labels[label][0]}"
    if label == "cor:exterior":
        return f"Proposition {labels[label][0]} (ingredient)"
    if label in {"cor:even", "prop:flight", "prop:storage"}:
        return f"Remark {labels[label][0]}"
    if label == "cor:complete":
        return f"Corollary {labels[label][0]} (completeness)"
    if label == "cor:short-marker":
        return f"Corollary {labels[label][0]} (shorter span)"
    if label == "cor:compact":
        return f"Corollary {labels[label][0]} (compact cubic layout)"
    if label == "cor:compact-tables":
        return f"Corollary {labels[label][0]} (compact cubic tables)"
    if label == "cor:group-size":
        return f"Corollary {labels[label][0]} (joint optimality)"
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

    uses = {"Host": [], "HitTimes": ["thm:anytick", "app:parallel"]}
    for label, audit, file, _ in (*RESULTS["finite-start"], *RESULTS["finite-start-supplement"]):
        # The second controller has builds of its own, outside this table.
        if audit in {"Library", "Zone"} or not file.startswith("Strong/"):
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
    check_balanced_table()
    check_census_directory()
    check_rule110_table()
    check_finite_tables()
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
        yield re.sub(r"\[\[([\w:-]+)\]\]", lambda m: result_name(m[1], labels), GUIDES[paper]) + "\n"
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
