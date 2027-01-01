import SerialPair
import SerialCount
import SerialSpace
import SerialHardware
import SerialRegister
import OptimalAudit
import PairDecode
import DelayReuse
import SerialDecode
import Quiescent
import ZoneTiming
import ZoneTheorem
import ZoneDevice
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Check the complete transitive axiom sets separately for encoders
    and correctness proofs, including every unconditional reduction. -/
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000

run_cmd do
  let data := #[``Stream15.input, ``CA.SerialLine.exponent, ``CA.SerialLoader.slots,
    ``CA.SerialLoader.packets, ``CA.SerialLine.Planar.foundation, ``CA.SerialLine.Planar.fixedSites,
    ``CA.SerialLine.Planar.plane, ``CA.SerialLine.Planar.sites, ``CA.SerialLine.Planar.anySites,
    ``CA.SerialLine.Planar.cell, ``CA.SerialLine.Planar.cellAtAnyTick,
    ``CA.SerialLine.Planar.anyCell, ``CA.SerialLine.Planar.time,
    ``CA.SerialLine.Planar.Marked.markerSites,
    ``CA.Diagonal.Pair.Echo.decodeBit, ``Stream15.Value.readTape,
    ``CA.SerialLine.Planar.rowAt, ``CA.SerialLine.Planar.decodeTape,
    ``CA.Echo.Zone.cstep, ``CA.Echo.Zone.Dev.next, ``CA.Echo.Zone.runDev,
    ``CA.Echo.Zone.wout, ``CA.Echo.Zone.aout, ``CA.Echo.Zone.s0, ``CA.Echo.Zone.E0,
    ``CA.Echo.Zone.qry, ``CA.Echo.Zone.hsn, ``CA.Echo.Zone.Dev.query, ``CA.Echo.Zone.Dev.alarm]
  let names := CA.SerialLine.pairRoots ++ #[``CA.SerialLine.Planar.space, ``CA.SerialLine.Planar.any_space,
    ``CA.SerialLine.Planar.required, ``CA.RadiusLower.patched,
    ``CA.SerialLine.Planar.hardware, ``CA.SerialLine.least, ``CA.Together.timing,
    ``CA.SerialLine.aligned, ``CA.SerialLine.next_write, ``CA.SerialLine.feedback,
    ``Stream15.Serial.round, ``Stream15.Serial.compact, ``Stream15.Serial.register,
    ``CA.SerialLine.Logic.gates, ``CA.SerialLine.Logic.registers, ``CA.SerialLine.Logic.register_count,
    ``CA.SerialLine.Logic.latched, ``CA.SerialLine.Logic.pins, ``CA.SerialLine.Logic.outputs,
    ``CA.SerialLine.alarm_slot, ``CA.SerialLine.alarm_iff, ``CA.SerialLoader.alignment,
    ``CA.Gate.Node.Row.StationSpec.model_law, ``CA.Gate.Node.Row.table_valid,
    ``CA.Gate.Node.Row.Run.laws,
    ``CA.Fabric.Path.separated, ``CA.Gate.Node.System.matching,
    ``CA.SerialLine.Planar.PinsAt, ``CA.SerialLine.Planar.PinsOK,
    ``CA.SerialLine.Planar.alarm_wire, ``CA.SerialLine.Planar.unpatched,
    ``CA.AnyTick.terminal_only, ``CA.AnyTick.local_at, ``CA.Gate.Movie.gate_before,
    ``CA.AnyTick.patch_at,
    ``CA.SerialLine.Planar.pins, ``CA.SerialLine.Planar.world, ``CA.SerialLine.Planar.autonomous,
    ``CA.SerialLine.Planar.starts, ``CA.SerialLine.Planar.exterior,
    ``CA.SerialLine.Planar.draw_sites, ``CA.SerialLine.Planar.any_correct,
    ``CA.SerialLine.Planar.cell_correct, ``CA.SerialLine.Planar.cellAtAnyTick_correct,
    ``CA.SerialLine.Planar.startup_bound, ``CA.SerialLine.Planar.radius_bound, ``CA.SerialLine.Planar.any_exterior,
    ``CA.SerialLine.Planar.any_radius_bound,
    ``CA.SerialLine.Planar.count, ``CA.SerialLine.Planar.even, ``CA.SerialLine.Planar.even_dual,
    ``CA.SerialLine.Planar.any_tick, ``CA.SerialLine.Planar.any_tick_dual,
    ``CA.SerialLine.Planar.first_even, ``CA.SerialLine.Planar.Marked.first,
    ``CA.SerialLine.Planar.first_time, ``CA.SerialLine.Planar.first_time_dual,
    ``CA.Diagonal.Pair.Echo.decode_field, ``CA.Diagonal.Pair.Echo.field_top,
    ``CA.Diagonal.Pair.Echo.field_beyond, ``CA.Echo.Port.count_history,
    ``CA.Echo.Port.decode_execute, ``CA.Echo.Port.execute_top,
    ``CA.Echo.Reuse.reuse_read, ``CA.Echo.Reuse.reuse_write, ``CA.Echo.Reuse.between_pows,
    ``CA.Echo.Port.Cross.Layout.Guard.trips_off, ``CA.AnyTick.memory_only,
    ``CA.Echo.Port.Cross.Layout.moved_quiet, ``CA.AnyTick.after_entry,
    ``CA.SerialLine.Planar.hit_line, ``CA.SerialLine.Planar.decode_at_hit,
    ``CA.SerialLine.Planar.age_at_hit, ``CA.SerialLine.Planar.decode_cell,
    ``CA.SerialLine.Planar.decode_row, ``CA.SerialLine.Planar.decode_first,
    ``CA.SerialLine.Planar.marked_line, ``CA.SerialLine.Planar.decode_marked,
    ``CA.SerialLine.Planar.decode_dual, ``CA.SerialLine.Planar.row_at_hit,
    ``CA.SerialLine.Planar.source_tape, ``CA.SerialLine.Planar.source_tape_marked,
    ``CA.SerialLine.Planar.decode_tape, ``CA.SerialLine.Planar.decode_tape_marked,
    ``CA.SerialLine.Planar.decode_tape_dual,
    ``Stream15.Value.lost, ``Stream15.Value.halt_form, ``Stream15.Value.read_core,
    ``Stream15.Value.tape_at_halt,
    ``CA.Quiescent.shadow, ``CA.Quiescent.cone, ``CA.Quiescent.arrival,
    ``CA.Quiescent.ever_live, ``CA.Quiescent.ever_dead, ``CA.Quiescent.two_step,
    ``CA.Quiescent.thin, ``CA.Quiescent.orbit, ``CA.Quiescent.closed,
    ``CA.Echo.Zone.no_offset_difference, ``CA.Echo.Zone.herald, ``CA.Echo.Zone.lag_ok,
    ``CA.Echo.Zone.alternate_read, ``CA.Echo.Zone.park_first, ``CA.Echo.Zone.park_old,
    ``CA.Echo.Zone.stop_first, ``CA.Echo.Zone.zone_echo,
    ``CA.Echo.Zone.good_next, ``CA.Echo.Zone.hear_clock, ``CA.Echo.Zone.hear_park,
    ``CA.Echo.Zone.hear_stop, ``CA.Echo.Zone.no_false_herald, ``CA.Echo.Zone.hear_herald,
    ``CA.Echo.Zone.hear_data, ``CA.Echo.Zone.hear_parked, ``CA.Echo.Zone.run_phase,
    ``CA.Echo.Zone.data_run, ``CA.Echo.Zone.data_word, ``CA.Echo.Zone.clean_samples,
    ``CA.Echo.Zone.feedback, ``CA.Echo.Zone.closed_loop, ``CA.Echo.Zone.admissible,
    ``CA.Echo.Zone.physical, ``CA.Echo.Zone.alarm_iff, ``CA.Echo.Zone.detects,
    ``CA.Echo.Zone.halt_bound, ``CA.Echo.Zone.choose_a0, ``CA.Echo.Zone.zone_controller,
    ``CA.Echo.Zone.zone_controller_bound, ``CA.Echo.Zone.query_pin,
    ``CA.Echo.Zone.within, ``CA.Echo.Zone.device_on_port, ``CA.Echo.Zone.zone_universal,
    ``CA.Echo.Zone.s0_empty, ``CA.Echo.Zone.choose_a0_3]
  let env ← getEnv
  for n in data ++ names do
    unless (env.checked.get.find? n).isSome do throwError "Missing declaration {n}"
  for name in names do
    IO.println s!"Auditing {name}"
  let (_, constructors) := ((data.forM CollectAxioms.collect).run env).run {}
  for ax in constructors.axioms do
    unless #[``propext, ``Quot.sound].contains ax do
      throwError "Unexpected encoder axiom {ax}"
  IO.println s!"Encoder axioms {constructors.axioms}"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Combined axioms {s.axioms}"
  IO.println "Serial audit passed"

#check CA.SerialLine.Planar.even
#check CA.SerialLine.Planar.even_dual
#check CA.SerialLine.Planar.any_tick
#check CA.SerialLine.Planar.any_tick_dual
