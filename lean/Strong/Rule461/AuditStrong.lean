import Examples
import DistinctPackets
import FirstHit
import SerialHandover
import SerialRegister
import Flight
import NineSpace
import OptimalAudit
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Traverse both the data constructors and the complete proof roots
in the kernel environment. Fail the build on any unexpected axiom. -/
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000

run_cmd do
  let names := #[``CA.Strong.space, ``CA.Strong.any_space,
    ``CA.Strong.required, ``CA.RadiusLower.patched,
    ``CA.Gate.Flight.unique, ``CA.Loader.Smaller.packet_count,
    ``CA.Diagonal.Pair.advance,
    ``CA.Diagonal.Pair.alternate,
    ``CA.Diagonal.Pair.Echo.tap_spec,
    ``CA.Diagonal.Pair.Echo.probe,
    ``CA.Echo.Port.read_shift,
    ``CA.Echo.Port.transactionGap,
    ``CA.Echo.recover,
    ``CA.Echo.Bank.read,
    ``CA.Board.Program.consistent,
    ``CA.Board.stops_iff, ``CA.Board.Program.fires_at,
    ``CA.Gate.Node.Row.StationSpec.model_law, ``CA.Gate.Node.Row.table_valid,
    ``CA.Gate.Node.Row.Run.laws,
    ``CA.Fabric.compose, ``CA.Fabric.protect, ``CA.Fabric.Path.Zones.safe,
    ``CA.Wire.guarded_ok, ``CA.Fabric.together, ``CA.Gate.Node.System.execute,
    ``CA.Gate.Node.System.matching, ``CA.Gate.Node.System.full, ``CA.Gate.Node.System.autonomous,
    ``CA.Strong.live_count, ``CA.AnyTick.extra_sites,
    ``CA.Strong.cell_correct, ``CA.Strong.sites_eq,
    ``Stream15.NoLast.extended,
    ``Stream15.Serial.round, ``Stream15.Serial.halt, ``Stream15.Serial.stopped,
    ``Stream15.Serial.startup, ``Stream15.Serial.block, ``Stream15.Serial.alarm_iff,
    ``Stream15.Serial.timer, ``Stream15.Serial.compact, ``Stream15.Serial.register,
    ``CA.SerialLine.scan, ``CA.SerialLine.feedback, ``CA.SerialLine.outputs,
    ``CA.SerialLine.fire, ``CA.SerialLine.hit, ``CA.SerialLine.consistent,
    ``CA.SerialLine.universal,
    ``CA.SerialLine.Handover.initial, ``CA.SerialLine.Handover.slot,
    ``CA.SerialLine.Handover.coast, ``CA.SerialLine.Handover.consistent,
    ``CA.SerialLine.Handover.reply_bit, ``CA.SerialLine.Handover.universal,
    ``CA.Together.clock, ``CA.Together.prefixQuiet, ``CA.Together.data,
    ``CA.Together.blank, ``CA.Together.timing, ``CA.OnePort.port_read,
    ``CA.OneLine.port_read, ``CA.Gate.Node.System.load_correct,
    ``CA.Strong.cell, ``CA.Strong.sites, ``CA.Strong.draw_sites,
    ``CA.Gate.Node.System.exterior, ``CA.Gate.Node.System.starts,
    ``CA.Gate.Node.System.strong, ``CA.Gate.Node.System.strong1227,
    ``CA.Strong.rule461, ``CA.Strong.rule1227,
    ``CA.AnyTick.cell_correct, ``CA.AnyTick.new_encoder,
    ``CA.AnyTick.impact_trace, ``CA.AnyTick.terminal_only,
    ``CA.AnyTick.physical, ``CA.AnyTick.first_even,
    ``CA.AnyTick.first_time, ``CA.AnyTick.first_time_dual,
    ``CA.AnyTick.first_hit, ``CA.AnyTick.dark_until, ``CA.AnyTick.detects,
    ``CA.Strong.anyTick461, ``CA.Strong.anyTick1227,
    ``CA.Strong.Example.operation_lengths, ``CA.Strong.Example.queue_lengths,
    ``CA.Strong.Example.different, ``CA.Strong.Example.anyTickDifferent]
  let env ← getEnv
  let data := #[``CA.Strong.cell, ``CA.Strong.sites, ``CA.Gate.Node.System.extent,
    ``CA.AnyTick.cell, ``CA.AnyTick.sites, ``Stream15.input,
    ``CA.SerialLine.exponent, ``CA.SerialLine.initial, ``CA.SerialLine.step, ``CA.SerialLine.alarm,
    ``CA.SerialLine.Handover.trajectory, ``CA.SerialLine.Handover.alarm]
  let (_, constructors) := ((data.forM CollectAxioms.collect).run env).run {}
  for ax in constructors.axioms do
    unless #[``propext, ``Quot.sound].contains ax do
      throwError "Unexpected encoder axiom {ax}"
  IO.println s!"Encoder axioms {constructors.axioms}"
  for n in names do
    unless (env.checked.get.find? n).isSome do throwError "Missing declaration {n}"
    IO.println s!"Auditing {n}"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Combined axioms {s.axioms}"

#check CA.Strong.rule461
#check CA.Strong.rule1227
#check CA.Strong.anyTick461
#check CA.Strong.anyTick1227
