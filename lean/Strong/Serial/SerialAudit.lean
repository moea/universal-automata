import SerialPair
import SerialCount
import SerialSpace
import SerialHardware
import SerialRegister
import OptimalAudit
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
    ``CA.SerialLine.Planar.Marked.markerSites]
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
    ``CA.SerialLine.Planar.first_time, ``CA.SerialLine.Planar.first_time_dual]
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
