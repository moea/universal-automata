import ZonePair
import ZoneCount
import ZoneHardware
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Check the complete transitive axiom sets of the zone installation,
    separately for its encoder and for its correctness proofs. -/
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000

run_cmd do
  let data := #[``Stream15.input, ``CA.ZoneLine.firstZone, ``CA.ZoneLine.zone, ``CA.ZoneLoader.slots,
    ``CA.ZoneLoader.packets, ``CA.ZoneLine.Planar.foundation, ``CA.ZoneLine.Planar.fixedSites,
    ``CA.ZoneLine.Planar.word, ``CA.ZoneLine.Planar.plane, ``CA.ZoneLine.Planar.sites,
    ``CA.ZoneLine.Planar.anySites, ``CA.ZoneLine.Planar.cell, ``CA.ZoneLine.Planar.cellAtAnyTick,
    ``CA.ZoneLine.Planar.anyCell, ``CA.ZoneLine.Planar.time, ``CA.ZoneLine.Planar.Marked.markerSites,
    ``CA.Echo.Zone.cstep, ``CA.Echo.Zone.Dev.next, ``CA.Echo.Zone.hsn, ``CA.ZoneLine.Logic.pin]
  let names := CA.ZoneLine.pairRoots ++ #[``CA.ZoneLine.Logic.cstep_eq,
    ``CA.ZoneLine.Logic.gates, ``CA.ZoneLine.Logic.registers, ``CA.ZoneLine.Logic.register_count,
    ``CA.ZoneLine.Logic.latched, ``CA.ZoneLine.Logic.outs, ``CA.ZoneLine.Logic.packed_state,
    ``CA.ZoneLine.Logic.pins, ``CA.ZoneLine.Planar.hardware,
    ``CA.ZoneLine.first_zone, ``CA.ZoneLine.zone_ok, ``CA.ZoneLine.alarm_slot,
    ``CA.ZoneLine.alarm_iff, ``CA.ZoneLine.slot_bound, ``CA.ZoneLoader.alignment,
    ``CA.ZoneLoader.start_writes, ``CA.ZoneLoader.load_correct, ``CA.ZoneLoader.packet_count,
    ``CA.Gate.Node.Row.StationSpec.model_law, ``CA.Gate.Node.Row.table_valid,
    ``CA.Gate.Node.Row.Run.laws, ``CA.Fabric.Path.separated, ``CA.Gate.Node.System.matching,
    ``CA.ZoneLine.Planar.alarm_wire, ``CA.ZoneLine.Planar.unpatched,
    ``CA.AnyTick.terminal_only, ``CA.AnyTick.local_at, ``CA.AnyTick.patch_at,
    ``CA.ZoneLine.Planar.pins, ``CA.ZoneLine.Planar.world, ``CA.ZoneLine.Planar.autonomous,
    ``CA.ZoneLine.Planar.reduction, ``CA.ZoneLine.Planar.starts, ``CA.ZoneLine.Planar.exterior,
    ``CA.ZoneLine.Planar.draw_sites, ``CA.ZoneLine.Planar.any_correct,
    ``CA.ZoneLine.Planar.cell_correct, ``CA.ZoneLine.Planar.cellAtAnyTick_correct,
    ``CA.ZoneLine.Planar.radius_bound, ``CA.ZoneLine.Planar.any_exterior,
    ``CA.ZoneLine.Planar.any_radius_bound, ``CA.ZoneLine.Planar.count,
    ``CA.ZoneLine.Planar.even, ``CA.ZoneLine.Planar.even_dual,
    ``CA.ZoneLine.Planar.any_tick, ``CA.ZoneLine.Planar.any_tick_dual,
    ``CA.ZoneLine.Planar.first_even, ``CA.ZoneLine.Planar.first_time,
    ``CA.ZoneLine.Planar.first_time_dual, ``CA.ZoneLine.Planar.time_bound,
    ``Stream15.Moves.moves, ``Stream15.Moves.width_le,
    ``CA.ZoneLine.Planar.polynomial_hit, ``CA.ZoneLine.Planar.polynomial_hit_dual,
    ``CA.ZoneLine.Planar.time_limit, ``CA.ZoneLine.Planar.time_limit_dual,
    ``CA.ZoneLine.Planar.start_bound, ``CA.ZoneLine.Planar.polynomial_marker,
    ``CA.ZoneLine.Planar.Marked.first, ``CA.ZoneLine.Planar.marker_family, ``CA.Echo.Zone.zone_controller]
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
  IO.println "Zone audit passed"

#check CA.ZoneLine.Planar.any_tick
#check CA.ZoneLine.Planar.any_tick_dual
#check CA.ZoneLine.Planar.first_time
#check CA.ZoneLine.Planar.time_bound
#check CA.ZoneLine.Planar.radius_bound
#check CA.ZoneLine.Planar.polynomial_hit
#check CA.ZoneLine.Planar.time_limit
#check CA.ZoneLine.Planar.start_bound
