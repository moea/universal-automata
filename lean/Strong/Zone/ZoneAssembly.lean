import GateRealize
import RouteAudit
import ZoneStart

/-! The zone controller in the plane. The signals of its circuit satisfy
    the boundary equations of the drawing, so the drawing runs by itself. -/
namespace CA.ZoneLine.Planar
open Gate Gate.Node Gate.Node.System Fabric Fabric.Path
open Rule54Lean Tag SourceMachine

theorem world (a : Row.Run) (d : Echo.Port.Cross.Layout.Traffic)
    (w : Fin 2 → Loader.Train) (h : Alignment a.s d w) : Autonomous a d w :=
  realize a d w h (separated a.s)

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

theorem pins (q : Nat) :
    Logic.PinsAt (Stream15.input M z) (zone M z) (row M z).s q :=
  Logic.pins _ _ (zone_ok M z).1 (zone_ok M z).2.2 (Loader.width_pos M z) (zone_ok M z).2.1 rfl rfl q

theorem autonomous : Autonomous (row M z) (memory M z) (word M z).train :=
  world _ _ _ (ZoneLoader.alignment _ _ (funext fun q => (pins M z q).enableWire)
    (funext fun q => (pins M z q).inputWire) (funext fun q => (pins M z q).replyWire)
    (funext fun q => (pins M z q).probeWire) (funext fun q => (pins M z q).writeWire))

theorem reduction :
    (∃ n, StopsIn (U15Universal.sourceStep M) n z) ↔
    ∃ t, run hostRule (2*t) (plane M z) 0 0 = true := by
  rw [←starts, (autonomous M z).2.2,alarm_iff]
  apply exists_congr
  intro q
  change _ ↔ (row M z).s 415 q = true
  rw [(pins M z q).haltWire]
  rfl

#print axioms world
#print axioms autonomous
#print axioms reduction
end CA.ZoneLine.Planar
