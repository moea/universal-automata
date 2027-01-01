import GateRow
import HTable
import PortLayout

/-! Count the installed devices and the cut links from the checked drawing.
The clock is a fork. A veto fed by a delayed input is a register, and
the sole veto with output zero absorbs the halt signal. -/
namespace CA.ZoneLine.Planar
open Gate.Node Fabric.Path

inductive Role where
  | logic | register | terminal | fork
  deriving DecidableEq

def role (c : Cell) : Role :=
  match c.kind with
  | .fork => .fork
  | .veto =>
    if c.b.lag then .register else if c.out = 0 then .terminal else .logic

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- Each link supplies one span except the two listed crossing buses,
which supply two consecutive spans apiece. -/
theorem hardware :
    let devices := (List.finRange _).map (fun i => role (Row.cell i))
    let cuts := (Echo.Port.Cross.Layout.routes 0).map (·.bus)
    devices.length = 1510 ∧ devices.count .logic = 729 ∧
    devices.count .register = 50 ∧ devices.count .terminal = 1 ∧ devices.count .fork = 730 ∧
    cuts = [442,2240] ∧ Table.rows.length = 2244 ∧
    Table.rows.map (·.bus) =
      (List.range 2242).flatMap (fun i => if cuts.contains i then [i,i] else [i]) := by
  decide +kernel

#print axioms hardware
end CA.ZoneLine.Planar
