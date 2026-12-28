import GateRealize
import HNetwork
namespace CA.Gate.Node.System
open Fabric Fabric.Path
open Echo.Port.Cross.Layout (Traffic)

/-- The remaining spatial separation for independent route buses. -/
def Distinct : Prop :=
  ∀ (x y : Span) (hx : x ∈ Table.rows) (hy : y ∈ Table.rows), x.bus ≠ y.bus →
    ∀ (f g : Nat → Bool) (a : Trip), a ∈ x.trips (Table.checked x hx) f →
    ∀ b, b ∈ y.trips (Table.checked y hy) g → Apart a.part b.part

theorem isolated (h : Distinct) (s : Node.Streams) : independent s := by
  apply network_clear s
  intro x y ne a ha b hb
  exact h x.val y.val x.property y.property ne (s x.val.id) (s y.val.id) a ha b hb

theorem world (clear : Distinct) (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train)
    (h : Alignment a.s d w) (clock : d.W 0 = Echo.Port.clockWrite) :
    Autonomous a d w := realize a d w h clock (isolated clear _)

#print axioms isolated
#print axioms world
end CA.Gate.Node.System
