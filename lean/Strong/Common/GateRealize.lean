import GateReality
import HContact
/-! Endpoint matching for the full drawing. The indexed checks cover the
same physical jack, signal ID and launch time at both ends of every
clipped chain. Interior handoffs follow by composition. -/
namespace CA.Gate.Node.System
open Fabric Fabric.Path
open Echo.Port.Cross.Layout (Traffic)

theorem matching (s : Node.Streams) : Matches s := by
  intro z
  have k := bridge s z
  change ((∃ x ∈ starts, z = Contact.signal s x) ∨ (∃ t ∈ network s, z = t.part.emit)) ↔
    ((∃ x ∈ stops, z = Contact.signal s x) ∨ (∃ t ∈ network s, z = t.part.receive)) at k
  simp only [source_mem,target_mem] at k
  exact k

theorem realize (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train)
    (h : Alignment a.s d w) (clock : d.W 0 = Echo.Port.clockWrite)
    (k : independent a.s) : Autonomous a d w :=
  autonomous a d w h clock (matching _) k

#print axioms matching
#print axioms realize
end CA.Gate.Node.System
