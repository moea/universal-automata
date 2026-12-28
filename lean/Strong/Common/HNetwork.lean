import HSignalChain
import HBatch

namespace CA.Fabric.Path
open Gate Gate.Node

def spanTrips (s : Node.Streams) (x : RowSpan) :=
  x.val.trips (Table.checked _ x.property) (s x.val.id)

theorem network_clear (s : Node.Streams)
    (distinct : ∀ x y : RowSpan, x.val.bus ≠ y.val.bus →
      ∀ a ∈ spanTrips s x, ∀ b ∈ spanTrips s y, Apart a.part b.part) :
    (network s).Pairwise (fun a b => Apart a.part b.part) := by
  obtain ⟨v,p⟩ := scanned _ _ _ measured
  rw [network,List.pairwise_flatMap]
  constructor
  · intro x _
    exact internal_clear _ _ (v _ x.property).1
      (compile_legs x.val.start (s x.val.id) _ _ (x.val.ready (Table.checked _ x.property)).1)
      (Table.routes_checked _ x.property _).2
  · have both : Table.rows.attach.Pairwise (fun a b => SameClear a.val b.val) := by
      apply List.pairwise_map.mp
      change Table.rows.attach.unattach.Pairwise SameClear
      rwa [List.unattach_attach]
    apply both.imp
    intro x y same
    by_cases h : x.val.bus=y.val.bus
    · exact elsewhere x.val y.val _ _ _ _ (same h)
    · exact distinct x y h

#print axioms network_clear
end CA.Fabric.Path
