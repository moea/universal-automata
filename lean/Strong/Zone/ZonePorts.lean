import HSignals

/-! The five boundary equations identify every external bit of the zone
    controller. The two crossing signals are taken from the same nets. -/
namespace CA.ZoneLoader
open Gate Gate.Node Fabric.Path
open CA.Echo.Zone
open Echo.Port
open Echo.Port.Cross.Layout (Traffic)

noncomputable def traffic (s : Node.Streams) (w : Word) : Traffic where
  W := fun _ => wr w.x w.a0
  A := fun _ => qry
  ok := fun _ => (admissible w.x w.a0 w.first).gap
  buses := fun q j => s (crossId j) q

theorem clock (s : Node.Streams) (w : Word) : (traffic s w).W 0 0 = true :=
  (wr_iff w.x w.a0 0).mpr (.inl (.inl rfl))

theorem alignment (s : Node.Streams) (w : Word)
    (h52 : s 52 = fun q => decide (q = enable w.a0))
    (h53 : s 53 = fun q => startWrites w.x w.a0 (q+1))
    (h54 : s 54 = reply (wr w.x w.a0) qry)
    (h783 : s 783 = fun q => qry (q+1))
    (h782 : s 782 = fun q => wr w.x w.a0 (q+1)) :
    Alignment s (traffic s w) w.train := by
  constructor
  · intro j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact h52
    · exact h53
  · intro i
    rw [show i = 0 by omega]
    exact h54
  · intro i
    rw [show i = 0 by omega]
    exact h782
  · intro i
    rw [show i = 0 by omega]
    exact h783
  · intro j q
    rfl

#print axioms alignment
#print axioms clock
end CA.ZoneLoader
