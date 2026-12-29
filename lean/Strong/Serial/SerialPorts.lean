import HSignals

/-! The five boundary equations identify every external bit of the
    controller. The two crossing signals are taken from the same nets. -/
namespace CA.SerialLoader
open Gate Gate.Node Fabric.Path SerialLine
open Echo.Port
open Echo.Port.Cross.Layout (Traffic)

def traffic (s : Node.Streams) (w : Word) (even : w.m%2=0) : Traffic where
  W := fun _ => writes w.m w.x
  A := fun _ => Together.query
  ok := fun _ => Together.safe w.big even (scheduled w.m w.x)
  buses := fun q j => s (crossId j) q

theorem clock (s : Node.Streams) (w : Word) (even : w.m%2=0) :
    (traffic s w even).W 0 0 = true := rfl

theorem alignment (s : Node.Streams) (w : Word) (even : w.m%2=0)
    (h29 : s 29 = fun q => decide (q = enable w.m))
    (h30 : s 30 = fun q => inputWrites w.m w.x (q+1))
    (h31 : s 31 = reply (writes w.m w.x) Together.query)
    (h42 : s 42 = fun q => Together.query (q+1))
    (h345 : s 345 = fun q => writes w.m w.x (q+1)) :
    Alignment s (traffic s w even) w.train := by
  constructor
  · intro j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact h29
    · exact h30
  · intro i
    rw [show i = 0 by omega]
    exact h31
  · intro i
    rw [show i = 0 by omega]
    exact h345
  · intro i
    rw [show i = 0 by omega]
    exact h42
  · intro j q
    rfl

#print axioms alignment
#print axioms clock
end CA.SerialLoader
