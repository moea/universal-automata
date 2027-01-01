import StationSpec
import ZoneLogicTable

/-! The zone controller on the gate row. The circuit proof supplies the
stream equations directly. -/
namespace CA.Gate.Node.Row
open CA.ZoneLine.Logic

/-- Indices 2 to 51 are registers, 52 to 54 are external inputs and
55 to 783 are veto outputs. A register gets its input one slot late. -/
def driver (i : Nat) := source ⟨(i-2)%50,Nat.mod_lt _ (by decide)⟩
def legs (i : Nat) := veto ⟨(i-55)%729,Nat.mod_lt _ (by decide)⟩

structure Run where
  s : Streams
  zero : ∀ q, s 0 q = false
  one : ∀ q, s 1 q = true
  start : ∀ i, 2 ≤ i → i < 52 → s i 0 = false
  tick : ∀ q i, 2 ≤ i → i < 52 → s i (q+1) = s (driver i) q
  gates : ∀ q i, 55 ≤ i → i < 784 → s i q = (s (legs i).2 q && !s (legs i).1 q)

def spec : StationSpec := ⟨52, 781, 3, 415, driver, legs⟩

theorem Run.laws (a : Run) : spec.Laws a.s where
  zero := a.zero
  one := a.one
  start := a.start
  tick := a.tick
  gates q i lo hi := by
    change 52 ≤ i at lo
    change i < 781 at hi
    exact a.gates q (i+3) (by omega) (by omega)

end CA.Gate.Node.Row
