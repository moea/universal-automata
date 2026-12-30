import StationSpec
import LogicTable

/-! Single-diagonal controller. The serial circuit proof supplies the
stream equations directly. -/
namespace CA.Gate.Node.Row
open CA.SerialLine.Logic

/-- Indices 2 to 28 are registers, 29 to 31 are external inputs and
32 to 345 are veto outputs. A register gets its input one slot late. -/
def driver (i : Nat) := source ⟨(i-2)%27,Nat.mod_lt _ (by decide)⟩
def legs (i : Nat) := veto ⟨(i-32)%314,Nat.mod_lt _ (by decide)⟩

structure Run where
  s : Streams
  zero : ∀ q, s 0 q = false
  one : ∀ q, s 1 q = true
  start : ∀ i, 2 ≤ i → i < 29 → s i 0 = false
  tick : ∀ q i, 2 ≤ i → i < 29 → s i (q+1) = s (driver i) q
  gates : ∀ q i, 32 ≤ i → i < 346 → s i q = (s (legs i).2 q && !s (legs i).1 q)

def spec : StationSpec := ⟨29, 343, 3, 85, driver, legs⟩

theorem Run.laws (a : Run) : spec.Laws a.s where
  zero := a.zero
  one := a.one
  start := a.start
  tick := a.tick
  gates q i lo hi := by
    change 29 ≤ i at lo
    change i < 343 at hi
    exact a.gates q (i+3) (by omega) (by omega)

end CA.Gate.Node.Row
