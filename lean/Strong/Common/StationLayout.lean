import StationSpec
import Board

/-! Nine-diagonal controller. Inputs 48 to 66 account for the offset
of 19 between a veto station and the signal it emits. -/
namespace CA.Gate.Node.Row

def spec : StationSpec := ⟨48, 667, 19, 165, Board.driver, Board.legs⟩

structure Run where
  e : Nat → Board.Env
  start : ∀ i, 2 ≤ i → i < 48 → e 0 i = false
  tick : ∀ q i, 2 ≤ i → i < 48 → e (q+1) i = Board.feedback (e q) i

def Run.s (a : Run) : Streams := fun i q => Board.signal (a.e q) i
theorem Run.zero (a : Run) (q : Nat) : a.s 0 q = false :=
  (Board.constant (a.e q)).1
theorem Run.one (a : Run) (q : Nat) : a.s 1 q = true :=
  (Board.constant (a.e q)).2

theorem Run.laws (a : Run) : spec.Laws a.s where
  zero := a.zero
  one := a.one
  start i lo hi := by
    change i < 48 at hi
    exact (Board.input _ i lo (by omega)).trans (a.start i lo hi)
  tick q i lo hi := by
    change i < 48 at hi
    change Board.signal (a.e (q+1)) i = Board.signal (a.e q) (Board.driver i)
    rw [Board.input _ i lo (by omega), a.tick q i lo hi, Board.registers _ i lo hi]
  gates q i lo hi := by
    change 48 ≤ i at lo
    change i < 667 at hi
    exact Board.equations (a.e q) (i+19) (by omega) (by omega)

/-- Any run suffices to bound the input-independent startup picture. -/
def trial : Run where
  e := Nat.rec (fun _ => false) (fun _ p => Board.feedback p)
  start := fun _ _ _ => rfl
  tick := fun _ _ _ _ => rfl

end CA.Gate.Node.Row
