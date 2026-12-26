/-
A fast simulator that Lean's kernel can run: a w-wide patch is one natural number, bit y * w + x being the cell in column x and row y.
Theorem: away from the edge, one step of the packed simulator is one step of the automaton.
-/
import Universal.Bend
namespace CA

def pick (b : Bool) (s : Nat) : Nat := if b then s else 0

/-- One step on packed cells. full = 2^N - 1, where N is the number of cells. -/
def Rule.packedStep (r : Rule) (w full s : Nat) : Nat :=
  let u := s <<< w; let d := s >>> w; let l := s <<< 1; let e := s >>> 1
  let p := u ^^^ d; let a := u &&& d; let q := l ^^^ e; let b := l &&& e
  let nv := (u ||| d) ^^^ full; let nh := (l ||| e) ^^^ full
  let c0 := nv &&& nh; let c1 := (p &&& nh) ||| (q &&& nv); let c2 := p &&& q; let c3 := (a &&& nh) ||| (b &&& nv); let c4 := (a &&& q) ||| (b &&& p); let c5 := a &&& b
  let born := pick (r.born 0) c0 ||| pick (r.born 1) c1 ||| pick (r.born 2) c2 ||| pick (r.born 3) c3 ||| pick (r.born 4) c4 ||| pick (r.born 5) c5
  let surv := pick (r.surv 0) c0 ||| pick (r.surv 1) c1 ||| pick (r.surv 2) c2 ||| pick (r.surv 3) c3 ||| pick (r.surv 4) c4 ||| pick (r.surv 5) c5
  ((s ^^^ full) &&& born) ||| (s &&& surv)

theorem testBit_pick (b : Bool) (s k : Nat) : (pick b s).testBit k = (b && s.testBit k) := by cases b <;> simp [pick]

theorem Rule.testBit_packedStep (r : Rule) (w N s k : Nat) (hk : k < N) (hw : w ≤ k) (h1 : 1 ≤ k) :
    (r.packedStep w (2 ^ N - 1) s).testBit k = r.next (s.testBit k) (s.testBit (k - w)) (s.testBit (k + 1)) (s.testBit (k + w)) (s.testBit (k - 1)) := by
  have e1 : 1 + k = k + 1 := Nat.add_comm _ _
  have e2 : w + k = k + w := Nat.add_comm _ _
  simp only [Rule.packedStep, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, testBit_pick,
    Nat.testBit_two_pow_sub_one, hk, hw, h1, decide_true, Bool.true_and, e1, e2]
  cases s.testBit k <;> cases s.testBit (k - w) <;> cases s.testBit (k + 1) <;> cases s.testBit (k + w) <;> cases s.testBit (k - 1) <;>
    simp [Rule.next, cls]

/-- The cell in column x, row y. -/
def cellAt (w s x y : Nat) : Bool := s.testBit (y * w + x)

theorem Rule.cellAt_packedStep (r : Rule) (w h s x y : Nat) (hx : 1 ≤ x) (hx' : x < w) (hy : 1 ≤ y) (hy' : y < h) :
    cellAt w (r.packedStep w (2 ^ (w * h) - 1) s) x y =
      r.next (cellAt w s x y) (cellAt w s x (y - 1)) (cellAt w s (x + 1) y) (cellAt w s x (y + 1)) (cellAt w s (x - 1) y) := by
  unfold cellAt
  have b1 : (y + 1) * w ≤ h * w := Nat.mul_le_mul_right w hy'
  have b2 : 1 * w ≤ y * w := Nat.mul_le_mul_right w hy
  have b3 : (y + 1) * w = y * w + w := Nat.succ_mul y w
  have b4 : (y - 1) * w + w = y * w := by rw [← Nat.succ_mul]; congr 1; omega
  have b5 : h * w = w * h := Nat.mul_comm _ _
  rw [r.testBit_packedStep w (w * h) s (y * w + x) (by omega) (by omega) (by omega)]
  rw [show y * w + x - w = (y - 1) * w + x by omega, show y * w + x + 1 = y * w + (x + 1) by omega, show y * w + x + w = (y + 1) * w + x by omega, show y * w + x - 1 = y * w + (x - 1) by omega]

#print axioms Rule.cellAt_packedStep
end CA
