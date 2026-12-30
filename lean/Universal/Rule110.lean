/-
Rule 110, and what it means for one of our rules to run it (Theorem D of the pattern occurrence paper).
-/
import Universal.Rules
namespace CA

/-- The local update of a binary, radius-one rule in left-to-right order. -/
abbrev Elementary := Bool → Bool → Bool → Bool

def rowStep (f : Elementary) (a : Int → Bool) : Int → Bool :=
  fun i => f (a (i - 1)) (a i) (a (i + 1))

/-- Bit 4 * left + 2 * self + right of the number 110. -/
def local110 (l m r : Bool) : Bool :=
  (110 : Nat).testBit (4 * l.toNat + 2 * m.toNat + r.toNat)

def rule110 := rowStep local110

/-- Run a binary row update from every starting row. The plane is cut into
columns of width W and rows of height H, with y increasing downwards.
The two column pictures differ only on the end cap H ≤ y < 2H. They
repeat a common block above it and are uniform below it.

Read cell i of generation k at time G*k+d, column p of block s*k-i, on
the last row of the block k levels up. The colour v represents zero. -/
def RunsRowWith (step : (Int → Bool) → Int → Bool)
    (r : Rule) (W H G d : Nat) (s : Int) (p : Nat) (v : Bool) : Prop :=
  0 < W ∧ 0 < H ∧ 0 < G ∧ p < W ∧ ∃ (z : Bool) (pic : Bool → Int → Int → Bool),
    (∀ x y : Int, y < H → pic true x y = pic false x y ∧ pic false x (y - H) = pic false x y) ∧
    (∀ (u : Bool) (x y : Int), 2 * H ≤ y → pic u x y = z) ∧
    ∀ (a : Int → Bool) (k : Nat) (i : Int),
      iter r.ca.step (G * k + d) (fun x y => pic (a (-(x / W))) (x % W) y) (W * (s * k - i) + p) (H - 1 - H * k) = (v ^^ iter step k a i)

/-- Colour exchange preserves the simulated orbit and negates the readout colour. -/
theorem RunsRowWith.exch {step : (Int → Bool) → Int → Bool}
    {r : Rule} {W H G d : Nat} {s : Int} {p : Nat} {v : Bool}
    (h : RunsRowWith step r W H G d s p v) :
    RunsRowWith step r.exch W H G d s p (!v) := by
  obtain ⟨hW, hH, hG, hp, z, pic, h1, h2, h3⟩ := h
  refine ⟨hW, hH, hG, hp, !z, fun u x y => !pic u x y, ?_, ?_, ?_⟩
  · intro x y hy; have := h1 x y hy; simp only [this.1, this.2, and_self]
  · intro u x y hy; simp only [h2 u x y hy]
  · intro a k i
    have e : (fun x y => !pic (a (-(x / (W : Int)))) (x % W) y) = neg (fun x y => pic (a (-(x / (W : Int)))) (x % W) y) := rfl
    rw [e, r.iter_exch]
    simp only [neg, h3 a k i]
    cases v <;> cases iter step k a i <;> rfl

/-- Run Rule 110 with the indicated geometry and readout. -/
def RunsRule110With := RunsRowWith rule110

/-- r runs Rule 110, forever, from every starting row. -/
def RunsRule110 (r : Rule) : Prop := ∃ W H G d s p v, RunsRule110With r W H G d s p v

theorem RunsRule110With.any {r : Rule} {W H G d : Nat} {s : Int} {p : Nat} {v : Bool} (h : RunsRule110With r W H G d s p v) : RunsRule110 r :=
  ⟨W, H, G, d, s, p, v, h⟩

/-- If a rule runs Rule 110, so does its exchange, with the same numbers except that v is negated. -/
theorem RunsRule110With.exch {r : Rule} {W H G d : Nat} {s : Int} {p : Nat} {v : Bool} (h : RunsRule110With r W H G d s p v) :
    RunsRule110With r.exch W H G d s p (!v) :=
  RunsRowWith.exch h

theorem RunsRule110.exch {r : Rule} (h : RunsRule110 r) : RunsRule110 r.exch := by
  obtain ⟨W, H, G, d, s, p, v, h⟩ := h; exact h.exch.any

/-- the first generations of Rule 110 from a single 1, as usually pictured -/
theorem rule110_table : (List.range 5).map (fun k => (List.range 6).map fun j : Nat => iter rule110 k (fun i => i == 0) ((j : Int) - 5)) =
    [[false, false, false, false, false, true], [false, false, false, false, true, true], [false, false, false, true, true, true],
     [false, false, true, true, false, true], [false, true, true, true, true, true]] := by decide

end CA
