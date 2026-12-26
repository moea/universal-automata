/-
Rule 110, and what it means for one of our rules to run it (Section 9 of the paper).
-/
import Universal.Rules
namespace CA

/-- One step of Rule 110: the new cell is bit 4 * left + 2 * self + right of the number 110. -/
def rule110 (a : Int → Bool) : Int → Bool :=
  fun i => (110 : Nat).testBit (4 * (a (i - 1)).toNat + 2 * (a i).toNat + (a (i + 1)).toNat)

/-- **r runs Rule 110, forever, from every starting row, with these numbers.**
The plane is cut into columns W wide, one for each cell of Rule 110, and into rows H high; y grows downwards.
pic false and pic true are the pictures of a column whose cell starts as 0 or as 1. They differ only in the rows H to 2 H - 1 (the end cap); above that, both are one and the same block, repeated forever; below, the plane is uniform.
Then cell i of generation k can be read, G * k + d steps after the start, from one cell of the plane: the one in column p and in the last row of the block k rows up, in the column of blocks with number s * k - i; the value v there means 0. (Left and right are exchanged, and the row may drift by s columns per generation.) -/
def RunsRule110With (r : Rule) (W H G d : Nat) (s : Int) (p : Nat) (v : Bool) : Prop :=
  0 < W ∧ 0 < H ∧ 0 < G ∧ p < W ∧ ∃ (z : Bool) (pic : Bool → Int → Int → Bool),
    (∀ x y : Int, y < H → pic true x y = pic false x y ∧ pic false x (y - H) = pic false x y) ∧
    (∀ (u : Bool) (x y : Int), 2 * H ≤ y → pic u x y = z) ∧
    ∀ (a : Int → Bool) (k : Nat) (i : Int),
      iter r.ca.step (G * k + d) (fun x y => pic (a (-(x / W))) (x % W) y) (W * (s * k - i) + p) (H - 1 - H * k) = (v ^^ iter rule110 k a i)

/-- r runs Rule 110, forever, from every starting row. -/
def RunsRule110 (r : Rule) : Prop := ∃ W H G d s p v, RunsRule110With r W H G d s p v

theorem RunsRule110With.any {r : Rule} {W H G d : Nat} {s : Int} {p : Nat} {v : Bool} (h : RunsRule110With r W H G d s p v) : RunsRule110 r :=
  ⟨W, H, G, d, s, p, v, h⟩

/-- If a rule runs Rule 110, so does its exchange, with the same numbers except that v is negated. -/
theorem RunsRule110With.exch {r : Rule} {W H G d : Nat} {s : Int} {p : Nat} {v : Bool} (h : RunsRule110With r W H G d s p v) :
    RunsRule110With r.exch W H G d s p (!v) := by
  obtain ⟨hW, hH, hG, hp, z, pic, h1, h2, h3⟩ := h
  refine ⟨hW, hH, hG, hp, !z, fun u x y => !pic u x y, ?_, ?_, ?_⟩
  · intro x y hy; have := h1 x y hy; simp only [this.1, this.2, and_self]
  · intro u x y hy; simp only [h2 u x y hy]
  · intro a k i
    have e : (fun x y => !pic (a (-(x / (W : Int)))) (x % W) y) = neg (fun x y => pic (a (-(x / (W : Int)))) (x % W) y) := rfl
    rw [e, r.iter_exch]
    simp only [neg, h3 a k i]
    cases v <;> cases iter rule110 k a i <;> rfl

theorem RunsRule110.exch {r : Rule} (h : RunsRule110 r) : RunsRule110 r.exch := by
  obtain ⟨W, H, G, d, s, p, v, h⟩ := h; exact h.exch.any

/-- the first generations of Rule 110 from a single 1, as usually pictured -/
theorem rule110_table : (List.range 5).map (fun k => (List.range 6).map fun j : Nat => iter rule110 k (fun i => i == 0) ((j : Int) - 5)) =
    [[false, false, false, false, false, true], [false, false, false, false, true, true], [false, false, false, true, true, true],
     [false, false, true, true, false, true], [false, true, true, true, true, true]] := by decide

end CA
