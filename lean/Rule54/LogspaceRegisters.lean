import LogspacePascal

/-!
First-order programs for bounded-register transducers. A program is fixed
before the input word is given. Its only access to that word is by length
and individual bits. Tables are literal parts of the program. Each call
passes two scalar arguments. Neither loop can return a list.
-/
namespace Detector.Loader

/-- The least power of two at least `n`, including `roundUp 0 = 1`. -/
def roundUp (n : Nat) := 2 ^ (if n ≤ 1 then 0 else (n - 1).log2 + 1)

theorem roundUp_le (n : Nat) : roundUp n ≤ 2*n + 1 := by
  unfold roundUp
  split
  · simp
  · rw [Nat.pow_succ]
    have := Nat.log2_self_le (show n - 1 ≠ 0 by omega)
    omega

/-- A descending loop with one saturating accumulator. -/
def sumLoop (B : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | j+1, a => sumLoop B f j (min B (a + f j))

inductive Expr where
  | x | y | size
  | lit (n : Nat)
  | read (i : Expr)
  | table (t : List Bool) (i : Expr)
  | round (n : Expr)
  | add (a b : Expr)
  | sub (a b : Expr)
  | band (a b : Expr)
  | ifLt (a b yes no : Expr)
  | call (a body : Expr)
  | sum (n body : Expr)
  | parity (n body : Expr)

/-- Evaluate in two registers x and y, with inclusive register limit B.
Calls reset y. Both folds bind x to the descending index and y to the
caller's x. All natural numbers entering from outside are saturated. -/
def Expr.eval (w : List Bool) (B : Nat) : Expr → Nat → Nat → Nat
  | .x, u, _ => u
  | .y, _, v => v
  | .size, _, _ => min B w.length
  | .lit n, _, _ => min B n
  | .read i, u, v => (digit w (i.eval w B u v)).toNat
  | .table t i, u, v => (digit t (i.eval w B u v)).toNat
  | .round n, u, v => min B (roundUp (n.eval w B u v))
  | .add a b, u, v => min B (a.eval w B u v + b.eval w B u v)
  | .sub a b, u, v => a.eval w B u v - b.eval w B u v
  | .band a b, u, v => a.eval w B u v &&& b.eval w B u v
  | .ifLt a b yes no, u, v =>
    if a.eval w B u v < b.eval w B u v then yes.eval w B u v else no.eval w B u v
  | .call a body, u, v => body.eval w B (a.eval w B u v) 0
  | .sum n body, u, v => sumLoop B (fun j => body.eval w B j u) (n.eval w B u v) 0
  | .parity n body, u, v =>
    (xorLoop (fun j => body.eval w B j u == 1) (n.eval w B u v) false).toNat

/-- An indexed output tape. Length is requested with both arguments
zero. The i-th bit is requested with x = i and y = 0. -/
structure Writer where
  length : Expr
  bit : Expr

/-- The transcript of successive writes to a one-way output. -/
def Writer.output (p : Writer) (w : List Bool) (B : Nat) : List Bool :=
  List.ofFn (fun i : Fin (p.length.eval w B 0 0) => p.bit.eval w B i.val 0 == 1)

/-- A single program works on all inputs with a linear register limit.
Any larger limit gives exactly the same transcript. -/
def Printable (f : List Bool → List Bool) : Prop :=
  ∃ (p : Writer) (c : Nat), ∀ (w : List Bool) (B : Nat), c * (w.length+1) ≤ B →
    1 ≤ B → p.output w B = f w

theorem sumLoop_bounded (B : Nat) (f : Nat → Nat) (n a : Nat) (ha : a ≤ B) :
    sumLoop B f n a ≤ B := by
  induction n generalizing a with
  | zero => exact ha
  | succ n ih => exact ih _ (Nat.min_le_left _ _)

theorem bit_bounded (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem Expr.bounded (p : Expr) (w : List Bool) {B u v : Nat}
    (hB : 1 ≤ B) (hu : u ≤ B) (hv : v ≤ B) : p.eval w B u v ≤ B := by
  induction p generalizing u v with
  | x => exact hu
  | y => exact hv
  | size | lit | round | add => exact Nat.min_le_left _ _
  | read | table | parity => exact Nat.le_trans (bit_bounded _) hB
  | sub _ _ ia _ => exact Nat.le_trans (Nat.sub_le _ _) (ia hu hv)
  | band _ _ ia _ => exact Nat.le_trans Nat.and_le_left (ia hu hv)
  | ifLt _ _ _ _ _ _ iy ino =>
    rw [eval]
    split
    · exact iy hu hv
    · exact ino hu hv
  | call _ _ ia ib => exact ib (ia hu hv) (Nat.zero_le _)
  | sum => exact sumLoop_bounded _ _ _ _ (Nat.zero_le _)

end Detector.Loader
