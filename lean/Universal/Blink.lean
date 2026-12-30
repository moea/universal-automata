/-
Theorem D of the pattern occurrence paper. In rule 3272 the end caps settle, but with the starting row of all ones one cell in each of the lowest blocks keeps blinking.
-/
import Universal.D.R3272
namespace CA.R3272

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

def capAt (c : Row) (t : Nat) : Nat :=
  tower.b.state (Rule.ofNat 3272) (tower.capSeams c) (tower.capStart c) t

def blockAt (c : Row) (t : Nat) : Nat :=
  tower.b.state (Rule.ofNat 3272) (tower.seams c) (tower.start c) t

-- The two possible initial end caps are both fixed by the settling time.
theorem caps_fixed (c : Row) (h : c 0 = 0 ∨ c 0 = 1) :
    capAt c 1839 = capAt c 1840 := by
  have eq : capAt c = capAt (fun _ => c 0) := by
    have e : tower.capSeams c = tower.capSeams (fun _ => c 0) := by
      simp [Tower.capSeams, tower, Choice.at]
    unfold capAt Tower.capStart
    rw [e]
  rw [eq]
  rcases h with h|h <;> rw [h] <;> decide +kernel
#print axioms caps_fixed

-- For the all-ones input, each block in row zero blinks at exactly (9,1116).
-- Packed pictures have a one-cell border and a stride of 202.
theorem block_blinks :
    (blockAt (fun _ => 1) 1839 ^^^ blockAt (fun _ => 1) 1840) =
    2 ^ ((1116 + 1) * 202 + 9 + 1) := by decide +kernel
#print axioms block_blinks

/-- the block for the all-ones row passes the check, so it repeats every two steps from step 1839 on -/
theorem ones_ok : tower.blockOk (Rule.ofNat 3272) (fun _ => 1) = true := by decide +kernel

/-- if a sequence repeats every two steps from m on, neighbouring terms always differ in the same way -/
theorem alternates (A : Nat → Nat) (m : Nat) (h : ∀ j, A (m + j + 2) = A (m + j)) (j : Nat) : (A (m + j) ^^^ A (m + j + 1)) = (A m ^^^ A (m + 1)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [show m + (j + 1) = m + j + 1 by omega, show m + j + 1 + 1 = m + j + 2 by omega, h, Nat.xor_comm]; exact ih

theorem settled : tower.L = 1839 := rfl

/-- **It blinks forever**: at every later step the picture differs from the next one in exactly that cell. -/
theorem blinks_forever (j : Nat) :
    (blockAt (fun _ => 1) (1839 + j) ^^^ blockAt (fun _ => 1) (1839 + j + 1)) = 2 ^ ((1116 + 1) * 202 + 9 + 1) := by
  have p : ∀ j, blockAt (fun _ => 1) (tower.L + j + 2) = blockAt (fun _ => 1) (tower.L + j) := by
    intro j
    unfold blockAt
    exact tower.block_period (Rule.ofNat 3272) (fun _ => 1) (by decide) ones_ok j
  rw [settled] at p
  have q := alternates (blockAt fun _ => 1) 1839 p j
  rw [show (1839 + 1 : Nat) = 1840 from rfl] at q
  exact q.trans block_blinks
#print axioms blinks_forever

/-- On the all-ones input, the packed state of the lowest block is the
restriction of the global orbit in every column, at every time. -/
theorem lowest_block (i : Int) (t : Nat) (x y : Nat) (hx : x < 200) (hy : y < 1120) :
    iter (Rule.ofNat 3272).ca.step t (tower.plane (fun _ => true)) (200 * i + x) y =
      tower.b.cell (blockAt (fun _ => 1) t) x y := by
  have valid : tower.Valid (Rule.ofNat 3272) :=
    ⟨by decide, Shape.box_ok _ _ (by decide) (by decide), near, caps, blocks, later_blocks⟩
  rw [valid.assembly]
  have ex := (Int.ediv_emod_unique (a := 200 * i + (x : Int)) (r := x) (q := i)
    (show (0 : Int) < 200 by decide)).2 ⟨by omega, by omega, by omega⟩
  have ey : (y : Int) / 1120 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have em : (y : Int) % 1120 = y := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [whole, show (tower.b.W : Int) = 200 by rfl, show (tower.b.H : Int) = 1120 by rfl,
    ex.1, ex.2, ey, em]
  rfl

/-- In the actual plane cell (200 i + 9, 1116) changes at every step from 1839 on. -/
theorem plane_blinks (i : Int) (j : Nat) :
    iter (Rule.ofNat 3272).ca.step (1839 + j) (tower.plane (fun _ => true)) (200 * i + 9) 1116 ≠
    iter (Rule.ofNat 3272).ca.step (1839 + j + 1) (tower.plane (fun _ => true)) (200 * i + 9) 1116 := by
  have eq (t : Nat) :
      iter (Rule.ofNat 3272).ca.step t (tower.plane (fun _ => true)) (200 * i + 9) 1116 =
        (blockAt (fun _ => 1) t).testBit ((1116 + 1) * 202 + 9 + 1) :=
    lowest_block i t 9 1116 (by decide) (by decide)
  rw [eq, eq]
  have h := congrArg (fun n : Nat => n.testBit ((1116 + 1) * 202 + 9 + 1)) (blinks_forever j)
  simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true, eq_self] at h
  intro same
  simp [same] at h

#print axioms plane_blinks
end CA.R3272
