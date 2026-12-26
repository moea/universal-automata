/-
Section 9 of the paper: in rule 3272 the end caps settle, but with the starting row of all ones one cell in each of the lowest blocks keeps blinking.
(These checks were contributed by a reviewer.)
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
end CA.R3272
