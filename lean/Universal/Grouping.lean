import Universal.Street

/-! Coordinates for grouping a street plane into two-by-two cells.
Division is Euclidean throughout, including to the left and above the origin. -/
namespace CA

def odd' (x : Int) : Bool := x % 2 == 1

theorem odd_succ (x : Int) : odd' (x + 1) = !odd' x := by
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with a | a
  · simp [odd', a]; omega
  · simp [odd', a]; omega

theorem join_parity (x : Int) : 2 * (x / 2) + (if odd' x then 1 else 0) = x := by
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with a | a <;> simp [odd', a] <;> omega

/-- A tile of side W is the even or odd half of a cell of side 2W. -/
theorem half_split (x W : Int) (hW : 0 < W) :
    odd' (x / W) = odd' (x % (2 * W) / W) ∧
    x % W = x % (2 * W) % W ∧
    x / W = 2 * (x / (2 * W)) + (if odd' (x % (2 * W) / W) then 1 else 0) := by
  rw [Int.mul_comm 2 W, emod_ediv_block x W 2 hW (by decide),
    emod_block, ediv_block x W 2 hW (by decide)]
  have e : odd' (x / W % 2) = odd' (x / W) := by simp [odd']
  rw [e, join_parity]
  exact ⟨rfl,rfl,rfl⟩

/-- The same split starting from cell x and the parity of one of its tiles. -/
theorem quad_split (W x : Int) (hW : 0 < W) (a : Bool) :
    let u := 2*x + if a then 1 else 0
    let v := 2*(x%W) + if a then 1 else 0
    odd' (u/W) = odd' (v/W) ∧ u%W = v%W ∧
    u/W = 2*(x/W) + (if odd' (v/W) then 1 else 0) := by
  have h := half_split (2*x + if a then 1 else 0) W hW
  obtain ⟨d,m⟩ := quad_coord W x hW a
  rw [d, m] at h
  exact h

end CA
