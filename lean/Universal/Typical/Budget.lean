import Universal.BlockLower

/-! The record stores a side, seven binary blocks, a sequence of five-letter
words and two subsets of the q^5 possible words. Compare tenth powers
throughout, so that the bit budget needs only integer arithmetic. -/
namespace CA.Typical

theorem budget {q : Nat} (hq : 1024 ≤ q) :
    ∃ b : Nat, (∀ w : Nat, 10*w^2 ≤ q^5*q.log2 → w ≤ b) ∧
      (b * 2^(7*b^2)) * (q^(5*(q^2/4)) * (2^(q^5) * 2^(q^5))) ≤ q^(q^5-1) := by
  let b := Nat.sqrt (q^5*q.log2/10)
  have small : 10*b^2 ≤ q^5*q.log2 := by
    have sq : b*b ≤ q^5*q.log2/10 := Nat.sqrt_le _
    rw [Nat.pow_two]
    omega
  refine ⟨b, ?_, ?_⟩
  · intro w hw
    have top : q^5*q.log2/10 < (b+1)*(b+1) := Nat.lt_succ_sqrt _
    rw [Nat.pow_two] at hw
    apply Nat.le_of_not_gt
    intro larger
    have le : b+1 ≤ w := by omega
    have := Nat.mul_le_mul le le
    omega
  have side : b ≤ q^3 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← Nat.pow_mul]
    exact Nat.le_trans (show b^2 ≤ q^5*q.log2 by omega)
      (Nat.mul_le_mul_left (q^5) (Nat.log2_le_self q))
  have images : (2^(7*b^2))^10 ≤ q^(7*q^5) := by
    calc
      (2^(7*b^2))^10 = 2^(7*(10*b^2)) := by
        rw [← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm (b^2)]
      _ ≤ 2^(7*(q^5*q.log2)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ small)
      _ = (2^q.log2)^(7*q^5) := by rw [← Nat.mul_assoc, Nat.mul_comm, Nat.pow_mul]
      _ ≤ q^(7*q^5) := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  have tags : (2^(q^5))^10 ≤ q^(q^5) := by
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (show 2^10 ≤ q from hq) _
  apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
  simp only [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left side 10) images)
    (Nat.mul_le_mul (Nat.le_refl _) (Nat.mul_le_mul tags tags)))
  simp only [← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have scale : 1024*q^2 ≤ q^5 := by
    rw [show q^5 = q^3*q^2 from Nat.pow_add q 3 2]
    exact Nat.mul_le_mul_right _ (Nat.le_trans hq (Nat.le_pow (by decide)))
  have := Nat.le_pow (a := q) (by decide : 0 < 2)
  omega

end CA.Typical
