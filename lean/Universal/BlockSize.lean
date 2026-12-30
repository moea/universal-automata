import Universal.BlockLower

/-! An explicit block area bound for exact simulation. Charging one extra
block for the choice of side preserves the leading constant. -/
namespace CA.BlockLower

/-- A table count forces an area of at least (q−4)⁴ times the integer
binary logarithm of the alphabet size. -/
theorem area_bound {q b : Nat} (hq : 4 ≤ q)
    (count : q^((q-2)^5 - 32) ≤ b * 2^(q*b^2)) :
    (q-4)^4 * q.log2 ≤ b^2 := by
  have room : (q+1)*(q-4)^4 ≤ (q-2)^5 - 32 := by
    apply Nat.le_sub_of_add_le
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hq
    grind
  have side : b ≤ 2^(b^2) :=
    Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) b) (Nat.le_of_lt Nat.lt_two_pow_self)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^((q+1)*((q-4)^4 * q.log2)) = (2^q.log2)^((q+1)*(q-4)^4) := by
      rw [← Nat.mul_assoc, Nat.mul_comm _ q.log2, Nat.pow_mul]
    _ ≤ q^((q+1)*(q-4)^4) := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
    _ ≤ q^((q-2)^5 - 32) := Nat.pow_le_pow_right (by omega) room
    _ ≤ b * 2^(q*b^2) := count
    _ ≤ 2^(b^2) * 2^(q*b^2) := Nat.mul_le_mul_right _ side
    _ = 2^((q+1)*b^2) := by rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm]

/-- The same labelled cross rule forces both the area and the propagation
bound in every exact one-step simulation, with unrestricted delay. -/
theorem hard_target_explicit (F : Automaton Bool) {q : Nat} (hq : 4 ≤ q)
    (all : ∀ f : Table q q, Simulates F (VN f)) :
    ∃ f : Table q q, ∀ (w : Int) (g : Nat), Runs F.step (VN f).step w g →
      (q-4)^4 * q.log2 ≤ w.toNat^2 ∧
      ∀ R : Nat, (∀ p ∈ F.nbhd, p.1.natAbs ≤ R) → w ≤ ↑(R*g) := by
  obtain ⟨f,b,_,_,count,lower⟩ := hard_target F hq all
  refine ⟨f,fun w g run => ?_⟩
  obtain ⟨side,speed⟩ := lower w g run
  exact ⟨Nat.le_trans (area_bound hq count) (Nat.pow_le_pow_left (by omega) 2), speed⟩

/-- With a fixed translation per round, horizontal drift increases
the required reach by its absolute value. -/
theorem hard_target_drift_explicit (F : Automaton Bool) {q : Nat} (hq : 4 ≤ q)
    (all : ∀ f : Table q q, ∃ w g dx dy, RunsDrift F.step (VN f).step w g dx dy) :
    ∃ f : Table q q, ∀ (w : Int) (g : Nat) (dx dy : Int),
      RunsDrift F.step (VN f).step w g dx dy →
      (q-4)^4 * q.log2 ≤ w.toNat^2 ∧
      ∀ R : Nat, (∀ p ∈ F.nbhd, p.1.natAbs ≤ R) → w + ↑dx.natAbs ≤ ↑(R*g) := by
  obtain ⟨f,b,_,_,_,_,count,lower⟩ := hard_target_drift F hq all
  refine ⟨f,fun w g dx dy run => ?_⟩
  obtain ⟨side,speed⟩ := lower w g dx dy run
  exact ⟨Nat.le_trans (area_bound hq count) (Nat.pow_le_pow_left (by omega) 2), speed⟩

#print axioms area_bound
#print axioms hard_target_explicit
#print axioms hard_target_drift_explicit
end CA.BlockLower
