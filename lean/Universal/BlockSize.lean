import Universal.BlockLower

/-! Explicit area bounds for exact simulation of one step of a labelled cross rule. -/
namespace CA.BlockLower

/-- Convert a table count to bits, retaining the exact logarithmic cost
of the choice of side b. The parameter r counts the bits in the blocks. -/
theorem count_bits {q k b r : Nat} (hq : q ≠ 0) (count : q^k ≤ b * 2^r) :
    k * q.log2 ≤ r + b.log2 := by
  apply Nat.le_of_lt_succ
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^(k * q.log2) = (2^q.log2)^k := by rw [Nat.mul_comm, Nat.pow_mul]
    _ ≤ q^k := Nat.pow_le_pow_left (Nat.log2_self_le hq) _
    _ ≤ b * 2^r := count
    _ < 2^(b.log2+1) * 2^r := Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by decide))
    _ = 2^(r+b.log2+1) := by rw [← Nat.pow_add, Nat.add_comm _ r, Nat.add_assoc]

/-- The side takes at most one additional block to specify. The two-block
count therefore gives a quintic area bound, with an integer logarithm. -/
theorem area_bound_sharp {q b : Nat} (hq : 4 ≤ q)
    (count : q^((q-2)^5 - q) ≤ b * 2^(2*b^2)) :
    ((q-2)^5 - q) * q.log2 ≤ 3*b^2 := by
  have := count_bits (by omega) count
  have := Nat.log2_le_self b
  have := Nat.le_self_pow (by decide : 2 ≠ 0) b
  omega

/-- Remove the subtractions to obtain a uniform constant for all q ≥ 4. -/
theorem quintic_area_bound {q b : Nat} (hq : 4 ≤ q)
    (area : ((q-2)^5 - q) * q.log2 ≤ 3*b^2) :
    q^5 * q.log2 ≤ 110*b^2 := by
  have room : 3*q^5 ≤ 110*((q-2)^5 - q) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hq
    grind
  have h := Nat.mul_le_mul_right q.log2 room
  rw [Nat.mul_assoc, Nat.mul_assoc 110] at h
  omega

/-- One target forces both the quintic area bound and the horizontal
propagation bound in every simulation, with unrestricted delay. -/
theorem hard_target_sharp_explicit (F : Automaton Bool) {q : Nat} (hq : 4 ≤ q)
    (all : ∀ f : Table q q, Simulates F (VN f)) :
    ∃ f : Table q q, ∀ (w : Int) (g : Nat), Runs F.step (VN f).step w g →
      ((q-2)^5 - q) * q.log2 ≤ 3*w.toNat^2 ∧
      ∀ R : Nat, (∀ p ∈ F.nbhd, p.1.natAbs ≤ R) → w ≤ ↑(R*g) := by
  obtain ⟨f,b,_,_,count,lower⟩ := hard_target_sharp F hq all
  refine ⟨f,fun w g run => ?_⟩
  obtain ⟨side,speed⟩ := lower w g run
  exact ⟨Nat.le_trans (area_bound_sharp hq count)
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2)), speed⟩

/-- Even with unrestricted per-round drift, the same target forces
both a large area and horizontal reach covering the side plus drift. -/
theorem hard_target_drift_sharp_explicit (F : Automaton Bool) {q : Nat} (hq : 4 ≤ q)
    (all : ∀ f : Table q q, ∃ w g dx dy, RunsDrift F.step (VN f).step w g dx dy) :
    ∃ f : Table q q, ∀ (w : Int) (g : Nat) (dx dy : Int),
      RunsDrift F.step (VN f).step w g dx dy →
      ((q-2)^5 - q) * q.log2 ≤ 3*w.toNat^2 ∧
      ∀ R : Nat, (∀ p ∈ F.nbhd, p.1.natAbs ≤ R) → w + ↑dx.natAbs ≤ ↑(R*g) := by
  obtain ⟨f,b,_,_,_,_,count,lower⟩ := hard_target_drift_sharp F hq all
  refine ⟨f,fun w g dx dy run => ?_⟩
  obtain ⟨side,speed⟩ := lower w g dx dy run
  exact ⟨Nat.le_trans (area_bound_sharp hq count)
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2)), speed⟩

#print axioms count_bits
#print axioms area_bound_sharp
#print axioms quintic_area_bound
#print axioms hard_target_sharp_explicit
#print axioms hard_target_drift_sharp_explicit

/-! Earlier estimates charging one block per symbol. -/

/-- A table count forces an area of at least (q−4)⁴ times the integer
binary logarithm of the alphabet size. -/
theorem area_bound {q b : Nat} (hq : 4 ≤ q)
    (count : q^((q-2)^5 - 32) ≤ b * 2^(q*b^2)) :
    (q-4)^4 * q.log2 ≤ b^2 := by
  have room : (q+1)*(q-4)^4 ≤ (q-2)^5 - 32 := by
    apply Nat.le_sub_of_add_le
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hq
    grind
  have h := count_bits (by omega) count
  have smaller := Nat.mul_le_mul_right q.log2 room
  have side := Nat.le_trans (Nat.log2_le_self b) (Nat.le_self_pow (by decide : 2 ≠ 0) b)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
  rw [← Nat.mul_assoc, Nat.succ_mul q (b^2), Nat.succ_eq_add_one]
  omega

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
