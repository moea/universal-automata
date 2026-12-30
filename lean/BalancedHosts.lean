import TheoremA
import Universal.BlockSize
import Universal.BalancedPlane

/-! Physical costs for direct simulation of a labelled cross rule.
The dimensions are fixed by the host row and the alphabet size. Only
the block contents depend on the simulated table. -/
namespace CA.Balanced
open BlockLower

/-- Each numbered member of a row has the same side and delay. -/
theorem host_vn_exact (d : HostCost) (hd : d ∈ hostCosts) {q : Nat} (hq : 2 ≤ q)
    (f : Table q q) :
    ∀ r ∈ [d.rule, d.exchange],
      Runs (Rule.ofNat r).ca.step (VN f).step (13 * d.width * L q) (42 * d.ticks * L q) := by
  obtain ⟨exchange, base⟩ := rows_valid d hd
  have run := base.trans (planar_vn_exact hq f)
  have side : 2 * d.width * (13 * (h q : Int)) = 13 * d.width * L q := by
    rw [L, Int.natCast_mul]
    change _ = 13 * d.width * (2 * (h q : Int))
    ac_rfl
  have delay : d.ticks * (21 * (2 * L q)) = 42 * d.ticks * L q := by
    rw [show 42 = 21 * 2 by decide]
    ac_rfl
  rw [side, delay] at run
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact run
  · rw [← exchange]
    exact run.exch

private theorem max_costs :
    ∀ d ∈ hostCosts, 0 ≤ d.width ∧ d.width.toNat ≤ 640 ∧ d.ticks ≤ 1860 := by decide

/-- For each of the 26 numbered hosts, a single side and delay work for
every q-state table. The two uniform factors use the largest physical
width and running time in the cost table. -/
theorem host_vn_bounds {q : Nat} (hq : 2 ≤ q) :
    ∀ r ∈ hostCosts.flatMap (fun d => [d.rule, d.exchange]),
      ∃ (w : Int) (g : Nat),
        (∀ f : Table q q, Runs (Rule.ofNat r).ca.step (VN f).step w g) ∧
        w.toNat^2 ≤ (13 * 640)^2 * (2352 * q^5 * (q.log2 + 1)) ∧
        g^2 ≤ (42 * 1860)^2 * (2352 * q^5 * (q.log2 + 1)) := by
  intro r hr
  obtain ⟨d, hd, member⟩ := List.mem_flatMap.mp hr
  obtain ⟨pos, width, ticks⟩ := max_costs d hd
  refine ⟨13 * d.width * L q, 42 * d.ticks * L q, fun f => host_vn_exact d hd hq f r member, ?_, ?_⟩
  · rw [Int.toNat_mul (by omega) (by omega), Int.toNat_mul (by decide) pos,
      Int.toNat_natCast, Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left 13 width) 2) (side_bound hq)
  · rw [Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left 42 ticks) 2) (side_bound hq)

/-- Matching worst-case orders for the 26 hosts. One pair of dimensions
works for all tables at this alphabet size. A single table forces the
lower bounds on both dimensions even if translations are allowed. -/
theorem host_vn_optimal {q : Nat} (hq : 4 ≤ q) :
    ∀ r ∈ hostCosts.flatMap (fun d => [d.rule, d.exchange]),
      let F := (Rule.ofNat r).ca
      (∃ (w : Int) (g : Nat),
        (∀ f : Table q q, Runs F.step (VN f).step w g) ∧
        w.toNat^2 ≤ (13 * 640)^2 * (3528 * q^5 * q.log2) ∧
        g^2 ≤ (42 * 1860)^2 * (3528 * q^5 * q.log2)) ∧
      (∃ f : Table q q, ∀ (w : Int) (g : Nat) (dx dy : Int),
        RunsDrift F.step (VN f).step w g dx dy →
        q^5 * q.log2 ≤ 110 * w.toNat^2 ∧
        w + ↑dx.natAbs ≤ (g : Int) ∧
        q^5 * q.log2 ≤ 110 * g^2) := by
  intro r hr
  obtain ⟨w, g, run, side, delay⟩ := host_vn_bounds (by omega : 2 ≤ q) r hr
  constructor
  · have bits : 2 ≤ q.log2 := by
      apply Nat.le_of_not_lt
      rw [Nat.log2_lt (by omega)]
      exact Nat.not_lt_of_ge hq
    have trim : 2352 * q^5 * (q.log2 + 1) ≤ 3528 * q^5 * q.log2 := by
      rw [Nat.mul_comm 2352, Nat.mul_assoc, Nat.mul_comm 3528, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    exact ⟨w, g, run, Nat.le_trans side (Nat.mul_le_mul_left _ trim),
      Nat.le_trans delay (Nat.mul_le_mul_left _ trim)⟩
  · obtain ⟨f, hard⟩ := hard_target_drift_sharp_explicit (Rule.ofNat r).ca hq
      (fun f => ⟨w, g, 0, 0, runsDrift_zero.mpr (run f)⟩)
    refine ⟨f, fun b t dx dy sim => ?_⟩
    obtain ⟨area, speed⟩ := hard b t dx dy sim
    have lower := quintic_area_bound hq area
    have reach := speed 1 (show ∀ p ∈ vonNeumann, p.1.natAbs ≤ 1 by decide)
    rw [Nat.one_mul] at reach
    exact ⟨lower, reach, Nat.le_trans lower
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))⟩

#print axioms host_vn_exact
#print axioms host_vn_bounds
#print axioms host_vn_optimal
end CA.Balanced
