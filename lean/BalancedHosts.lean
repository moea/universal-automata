import TheoremA
import Universal.BlockSize
import Universal.TypicalLower
import Universal.BalancedPlane

/-! Costs of simulating one step of a labelled cross rule. The physical
rows give explicit bounds. Composition transfers the optimal order to
all finite-alphabet universal hosts with one shared family of hard tables. -/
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

/-- **Theorem 3.** Matching worst-case orders for the 26 hosts. One pair of dimensions
works for all tables at this alphabet size. A single table forces the
lower bounds on both dimensions even if translations are allowed. -/
theorem uniform_costs_for_thirteen_classes {q : Nat} (hq : 4 ≤ q) :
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
#print axioms uniform_costs_for_thirteen_classes
end CA.Balanced

namespace CA

/-- Number the target symbols without changing its neighbourhood or clock. -/
theorem IntrinsicallyUniversal.simulates_coded {S T : Type} {F : Automaton S}
    (h : IntrinsicallyUniversal F) (G : Automaton T) (code : Coded T) : Simulates F G := by
  let numbered : Automaton (Fin code.m) :=
    ⟨G.nbhd, fun v => code.enc (G.rule (fun i => code.dec (v i)))⟩
  apply (h code.m numbered).trans
  apply Sim.cellwise code.enc (fun s t e => by rw [← code.dec_enc s, e, code.dec_enc]) 1 (by decide)
  intro c
  funext x y
  simp only [iter, numbered, Automaton.step, code.dec_enc]

namespace Balanced
open BlockLower

/-- **Theorem 1.** One sequence of labelled cross rules is hard for every finite-alphabet
universal host. Only the constant depends on the host. The upper bounds
hold simultaneously without translation, the lower bounds even with drift. -/
theorem optimal_costs_in_universal_hosts :
    ∃ target : ∀ q, 4 ≤ q → Table q q,
      ∀ {S : Type} (F : Automaton S), Coded S → IntrinsicallyUniversal F →
        ∃ C : Nat, 0 < C ∧ ∀ (q : Nat) (hq : 4 ≤ q),
          let D := q^5 * q.log2
          (∃ (w : Int) (g : Nat),
            (∀ f : Table q q, Runs F.step (VN f).step w g) ∧
            w.toNat^2 ≤ C * D ∧ g^2 ≤ C * D) ∧
          (∀ (w : Int) (g : Nat) (dx dy : Int),
            RunsDrift F.step (VN (target q hq)).step w g dx dy →
            D ≤ C * w.toNat^2 ∧ D ≤ C * g^2) := by
  -- Choose the hard tables from 3824 before introducing F.
  have bounds (q : Nat) (hq : 4 ≤ q) := uniform_costs_for_thirteen_classes hq 3824 (by decide)
  let target := fun q hq => Classical.choose (bounds q hq).2
  refine ⟨target, ?_⟩
  intro S F code universal
  let binary : Coded Bool := ⟨2, fun v => if v then 1 else 0,
    fun i => i == 1, fun v => by cases v <;> rfl⟩
  obtain ⟨s, t, forward⟩ := universal.simulates_coded (Rule.ofNat 3824).ca binary
  obtain ⟨a, b, reverse⟩ := (thirteen_universal_classes 3824 (by decide)).1.simulates_coded F code
  let C := s.toNat^2 * ((13 * 640)^2 * 3528) + t^2 * ((42 * 1860)^2 * 3528)
    + 110 * a.toNat^2 + 110 * b^2 + 1
  refine ⟨C, Nat.succ_pos _, ?_⟩
  intro q hq
  constructor
  · obtain ⟨w, g, run, side, time⟩ := (bounds q hq).1
    have scale {x y k : Nat} (bound : y^2 ≤ k * (3528 * q^5 * q.log2))
        (fits : x^2 * (k * 3528) ≤ C) : (x * y)^2 ≤ C * (q^5 * q.log2) := by
      rw [Nat.mul_pow]
      apply Nat.le_trans (Nat.mul_le_mul_left _ bound)
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (q^5 * q.log2) fits
    refine ⟨s * w, t * g, fun f => forward.trans (run f), ?_, ?_⟩
    · have hs := forward.choose_spec.1
      have hw := (run (target q hq)).choose_spec.1
      rw [Int.toNat_mul (by omega) (by omega)]
      exact scale side (by unfold C; omega)
    · exact scale time (by unfold C; omega)
  · intro w g dx dy run
    have hard := Classical.choose_spec (bounds q hq).2
    obtain ⟨area, _, time⟩ := hard _ _ _ _ (runsDrift_comp reverse run)
    have ha := reverse.choose_spec.1
    have hw := run.choose_spec.1
    rw [Int.toNat_mul (by omega) (by omega), Nat.mul_pow, ← Nat.mul_assoc] at area
    rw [Nat.mul_pow, ← Nat.mul_assoc] at time
    exact ⟨Nat.le_trans area (Nat.mul_le_mul_right _ (by unfold C; omega)),
      Nat.le_trans time (Nat.mul_le_mul_right _ (by unfold C; omega))⟩

#print axioms optimal_costs_in_universal_hosts

/-- **Theorem 1A.** The high-density family is chosen before the host. Only the lower
bound constant depends on the host. For universal hosts the upper bounds
are those of optimal_costs_in_universal_hosts. -/
theorem typical_costs :
    ∃ good : (q : Nat) → Table q q → Prop,
      (∀ q, 1024 ≤ q → Typical.AtMost (fun f => ¬good q f) (4 * q^(q^5-1))) ∧
      ∀ {S : Type} (H : Automaton S), Coded S →
        ∃ C : Nat, 0 < C ∧ ∀ (q : Nat), 1024 ≤ q → ∀ f, good q f →
          ∀ (w : Int) (g : Nat) (dx dy : Int), RunsDrift H.step (VN f).step w g dx dy →
            q^5 * q.log2 < C * w.toNat^2 ∧ q^5 * q.log2 < C * g^2 := by
  -- The implementation identifier 3824 denotes Wolfram rule 3506.
  let B := (Rule.ofNat 3824).ca
  refine ⟨fun _ f => Typical.Hard B 1 f, fun _ hq =>
    Typical.binary_typical B hq (show ∀ p ∈ vonNeumann, p.1.natAbs ≤ 1 by decide), ?_⟩
  intro S H code
  obtain ⟨a, b, outer⟩ := (thirteen_universal_classes 3824 (by decide)).1.simulates_coded H code
  let C := 10 * a.toNat^2 + 10 * b^2 + 1
  refine ⟨C, by unfold C; omega, ?_⟩
  intro q _ f hard w g dx dy run
  obtain ⟨area, reach⟩ := hard _ _ _ _ (runsDrift_comp outer run)
  have ha := outer.choose_spec.1
  have hw := run.choose_spec.1
  have dist : (a*w).toNat ≤ b*g := by rw [Nat.one_mul] at reach; omega
  have time := Nat.lt_of_lt_of_le area
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left dist 2))
  rw [Int.toNat_mul (by omega) (by omega), Nat.mul_pow, ← Nat.mul_assoc] at area
  rw [Nat.mul_pow, ← Nat.mul_assoc] at time
  exact ⟨Nat.lt_of_lt_of_le area (Nat.mul_le_mul_right _ (by unfold C; omega)),
    Nat.lt_of_lt_of_le time (Nat.mul_le_mul_right _ (by unfold C; omega))⟩

#print axioms typical_costs
end Balanced
end CA
