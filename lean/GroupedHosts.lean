/-
Grouped targets. A fixed conveyor automaton simulates a grouping of every labelled cross
rule with a logarithmic number of cells per target cell (Universal/Conveyor,
ConveyorTable). A sequence of labelled cross rules keeps the quintic block area and the
square root of it as a lower bound on the delay under every rectangular grouping
(Universal/Readout, ReadoutFamily, SlowdownLower, GroupedLower).
-/
import BalancedHosts
import Universal.ConveyorTable
import Universal.GroupedLower

namespace CA.Grouped
open BlockLower TargetGrouping

/-- Every universal host simulates the conveyor automaton at one fixed cost `(s, t)`, and
with it the grouping of every labelled `q`-state cross rule into rectangles of `k m` by
`m` cells, whenever `q ≤ 2^k` and `q^5 (3k + 2) < k m`. The block has side `s k m`:
`s^2 k` host cells for each target cell. -/
theorem conveyor_in_universal_hosts {S : Type} (F : Automaton S)
    (univ : IntrinsicallyUniversal F) :
    ∃ (s : Int) (t : Nat), 0 < s ∧ 0 < t ∧
      ∀ {q k m : Nat} (hk : 0 < k) (hm : 0 < m), q ≤ 2 ^ k → q ^ 5 * (3 * k + 2) + 1 ≤ k * m →
        ∀ f : Table q q, Runs F.step (grouped (Nat.mul_pos hk hm) hm (VN f).step)
          (s * ((k * m : Nat) : Int)) (t * (3 * (k * m))) := by
  obtain ⟨s, t, host⟩ := univ.simulates_coded Conveyor.conv Conveyor.cellCode
  refine ⟨s, t, host.choose_spec.1, host.choose_spec.2.1, ?_⟩
  intro q k m hk hm hq room f
  exact host.trans (Conveyor.conveyor_runs hk hm hq room f)

/-- **Cells for each target cell.** In a universal host over a finite alphabet, the number of host cells
for each target cell is of order `log q` once the target may be grouped: some rectangular
grouping of every labelled `q`-state cross rule is simulated with at most `C log q` host
cells per target cell, and no grouping of any `q`-state automaton with fewer than
`log q / C`. The lower bound allows any delay and drift. -/
theorem grouped_cells_logarithmic {S : Type} (F : Automaton S) (code : Coded S)
    (univ : IntrinsicallyUniversal F) :
    ∃ C : Nat, 0 < C ∧
      (∀ q, 2 ≤ q → ∀ f : Table q q,
        ∃ (nx ny : Nat) (hx : 0 < nx) (hy : 0 < ny) (W : Int) (T : Nat),
          Runs F.step (grouped hx hy (VN f).step) W T ∧
          W.toNat ^ 2 ≤ C * q.log2 * (nx * ny)) ∧
      (∀ (q : Nat) {nx ny : Nat} (hx : 0 < nx) (hy : 0 < ny)
        (f : Config (Fin q) → Config (Fin q)) (W : Int) (T : Nat) (dx dy : Int),
        RunsDrift F.step (grouped hx hy f) W T dx dy →
          q.log2 * (nx * ny) ≤ C * W.toNat ^ 2) := by
  obtain ⟨s, t, hs, ht, run⟩ := conveyor_in_universal_hosts F univ
  refine ⟨2 * s.toNat ^ 2 + code.m.log2 + 1, by omega, ?_, ?_⟩
  · intro q hq f
    generalize hk' : q.log2 + 1 = k
    generalize hm' : q ^ 5 * (3 * k + 2) + 1 = m
    have hk : 0 < k := by omega
    have hm : 0 < m := by omega
    have room : q ^ 5 * (3 * k + 2) + 1 ≤ k * m := by
      rw [hm']
      exact Nat.le_mul_of_pos_left m hk
    have fits : q ≤ 2 ^ k := by
      rw [← hk']
      exact Nat.le_of_lt Nat.lt_log2_self
    refine ⟨k * m, m, Nat.mul_pos hk hm, hm, _, _, run hk hm fits room f, ?_⟩
    have bits : 1 ≤ q.log2 := by
      apply Nat.le_of_not_lt
      rw [Nat.log2_lt (by omega)]
      omega
    have kle : k ≤ 2 * q.log2 := by omega
    rw [Int.toNat_mul (by omega) (by omega), Int.toNat_natCast, Nat.mul_pow]
    calc
      s.toNat ^ 2 * (k * m) ^ 2 = s.toNat ^ 2 * k * (k * m * m) := by
        rw [Nat.pow_two (k * m)]
        ac_rfl
      _ ≤ s.toNat ^ 2 * (2 * q.log2) * (k * m * m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ kle)
      _ = 2 * s.toNat ^ 2 * q.log2 * (k * m * m) := by ac_rfl
      _ ≤ (2 * s.toNat ^ 2 + code.m.log2 + 1) * q.log2 * (k * m * m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · intro q nx ny hx hy f W T dx dy sim
    have area := grouped_area_lower code hx hy sim
    by_cases q0 : q = 0
    · subst q0
      simp [Nat.log2_zero]
    have le : q.log2 * (ny * nx) ≤ (code.m.log2 + 1) * (W.toNat * W.toNat) := by
      apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
      calc
        2 ^ (q.log2 * (ny * nx)) = (2 ^ q.log2) ^ (ny * nx) := Nat.pow_mul ..
        _ ≤ q ^ (ny * nx) := Nat.pow_le_pow_left (Nat.log2_self_le q0) _
        _ ≤ code.m ^ (W.toNat * W.toNat) := area
        _ ≤ (2 ^ (code.m.log2 + 1)) ^ (W.toNat * W.toNat) :=
          Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _
        _ = 2 ^ ((code.m.log2 + 1) * (W.toNat * W.toNat)) := (Nat.pow_mul ..).symm
    rw [Nat.mul_comm nx ny, Nat.pow_two W.toNat]
    exact Nat.le_trans le (Nat.mul_le_mul_right _
      (show code.m.log2 + 1 ≤ 2 * s.toNat ^ 2 + code.m.log2 + 1 by omega))

/-- **Block and delay survive grouping.** One sequence of labelled cross rules, chosen before
the host, has the following property in every host over a finite alphabet, up to one
constant `C` that depends on the host only. In every exact simulation of every rectangular
grouping, with any delay and any translation, a block has at least `q^5 log q / C` cells.
The square of the delay is at least as large, even if one round of `T` host steps
carries out `n ≥ 1` steps of the grouping. -/
theorem costs_survive_grouping :
    ∃ target : ∀ q, Table q q,
      ∀ {S : Type} (F : Automaton S), Coded S →
        ∃ C : Nat, 0 < C ∧ ∀ (q : Nat) {nx ny : Nat} (hx : 0 < nx) (hy : 0 < ny)
          (W : Int) (T : Nat) (dx dy : Int),
          (RunsDrift F.step (grouped hx hy (VN (target q)).step) W T dx dy →
            q ^ 5 * q.log2 ≤ C * W.toNat ^ 2) ∧
          (∀ n, 0 < n → RunsDrift F.step (iter (grouped hx hy (VN (target q)).step) n) W T dx dy →
            q ^ 5 * q.log2 ≤ C * T ^ 2) := by
  -- The implementation identifier 3824 denotes Wolfram rule 3506.
  have bounds (q : Nat) := GroupedLower.hard_costs (Rule.ofNat 3824).ca
    (by intro p hp; simp only [Rule.ca, vonNeumann] at hp; revert p; decide) q
  refine ⟨fun q => Classical.choose (bounds q), ?_⟩
  intro S F code
  obtain ⟨a, b, outer⟩ := (thirteen_universal_classes 3824 (by decide)).1.simulates_coded F code
  refine ⟨6588344 * a.toNat ^ 2 + 103665576 * b ^ 2 + 1, Nat.succ_pos _, ?_⟩
  intro q nx ny hx hy W T dx dy
  have hard := Classical.choose_spec (bounds q) hx hy (a * W) (b * T) (a * dx) (a * dy)
  refine ⟨fun run => ?_, fun n hn run => ?_⟩
  · have h := hard.1 (runsDrift_comp outer run)
    have ha := outer.choose_spec.1
    have hw := run.choose_spec.1
    rw [Int.toNat_mul (by omega) (by omega), Nat.mul_pow, ← Nat.mul_assoc] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))
  · have h := hard.2 n hn (runsDrift_comp outer run)
    rw [Nat.mul_pow, ← Nat.mul_assoc] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))

/-- **Group size.** For the same targets, a simulation of a grouping that spends at most
`A` host cells for each target cell has groups of at least `q^5 log q / (C A)` cells. -/
theorem group_size_lower :
    ∃ target : ∀ q, Table q q,
      ∀ {S : Type} (F : Automaton S), Coded S →
        ∃ C : Nat, 0 < C ∧ ∀ (q : Nat) {nx ny : Nat} (hx : 0 < nx) (hy : 0 < ny)
          (W : Int) (T : Nat) (dx dy : Int) (A : Nat),
          RunsDrift F.step (grouped hx hy (VN (target q)).step) W T dx dy →
            W.toNat ^ 2 ≤ A * (nx * ny) → q ^ 5 * q.log2 ≤ C * A * (nx * ny) := by
  obtain ⟨target, h⟩ := costs_survive_grouping
  refine ⟨target, fun F code => ?_⟩
  obtain ⟨C, pos, lower⟩ := h F code
  refine ⟨C, pos, fun q nx ny hx hy W T dx dy A run cheap => ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans ((lower q hx hy W T dx dy).1 run) (Nat.mul_le_mul_left _ cheap)

#print axioms conveyor_in_universal_hosts
#print axioms grouped_cells_logarithmic
#print axioms costs_survive_grouping
#print axioms group_size_lower
end CA.Grouped
