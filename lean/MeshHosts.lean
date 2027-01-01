/-
Grouped targets with bounded delay. The conveyor automaton of `GroupedHosts` spends a
logarithmic number of cells on each target cell, but its delay is of order `q^5 (log q)^2`
and its groups have order `q^10 (log q)^3` cells. The mesh automaton (Universal/MeshCell to
Universal/MeshCost) looks up a whole group at once, by sorting queries and table entries on
a mesh. It keeps the logarithmic number of cells, and its block side and delay have order
`q^(5/2) (log q)^(1/2)`, as for a single target cell.
-/
import GroupedHosts
import Universal.MeshCost

namespace CA.Grouped
open BlockLower TargetGrouping

/-- **Grouping with bounded delay.** For every universal host there is one constant `C` such that
every labelled `q`-state cross rule has a grouping with an exact simulation in which, at the
same time, a block has at most `C log q` host cells for each target cell, at most
`C q^5 log q` host cells in all, and the square of the delay is at most `C q^5 log q`. The
group has at most `C q^5` cells. -/
theorem grouped_costs {S : Type} (F : Automaton S) (univ : IntrinsicallyUniversal F) :
    ∃ C : Nat, 0 < C ∧ ∀ q, 2 ≤ q → ∀ f : Table q q,
      ∃ (nx ny : Nat) (hx : 0 < nx) (hy : 0 < ny) (W : Int) (T : Nat),
        Runs F.step (grouped hx hy (VN f).step) W T ∧
        W.toNat ^ 2 ≤ C * q.log2 * (nx * ny) ∧
        W.toNat ^ 2 ≤ C * (q ^ 5 * q.log2) ∧
        T ^ 2 ≤ C * (q ^ 5 * q.log2) ∧
        nx * ny ≤ C * q ^ 5 := by
  obtain ⟨s, t, host⟩ := univ.simulates_coded (Mesh.mesh 120) (Mesh.cellCode 120)
  have hs : 0 < s := host.choose_spec.1
  refine ⟨s.toNat ^ 2 * 512 + s.toNat ^ 2 * 2 ^ 37 + t ^ 2 * (121 ^ 2 * 2 ^ 37) + 2 ^ 37, by omega, ?_⟩
  intro q hq f
  obtain ⟨nx, ny, hx, hy, W, run, cell, whole, group⟩ := Mesh.mesh_costs hq f
  refine ⟨nx, ny, hx, hy, _, _, host.trans run, ?_, ?_, ?_, ?_⟩
  · rw [Int.toNat_mul (by omega) (by omega), Int.toNat_natCast, Nat.mul_pow]
    have h := Nat.mul_le_mul_left (s.toNat ^ 2) cell
    have e : s.toNat ^ 2 * (512 * q.log2 * (nx * ny)) = s.toNat ^ 2 * 512 * q.log2 * (nx * ny) := by ac_rfl
    rw [e] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  · rw [Int.toNat_mul (by omega) (by omega), Int.toNat_natCast, Nat.mul_pow]
    have h := Nat.mul_le_mul_left (s.toNat ^ 2) whole
    rw [← Nat.mul_assoc] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))
  · rw [Nat.mul_pow, Nat.mul_pow]
    have h := Nat.mul_le_mul_left (t ^ 2 * 121 ^ 2) whole
    have e : t ^ 2 * 121 ^ 2 * (2 ^ 37 * (q ^ 5 * q.log2)) = t ^ 2 * (121 ^ 2 * 2 ^ 37) * (q ^ 5 * q.log2) := by ac_rfl
    rw [e, Nat.mul_assoc] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))
  · exact Nat.le_trans group (Nat.mul_le_mul_right _ (by omega))

/-- **All costs are optimal together.** One sequence of labelled cross rules, chosen before the
host, has the following property in every universal host over a finite alphabet, up to one
constant `C` that depends on the host only. Some grouping of the rule is simulated within the
bounds of `grouped_costs`. In every exact simulation of every rectangular grouping, with any
delay and drift, a block has at least `log q / C` host cells for each target cell and at
least `q^5 log q / C` host cells in all, the square of the delay is at least `q^5 log q / C`,
and a simulation with at most `A log q` host cells for each target cell has groups of at
least `q^5 / (C A)` cells. The bound on the delay also holds if one round carries out several
steps of the grouping. -/
theorem grouped_costs_optimal :
    ∃ target : ∀ q, Table q q,
      ∀ {S : Type} (F : Automaton S), Coded S → IntrinsicallyUniversal F →
        ∃ C : Nat, 0 < C ∧ ∀ q, 2 ≤ q →
          (∃ (nx ny : Nat) (hx : 0 < nx) (hy : 0 < ny) (W : Int) (T : Nat),
            Runs F.step (grouped hx hy (VN (target q)).step) W T ∧
            W.toNat ^ 2 ≤ C * q.log2 * (nx * ny) ∧
            W.toNat ^ 2 ≤ C * (q ^ 5 * q.log2) ∧
            T ^ 2 ≤ C * (q ^ 5 * q.log2) ∧
            nx * ny ≤ C * q ^ 5) ∧
          (∀ {nx ny : Nat} (hx : 0 < nx) (hy : 0 < ny) (W : Int) (T : Nat) (dx dy : Int),
            RunsDrift F.step (grouped hx hy (VN (target q)).step) W T dx dy →
              q.log2 * (nx * ny) ≤ C * W.toNat ^ 2 ∧
              q ^ 5 * q.log2 ≤ C * W.toNat ^ 2 ∧
              q ^ 5 * q.log2 ≤ C * T ^ 2 ∧
              ∀ A : Nat, W.toNat ^ 2 ≤ A * q.log2 * (nx * ny) → q ^ 5 ≤ C * A * (nx * ny)) ∧
          (∀ {nx ny : Nat} (hx : 0 < nx) (hy : 0 < ny) (W : Int) (T n : Nat) (dx dy : Int), 0 < n →
            RunsDrift F.step (iter (grouped hx hy (VN (target q)).step) n) W T dx dy →
              q ^ 5 * q.log2 ≤ C * T ^ 2) := by
  obtain ⟨target, survives⟩ := costs_survive_grouping
  refine ⟨target, fun F code univ => ?_⟩
  obtain ⟨C1, pos1, upper⟩ := grouped_costs F univ
  obtain ⟨C2, _, _, cells⟩ := grouped_cells_logarithmic F code univ
  obtain ⟨C3, _, lower⟩ := survives F code
  refine ⟨C1 + C2 + C3, by omega, fun q hq => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨nx, ny, hx, hy, W, T, run, h1, h2, h3, h4⟩ := upper q hq (target q)
    exact ⟨nx, ny, hx, hy, W, T, run,
      Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))),
      Nat.le_trans h2 (Nat.mul_le_mul_right _ (by omega)),
      Nat.le_trans h3 (Nat.mul_le_mul_right _ (by omega)),
      Nat.le_trans h4 (Nat.mul_le_mul_right _ (by omega))⟩
  · intro nx ny hx hy W T dx dy run
    have low := (lower q hx hy W T dx dy).1 run
    have slow := (lower q hx hy W T dx dy).2 1 (by decide) run
    refine ⟨Nat.le_trans (cells q hx hy _ W T dx dy run) (Nat.mul_le_mul_right _ (by omega)),
      Nat.le_trans low (Nat.mul_le_mul_right _ (by omega)),
      Nat.le_trans slow (Nat.mul_le_mul_right _ (by omega)), fun A cheap => ?_⟩
    have bits : 0 < q.log2 := by
      apply Nat.lt_of_not_le
      intro h
      have := (Nat.log2_lt (n := q) (k := 1) (by omega)).mp (by omega)
      omega
    have h := Nat.le_trans low (Nat.mul_le_mul_left C3 cheap)
    have e : C3 * (A * q.log2 * (nx * ny)) = C3 * A * (nx * ny) * q.log2 := by ac_rfl
    rw [e] at h
    exact Nat.le_trans (Nat.le_of_mul_le_mul_right h bits)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  · intro nx ny hx hy W T n dx dy hn run
    exact Nat.le_trans ((lower q hx hy W T dx dy).2 n hn run) (Nat.mul_le_mul_right _ (by omega))

#print axioms grouped_costs
#print axioms grouped_costs_optimal
end CA.Grouped
