import TheoremA
import Universal.Compact

/-! Physical costs of the compact cubic layout in Section 6.2. -/
namespace CA.Compact

/-- Side in operations, twelve shorter than the original cubic layout. -/
def L (q : Nat) := 16 * q + 8 * q^3 - 8

theorem dimensions (q : Nat) : 2 * half q = L q ∧ period q = 2 * L q := by
  simp only [half, period, L, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  omega

/-- The same side and time work for all tables, on both members of
every row of the host table. The block encoding depends on the table. -/
theorem host_vn_exact (d : HostCost) (hd : d ∈ hostCosts) {q : Nat} (hq : 2 ≤ q)
    (f : Fin q → Fin q → Fin q → Fin q → Fin q → Fin q) :
    ∀ r ∈ [d.rule, d.exchange],
      Runs (Rule.ofNat r).ca.step (VN f).step (13 * d.width * L q) (42 * d.ticks * L q) := by
  obtain ⟨exchange, base⟩ := rows_valid d hd
  have run := base.trans (planar_vn_exact hq f)
  have side : 2 * d.width * (13 * (half q : Int)) = 13 * d.width * L q := by
    rw [← (dimensions q).1, Int.natCast_mul]
    change _ = 13 * d.width * (2 * (half q : Int))
    ac_rfl
  have delay : d.ticks * (21 * period q) = 42 * d.ticks * L q := by
    rw [(dimensions q).2, show 42 = 21 * 2 by decide]
    ac_rfl
  rw [side, delay] at run
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact run
  · rw [← exchange]
    exact run.exch

/-- Rule 3506 in the paper has Lean catalogue number 3824. -/
theorem banks_vn_exact {q : Nat} (hq : 2 ≤ q)
    (f : Fin q → Fin q → Fin q → Fin q → Fin q → Fin q) :
    Runs (Rule.ofNat 3824).ca.step (VN f).step (13 * 69 * L q) (42 * 87 * L q) :=
  host_vn_exact ⟨3824, 3844, 69, 87⟩ (by decide) hq f 3824 (by decide)

theorem banks_binary_exact (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2) :
    Runs (Rule.ofNat 3824).ca.step (VN f).step 78936 321552 :=
  banks_vn_exact (by decide) f

/-- Rule 474 in the paper has Lean catalogue number 252. -/
theorem timed_binary_exact (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2) :
    Runs (Rule.ofNat 252).ca.step (VN f).step 732160 6874560 :=
  host_vn_exact ⟨252, 3087, 640, 1860⟩ (by decide) (by decide) f 252 (by decide)

end CA.Compact
