import Mathlib.Computability.Halting

/-! Binary arithmetic for the source format and the two physical loaders. -/
namespace CA.Effective

open Primrec

theorem pow2_prim : Primrec (fun n : ℕ => (2 : ℕ) ^ n) := by
  refine (nat_rec₁ (f := fun _ a => a * 2) 1 (nat_mul.comp snd (const 2))).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, ← ih]

theorem log2_prim : Primrec Nat.log2 := by
  have p : PrimrecRel fun n k : ℕ => 2 ^ k ≤ n := nat_le.comp (pow2_prim.comp snd) fst
  refine (nat_findGreatest Primrec.id p).of_eq fun n => Nat.findGreatest_eq_iff.mpr ?_
  refine ⟨Nat.log2_le_self n, ?_, ?_⟩
  · intro h
    have hn : n ≠ 0 := by have := Nat.log2_le_self n; omega
    exact (Nat.le_log2 hn).mp le_rfl
  · intro k hk _
    exact Nat.not_le.mpr (Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) hk))

theorem testBit_prim : Primrec₂ Nat.testBit :=
  ((Primrec.eq.comp (nat_mod.comp (nat_div.comp fst (pow2_prim.comp snd)) (const 2))
    (const 1)).decide).to₂.of_eq fun _ _ => Nat.testBit_eq_decide_div_mod_eq.symm

end CA.Effective
