import LowerBound
import ShieldTransfer
import Universal.Freezing

namespace CA.Weak

/-- Four classes with a fixed halting detector and an obstruction to
intrinsic universality, proved for both choices of colour. -/
theorem separation (n : Nat) (hn : n ∈ [3200,3264,3712,3776]) :
    (Universal (Rule.ofNat n) ∧ ¬ IntrinsicallyUniversal (Rule.ofNat n).ca) ∧
    (Universal (Rule.ofNat n).exch ∧ ¬ IntrinsicallyUniversal (Rule.ofNat n).exch.ca) := by
  have mem : n ∈ rulesD := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  have u := all_towers54 n mem
  obtain ⟨a,b⟩ := freezing_not_intrinsically_universal n hn
  exact ⟨⟨u,a⟩,u.exchange,b⟩

/-- The Rule 110 extension. Cook's compiler is used only for the strip of
1121 and its colour exchange 1949. -/
theorem lower_bound (cook : Cook) : Bound augmented 336 652 :=
  extend (strip110_universal cook)

end CA.Weak
