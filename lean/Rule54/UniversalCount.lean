import LowerBound
import TheoremD

namespace CA.Weak

theorem circuits : CircuitFamily := by
  intro n hn
  rw [← tableD_rules,List.mem_map] at hn
  obtain ⟨e,he,rfl⟩ := hn
  exact ⟨_,_,_,_,_,_,_,tableD_delay e he,(table_D e he).2.1⟩

/-- The lower bound in Section 3.4. Cook's compiler theorem is the
only hypothesis. Only the Rule 110 circuits use it. -/
theorem lower_bound (cook : Cook) : Bound Detector.Pairs.allRules 164 322 :=
  combine circuits cook

end CA.Weak
