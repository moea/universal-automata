/-! Lemma names used in 4.37 that were different in 4.23.
Imported only in the temporary Lean 4.23 build of the main proofs. -/

theorem ite_eq_left {c : Prop} [Decidable c] (hc : c) {α : Sort u} {t e : α} :
    (if c then t else e) = t := if_pos hc

theorem ite_eq_right {c : Prop} [Decidable c] (hc : ¬c) {α : Sort u} {t e : α} :
    (if c then t else e) = e := if_neg hc

theorem Int.emod_add_mul_ediv (x w : Int) : x % w + w * (x / w) = x :=
  Int.emod_add_ediv x w
