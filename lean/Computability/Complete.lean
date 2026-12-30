import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce

/-! # A complete source and a transfer principle

`K` uses Mathlib's universal partial recursive evaluator. The translation
to binary machines is proved in Computability.Source.
-/

namespace CA.Effective

open Nat.Partrec (Code)

/-- Completeness for the computably enumerable subsets of the naturals,
under computable many-one reductions. -/
def CEComplete {D : Type} [Primcodable D] (P : D → Prop) : Prop :=
  REPred P ∧ ∀ Q : ℕ → Prop, REPred Q → ManyOneReducible Q P

theorem CEComplete.transfer {D E : Type} [Primcodable D] [Primcodable E]
    {P : D → Prop} {Q : E → Prop} (h : CEComplete P) (hQ : REPred Q)
    (reduce : ManyOneReducible P Q) : CEComplete Q :=
  ⟨hQ, fun R hR => (h.2 R hR).trans reduce⟩

/-- The machine with the given code halts on input zero. -/
def K (n : ℕ) : Prop := ((Denumerable.ofNat Code n).eval 0).Dom

/-- Given a recognizer for P, produce a code which ignores its argument
and runs the recognizer on the hardwired input n. -/
theorem to_K {P : ℕ → Prop} (hP : REPred P) : ManyOneReducible P K := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp <| Partrec.nat_iff.mp <|
    hP.map (Computable.const (0 : ℕ)).to₂
  refine ⟨fun n => Encodable.encode (c.comp (Code.const n)), ?_, ?_⟩
  · exact (Primrec.encode.comp (Code.primrec₂_comp.comp (Primrec.const c) Code.primrec_const)).to_comp
  · intro n
    rw [K, Denumerable.ofNat_encode, Code.eval]
    dsimp only
    rw [Code.eval_const, hc]
    simp [Part.assert]

theorem K_complete : CEComplete K :=
  ⟨(Code.eval_part.comp (Primrec.ofNat Code).to_comp (Computable.const 0)).dom_re, fun _ => to_K⟩

/-- A reusable endpoint for a concrete machine simulation. -/
theorem complete_of_K {D : Type} [Primcodable D] {P : D → Prop} (hP : REPred P)
    (e : ℕ → D) (he : Computable e) (correct : ∀ n, K n ↔ P (e n)) : CEComplete P :=
  K_complete.transfer hP ⟨e, he, correct⟩

end CA.Effective
