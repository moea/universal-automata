import Computability.Bounded
import Computability.Language

/-! # A primitive recursive description of the exact decoder

The bounded search can be much slower than direct parsing. Canonicality
of the external code ensures that any successful witness gives the very
same instance, including tape blanks. A failed search gives the same
nonhalting machine as the total parser. -/

namespace CA.Effective.Raw
open Primrec Weak.InstanceBinary

private def scan (xs : Bits) (vs : List Input) : Option Input :=
  vs.foldr (fun v a => if serialize v = xs then some v else a) none

private theorem sound {xs : Bits} {vs : List Input} {v : Input}
    (h : scan xs vs = some v) : decode xs = some (toInstance v) := by
  induction vs with
  | nil => cases h
  | cons u us ih =>
    simp only [scan,List.foldr_cons] at h
    split at h
    · cases Option.some.inj h
      exact decode_iff.mpr ‹serialize v = xs›
    · exact ih h

private theorem missed {xs : Bits} {vs : List Input} (h : scan xs vs = none) :
    ∀ u ∈ vs, serialize u ≠ xs := by
  induction vs with
  | nil => simp
  | cons u us ih =>
    simp only [scan,List.foldr_cons] at h
    split at h
    · contradiction
    · exact List.forall_mem_cons.mpr ⟨by assumption,ih h⟩

/-- Read any bit string, with a fixed nonhalting default on failure. -/
def parse (xs : Bits) : Input :=
  (scan xs (candidates xs.length)).getD (represent (read []))

theorem parse_prim : Primrec parse := by
  have s : Primrec (fun xs : Bits => scan xs (candidates xs.length)) :=
    list_foldr (h := fun xs u => if serialize u.1 = xs then some u.1 else u.2)
      (candidates_prim.comp list_length) (const none) (to₂ <|
        Primrec.ite (Primrec.eq.comp (serialize_prim.comp (fst.comp snd)) fst)
          (option_some.comp (fst.comp snd)) (snd.comp snd))
  exact option_getD.comp s (const _)

theorem parse_correct (xs : Bits) : toInstance (parse xs) = read xs := by
  unfold parse
  cases he : scan xs (candidates xs.length) with
  | some v => simp [Weak.InstanceBinary.read,sound he]
  | none =>
    have hd : decode xs = none := by
      cases h : decode xs with
      | none => rfl
      | some z =>
        have hz := decode_iff.mp h
        subst xs
        exact (missed he (represent z) (represent_mem z)
          (by rw [serialize,toInstance_represent])).elim
    rw [Option.getD_none,toInstance_represent]
    unfold Weak.InstanceBinary.read
    rw [hd]
    rfl

end CA.Effective.Raw
