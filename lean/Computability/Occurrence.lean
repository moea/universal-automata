import Computability.Cone

/-! # Semidecision by searching encoded witnesses

Times start at zero. Every space-time cell has a finite code, so one search
suffices even for an unrestricted observation on the entire plane.
-/

namespace CA.Effective

open Primrec

variable {D S : Type} [Primcodable D]

/-- Search a denumerable witness space using the least successful code. -/
theorem exists_re {W : Type} [Denumerable W] {P : D → W → Prop} (h : PrimrecRel P) :
    REPred fun d => ∃ w, P d w := by
  classical
  have hp := (h.comp fst ((Primrec.ofNat W).comp snd)).decide
  refine (Partrec.rfind hp.to_comp.partrec.to₂).dom_re.of_eq ?_
  intro d
  change (Nat.rfind (fun n => Part.some (decide (P d (Denumerable.ofNat W n))))).Dom ↔ _
  simp [eq_comm (a := true)]
  exact ⟨fun ⟨n,h⟩ => ⟨_, h⟩, fun ⟨w,h⟩ => ⟨Encodable.encode w, by simpa using h⟩⟩

variable [Primcodable S] [Finite S] (A : Automaton S) (seed : D → Config S)
  (hs : Primrec₂ fun d (p : Point) => seed d p.1 p.2)

include hs

/-- Fixed point and fixed stride. A zero stride tests only the initial state. -/
theorem point_re (p : Point) (b : S) (stride : ℕ) :
    REPred fun d => ∃ t, iter A.step (stride * t) (seed d) p.1 p.2 = b :=
  exists_re <| Primrec.eq.comp ((eval_prim A seed hs).comp <|
    fst.pair ((nat_mul.comp (const stride) snd).pair (const p))) (const b)

/-- A finite list of required states, with arbitrary signed offsets.
Both the list and the space-time location can be inputs to this test. -/
theorem matches_prim :
    PrimrecRel fun (h : List (ℤ × ℤ × S)) (z : D × ℕ × Point) =>
      ∀ a ∈ h, iter A.step z.2.1 (seed z.1) (z.2.2.1 + a.1) (z.2.2.2 + a.2.1) = a.2.2 :=
  PrimrecRel.forall_mem_list <| Primrec.eq.comp ((eval_prim A seed hs).comp <|
    (fst.comp snd).pair <| (fst.comp (snd.comp snd)).pair <|
      (add_int.comp (fst.comp (snd.comp (snd.comp snd))) (fst.comp fst)).pair
        (add_int.comp (snd.comp (snd.comp (snd.comp snd))) (fst.comp (snd.comp fst))))
    (snd.comp (snd.comp fst))

/-- Unrestricted occurrence of a fixed finite pattern anywhere, at any time. -/
theorem occurrence_re (h : List (ℤ × ℤ × S)) :
    REPred fun d => ∃ (t : ℕ) (x y : ℤ),
      ∀ a ∈ h, iter A.step t (seed d) (x + a.1) (y + a.2.1) = a.2.2 := by
  have hp : PrimrecRel fun d (w : ℕ × Point) =>
      ∀ a ∈ h, iter A.step w.1 (seed d) (w.2.1 + a.1) (w.2.2 + a.2.1) = a.2.2 :=
    (matches_prim A seed hs).comp (const h) .id
  exact (exists_re hp).of_eq fun d => by simp

end CA.Effective
