import Universal.Basic
import Mathlib.Computability.Halting
import Mathlib.Data.Finite.Prod

/-! # Primitive recursive finite-cone evaluation

We use Mathlib's encodings throughout, including its signed integer code.
A start may have infinite support. Only its cell reader needs to be primitive
recursive in the finite description and the query point. The automaton is
fixed, so its local rule is a function on a finite type.
-/

namespace CA.Effective

open Primrec

theorem ofNat_int : Primrec (fun n : ℕ => (n : ℤ)) :=
  encode_iff.mp nat_double

private theorem negSucc_int : Primrec Int.negSucc :=
  encode_iff.mp nat_double_succ

theorem toNat_int : Primrec Int.toNat := by
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 0))
    (nat_div.comp Primrec.encode (const 2)) (const 0)).of_eq ?_
  rintro (n | n)
  · change (if 2*n % 2 = 0 then 2*n / 2 else 0) = n
    split <;> omega
  · change (if (2*n+1) % 2 = 0 then (2*n+1) / 2 else 0) = 0
    split <;> omega

theorem negPart_int : Primrec (fun x : ℤ => (-x).toNat) := by
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 0))
    (const 0) (Primrec.succ.comp (nat_div.comp Primrec.encode (const 2)))).of_eq ?_
  rintro (n | n)
  · change (if 2*n % 2 = 0 then 0 else (2*n / 2).succ) = (-(n : ℤ)).toNat
    split <;> omega
  · change (if (2*n+1) % 2 = 0 then 0 else ((2*n+1) / 2).succ) = (-Int.negSucc n).toNat
    split <;> omega

theorem difference : Primrec₂ (fun n m : ℕ => (n : ℤ) - (m : ℤ)) := by
  refine (Primrec.ite (nat_le.comp snd fst) (ofNat_int.comp (nat_sub.comp fst snd))
    (negSucc_int.comp (Primrec.pred.comp (nat_sub.comp snd fst)))).of_eq ?_
  rintro ⟨n, m⟩
  simp only [Nat.pred_eq_sub_one]
  split <;> omega

theorem add_int : Primrec₂ (fun x y : ℤ => x + y) := by
  refine (difference.comp (nat_add.comp (toNat_int.comp fst) (toNat_int.comp snd))
    (nat_add.comp (negPart_int.comp fst) (negPart_int.comp snd))).of_eq ?_
  rintro ⟨x, y⟩
  dsimp
  omega

abbrev Point := ℤ × ℤ

variable {S D : Type}

/-- Backwards dependencies of a single space-time cell, in neighbourhood order. -/
private def parents (A : Automaton S) (q : ℕ × Point) : List (ℕ × Point) :=
  if q.1 = 0 then [] else
    A.nbhd.map fun v => (q.1.pred, q.2.1 + v.1, q.2.2 + v.2)

private theorem parents_prim (A : Automaton S) : Primrec (parents A) :=
  Primrec.ite (Primrec.eq.comp fst (const 0)) (const []) <|
    list_map (const A.nbhd) <| to₂ <| (Primrec.pred.comp (fst.comp fst)).pair <|
      (add_int.comp (fst.comp (snd.comp fst)) (fst.comp snd)).pair
        (add_int.comp (snd.comp (snd.comp fst)) (snd.comp snd))

variable [Primcodable S] [Finite S] [Primcodable D]

/-- Evaluation is primitive recursive jointly in the description, time and point.
At positive times, every recursive query is one tick earlier. The fallback in
`getD` is unreachable because the answers are in the order of `A.nbhd`. -/
theorem eval_prim (A : Automaton S) (seed : D → Config S)
    (hs : Primrec₂ fun d (p : Point) => seed d p.1 p.2) :
    Primrec fun z : D × ℕ × Point => iter A.step z.2.1 (seed z.1) z.2.2.1 z.2.2.2 := by
  let f (d : D) (q : ℕ × Point) := iter A.step q.1 (seed d) q.2.1 q.2.2
  let g (d : D) (r : (ℕ × Point) × List S) :=
    let b := seed d r.1.2.1 r.1.2.2
    some (if r.1.1 = 0 then b else A.rule fun i => r.2.getD i.val b)
  have hg : Primrec₂ g := by
    have hb : Primrec fun z : D × (ℕ × Point) × List S => seed z.1 z.2.1.2.1 z.2.1.2.2 :=
      hs.comp fst (snd.comp (fst.comp snd))
    apply option_some.comp
    refine Primrec.ite (Primrec.eq.comp (fst.comp (fst.comp snd)) (const 0)) hb ?_
    apply Primrec.comp (dom_finite A.rule)
    apply fin_curry.mpr
    apply Primrec₂.swap
    apply fin_curry₁.mpr
    intro i
    exact option_getD.comp (list_getElem?.comp (snd.comp snd) (const i.val)) hb
  refine nat_omega_rec f (fst.comp snd).to₂ ((parents_prim A).comp snd).to₂ hg ?_ ?_
  · rintro d ⟨t,p⟩ q h
    cases t with
    | zero => simp [parents] at h
    | succ t =>
      simp only [parents, Nat.succ_ne_zero, ↓reduceIte, List.mem_map] at h
      obtain ⟨v, _, rfl⟩ := h
      exact Nat.lt_succ_self _
  · rintro d ⟨t,p⟩
    cases t with
    | zero => rfl
    | succ t =>
      simp only [g, parents, Nat.succ_ne_zero, ↓reduceIte, Nat.pred_succ, Option.some.injEq]
      unfold f
      rw [iter_add _ t 1]
      apply congrArg A.rule
      funext i
      simp [List.getD_eq_getElem?_getD]

end CA.Effective
