import Computability.Complete
import Mathlib.Computability.TMToPartrec

/-! # A fixed binary machine recognizing the complete set

Mathlib's stack program for a partial recursive function has a finite set of
reachable labels. The translations through TM1 to a binary tape and finally
TM0 preserve this finite support. Only the list on the input tape varies.
-/

namespace CA.Effective

open Turing PartrecToTM2 Primrec

private theorem trNat_step (n : ℕ) (h : n ≠ 0) :
    trNat n = (if n % 2 = 0 then Γ'.bit0 else Γ'.bit1) :: trNat (n / 2) := by
  obtain ⟨p, rfl⟩ : ∃ p : PosNum, n = (p : ℕ) := by
    have e := Num.to_of_nat n
    cases eq : (n : Num) with
    | zero => rw [eq] at e; exact (h e.symm).elim
    | pos p => rw [eq] at e; exact ⟨p, e.symm⟩
  rw [trNat, PosNum.of_to_nat, trNum]
  cases p with
  | one => rw [show (PosNum.one : ℕ) = 1 by rfl, show 1 / 2 = (0 : ℕ) by rfl, trNat_zero]; rfl
  | bit0 p =>
    rw [PosNum.cast_bit0, if_pos (by omega), show ((p : ℕ) + p) / 2 = p by omega,
      trNat, PosNum.of_to_nat]
    rfl
  | bit1 p =>
    rw [PosNum.cast_bit1, if_neg (by omega), show ((p : ℕ) + p + 1) / 2 = p by omega,
      trNat, PosNum.of_to_nat]
    rfl

/-- The stack alphabet can use any primitive coding. -/
private theorem trNat_prim [Primcodable Γ'] : Primrec trNat := by
  let smaller (n : ℕ) := if n = 0 then [] else [n / 2]
  let assemble (n : ℕ) (l : List (List Γ')) :=
    some (if n = 0 then [] else (if n % 2 = 0 then Γ'.bit0 else Γ'.bit1) :: l.headI)
  have hs : Primrec smaller := Primrec.ite (Primrec.eq.comp .id (const 0)) (const [])
    (list_cons.comp (nat_div.comp .id (const 2)) (const []))
  have ha : Primrec₂ assemble := option_some.comp <|
    Primrec.ite (Primrec.eq.comp fst (const 0)) (const []) <| list_cons.comp
      (Primrec.ite (Primrec.eq.comp (nat_mod.comp fst (const 2)) (const 0))
        (const Γ'.bit0) (const Γ'.bit1)) (list_headI.comp snd)
  refine nat_omega_rec' trNat Primrec.id hs ha ?_ ?_
  · intro n m h
    change m < n
    by_cases hn : n = 0
    · simp [smaller, hn] at h
    · simp [smaller, hn] at h
      omega
  · intro n
    by_cases hn : n = 0
    · simp [hn, assemble]
    · simpa [assemble, smaller, hn] using (trNat_step n hn).symm

private abbrev Letter := TM2to1.Γ' K' (fun _ => Γ')

private def initial (n : ℕ) : List Letter :=
  TM2to1.trInit (Γ := fun _ => Γ') K'.main (trList [n])

private theorem initial_prim [Primcodable Letter] [Fintype Letter] : Primrec initial := by
  letI : Primcodable Γ' := Primcodable.ofEquiv _ (Fintype.equivFin Γ')
  let store (x : Γ') : Letter := (false, Function.update (fun _ => none) K'.main (some x))
  have h : Primrec fun n => (trList [n]).reverse.map store :=
    list_map (list_reverse.comp (list_append.comp trNat_prim (const [Γ'.cons])))
      ((dom_finite store).comp snd).to₂
  let mark (a : Letter) : Letter := (true, a.2)
  exact list_cons.comp ((dom_finite mark).comp (list_headI.comp h)) (list_tail.comp h)

private theorem init_eq (c : ToPartrec.Code) (n : ℕ) :
    letI : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
    TM2.init (Γ := fun _ => Γ') K'.main (trList [n]) = init c [n] := by
  dsimp [TM2.init, init]
  congr 1
  funext k
  cases k <;> rfl

private theorem on_binary {Γ Λ σ : Type} [Fintype Γ] [Primcodable Γ] [Inhabited Γ]
    [Inhabited Λ] [Inhabited σ] [Fintype σ] (M : Λ → TM1.Stmt Γ Λ σ)
    {S : Finset Λ} (hS : TM1.Supports M S) (e : ℕ → List Γ) (he : Primrec e)
    (correct : ∀ n, K n ↔ (TM1.eval M (e n)).Dom) :
    ∃ (L : Type) (_ : Inhabited L) (B : TM0.Machine Bool L) (T : Finset L)
      (f : ℕ → List Bool), TM0.Supports B ↑T ∧ Primrec f ∧
        ∀ n, K n ↔ (TM0.eval B (f n)).Dom := by
  obtain ⟨w, enc, dec, blank, h⟩ := TM1to1.exists_enc_dec (Γ := Γ)
  let block (a : Γ) := (enc a).toList
  have supp := TM1to0.tr_supports _ (TM1to1.tr_supports enc dec M hS)
  refine ⟨_, _, _, _, fun n => (e n).flatMap block, supp,
    list_flatMap he ((dom_finite block).comp snd).to₂, ?_⟩
  intro n
  rw [correct, TM1to0.tr_eval]
  symm
  apply Turing.tr_eval_dom (TM1to1.tr_respects (enc0 := blank) dec M h)
  simp [TM1.init, TM1to1.trCfg, Tape.mk₁, Tape.mk₂, TM1to1.trTape_mk',
    TM1to1.trTape', ListBlank.flatMap_mk, block]
  rfl

/-- One finite program and one primitive recursive input function work
for all codes. Blank is false and the head starts on the first list cell. -/
theorem binary_tm0 :
    ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine Bool Λ) (S : Finset Λ)
      (e : ℕ → List Bool), TM0.Supports M ↑S ∧ Primrec e ∧
        ∀ n, K n ↔ (TM0.eval M (e n)).Dom := by
  have hp := Nat.Partrec.Code.eval_part.comp (Primrec.ofNat Nat.Partrec.Code).to_comp
    (Computable.const 0)
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hp)
  letI : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
  letI : Fintype K' := ⟨{.main,.rev,.aux,.stack}, by intro k; cases k <;> simp⟩
  letI : Fintype Letter := by unfold Letter TM2to1.Γ'; infer_instance
  letI : Primcodable Letter := Primcodable.ofEquiv _ (Fintype.equivFin Letter)
  have supp := TM2to1.tr_supports tr (tr_supports c Cont'.halt)
  refine on_binary _ supp initial initial_prim ?_
  intro n
  rw [initial, TM2to1.tr_eval_dom, TM2.eval, init_eq, PartrecToTM2.tr_eval]
  have e := hc ⟨[n], rfl⟩
  rw [show c.eval [n] = _ from e]
  rfl

end CA.Effective
