import Computability.Language
import Computability.Post
import Mathlib.Computability.TMToPartrec

/-! # A fixed interpreter with a constant-width input code

Give the stack machine the natural number with binary expansion a leading
one followed by the input. Its initial stack lists the digits low bit
first. The translation to a tape reverses that stack, putting a marked
separator and the leading one before the input in its original order.
Only the fixed tape alphabet then needs to be encoded by binary blocks.
-/

namespace CA.Effective
open Rule54Lean Tag U15Universal Turing PartrecToTM2 Primrec

namespace Interpreter

/-- Remove the leading one and return the remaining digits, low bit first. -/
private def digits (n : ℕ) : List Bool :=
  if n ≤ 1 then [] else decide (n % 2 = 1) :: digits (n / 2)
termination_by n
decreasing_by omega

private theorem digits_prim : Primrec digits := by
  let smaller (n : ℕ) := if n ≤ 1 then [] else [n / 2]
  let assemble (n : ℕ) (l : List (List Bool)) :=
    some (if n ≤ 1 then [] else decide (n % 2 = 1) :: l.headI)
  have hs : Primrec smaller := Primrec.ite (nat_le.comp .id (const 1)) (const [])
    (list_cons.comp (nat_div.comp .id (const 2)) (const []))
  have ha : Primrec₂ assemble := option_some.comp <|
    Primrec.ite (nat_le.comp fst (const 1)) (const []) <|
      list_cons.comp ((Primrec.eq.comp (nat_mod.comp fst (const 2)) (const 1)).decide)
        (list_headI.comp snd)
  refine nat_omega_rec' digits Primrec.id hs ha ?_ ?_
  · intro n m h
    change m < n
    by_cases hn : n ≤ 1 <;> simp [smaller, hn] at h
    omega
  · intro n
    rw [digits]
    by_cases hn : n ≤ 1 <;> simp [assemble, smaller, hn]

private def number : List Bool → PosNum
  | [] => .one
  | false :: xs => .bit0 (number xs)
  | true :: xs => .bit1 (number xs)

private theorem digits_number (xs : List Bool) : digits (number xs) = xs := by
  induction xs with
  | nil => rw [digits]; rfl
  | cons b xs ih =>
    have h := PosNum.to_nat_pos (number xs)
    cases b
    · rw [number, PosNum.cast_bit0, digits, if_neg (by omega),
        show ((number xs : ℕ) + number xs) / 2 = number xs by omega, ih,
        decide_eq_false (by omega)]
    · rw [number, PosNum.cast_bit1, digits, if_neg (by omega),
        show ((number xs : ℕ) + number xs + 1) / 2 = number xs by omega, ih,
        decide_eq_true (by omega)]

private def letter : Bool → Γ'
  | false => .bit0
  | true => .bit1

private theorem tr_number (xs : List Bool) :
    trPosNum (number xs) = xs.map letter ++ [Γ'.bit1] := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [number,trPosNum,letter,ih]

private abbrev Letter := TM2to1.Γ' K' (fun _ => Γ')

private def store (marked : Bool) (x : Γ') : Letter :=
  (marked, Function.update (fun _ => none) K'.main (some x))

private def initial (xs : List Bool) : List Letter :=
  TM2to1.trInit (Γ := fun _ => Γ') K'.main (trList [number xs.reverse])

private theorem initial_eq (xs : List Bool) :
    initial xs = store true .cons :: store false .bit1 ::
      xs.map (fun b => store false (letter b)) := by
  simp [initial,TM2to1.trInit,trNat,trNum,tr_number,
    List.map_map,Function.comp_def,store]

private theorem init_eq (c : ToPartrec.Code) (n : ℕ) :
    letI : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
    TM2.init (Γ := fun _ => Γ') K'.main (trList [n]) = init c [n] := by
  dsimp [TM2.init, init]
  congr 1
  funext k
  cases k <;> rfl

private theorem on_binary {Λ σ : Type} [Inhabited Λ] [Inhabited σ]
    [Fintype σ] [Fintype Letter] (A : Λ → TM1.Stmt Letter Λ σ)
    {S : Finset Λ} (hS : TM1.Supports A S)
    (correct : ∀ xs, Weak.InstanceBinary.haltingCode xs ↔ (TM1.eval A (initial xs)).Dom) :
    ∃ (n : ℕ) (M : Machine (Fin n)) (i : Fin n) (w : ℕ)
      (pre : List Bool) (block : Bool → List Bool),
      0 < w ∧ pre.length = 2*w ∧ (∀ b, (block b).length = w) ∧
      ∀ xs : List Bool, Weak.InstanceBinary.haltingCode xs ↔
        ∃ k, StopsIn (sourceStep M) k (i, inputTape (pre ++ xs.flatMap block)) := by
  obtain ⟨w, enc, dec, blank, inv⟩ := TM1to1.exists_enc_dec (Γ := Letter)
  have positive : 0 < w := by
    by_contra! hz
    have empty (a : Letter) : (enc a).toList = [] :=
      List.length_eq_zero_iff.mp (by rw [List.Vector.toList_length]; omega)
    have e : store true .cons = store false .cons :=
      Function.LeftInverse.injective inv (List.Vector.eq _ _ (by rw [empty,empty]))
    exact Bool.noConfusion (congrArg Prod.fst e)
  let write (a : Letter) := (enc a).toList
  have supp := TM1to0.tr_supports _ (TM1to1.tr_supports enc dec A hS)
  obtain ⟨n,M,i,hM⟩ := of_post _ supp
  refine ⟨n,M,i,w,write (store true .cons) ++ write (store false .bit1),
    fun b => write (store false (letter b)),positive,?_,?_,?_⟩
  · simp [write,two_mul]
  · exact fun _ => List.Vector.toList_length _
  · intro xs
    have init : (initial xs).flatMap write = write (store true .cons) ++
        write (store false .bit1) ++ xs.flatMap (fun b => write (store false (letter b))) := by
      simp [initial_eq,List.flatMap_map]
    rw [correct, ←init, ←hM, TM1to0.tr_eval]
    symm
    apply Turing.tr_eval_dom (TM1to1.tr_respects (enc0 := blank) dec A inv)
    simp [TM1.init, TM1to1.trCfg, Tape.mk₁, Tape.mk₂, TM1to1.trTape_mk',
      TM1to1.trTape', ListBlank.flatMap_mk, write]
    rfl

end Interpreter

open Interpreter in
/-- One finite binary table recognizes the halting language on all bit
strings, running forever on malformed inputs. Its input starts with two
fixed blocks followed by one fixed-width block per bit, in order. -/
theorem fixed_interpreter :
    ∃ (n : ℕ) (M : Machine (Fin n)) (i : Fin n) (w : ℕ)
      (pre : List Bool) (block : Bool → List Bool),
      0 < w ∧ pre.length = 2*w ∧ (∀ b, (block b).length = w) ∧
      ∀ xs : List Bool, Weak.InstanceBinary.haltingCode xs ↔
        ∃ k, StopsIn (sourceStep M) k (i, inputTape (pre ++ xs.flatMap block)) := by
  have hp := (haltingCode_re.map (Computable.const (0 : ℕ)).to₂).comp
    (list_reverse.comp digits_prim).to_comp
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hp)
  letI : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
  letI : Fintype K' := ⟨{.main,.rev,.aux,.stack}, by intro k; cases k <;> simp⟩
  letI : Fintype Interpreter.Letter := by unfold Interpreter.Letter TM2to1.Γ'; infer_instance
  have supp := TM2to1.tr_supports tr (tr_supports c Cont'.halt)
  refine on_binary _ supp ?_
  intro xs
  rw [initial, TM2to1.tr_eval_dom, TM2.eval, init_eq, PartrecToTM2.tr_eval]
  let m : ℕ := number xs.reverse
  have e := hc ⟨[m], rfl⟩
  rw [show c.eval [m] = _ from e]
  change _ ↔ (Part.assert (Weak.InstanceBinary.haltingCode (digits m).reverse)
    (fun _ => Part.some ())).Dom
  simp [m,digits_number,Part.assert]

end CA.Effective
