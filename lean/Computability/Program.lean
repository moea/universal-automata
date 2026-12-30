import Computability.Compiler

/-! # Primitive recursive printing of the U15 instruction table

Six consecutive controls belong to each state of the input machine.
Their positions determine the unary lengths of the control symbols.
-/

namespace CA.Effective

open Primrec Rule54Lean Clockwise U15Universal U15BiTag U15Print

theorem repeat_bit_prim (b : Bool) : Primrec fun n : ℕ => List.replicate n b := by
  refine (list_map (g := fun _ _ => b) list_range (to₂ (const b))).of_eq ?_
  intro n
  rw [List.map_const', List.length_range]

private theorem row_index {n : ℕ} (i : Fin n) (q : Q (Fin n))
    (hq : ∀ j, q ∈ row j ↔ i = j) :
    (controls n).idxOf q = 6 * i.val + (row i).idxOf q := by
  rw [← List.idxOf_finRange i, controls]
  have mem := List.mem_finRange i
  generalize List.finRange n = states at mem ⊢
  induction states with
  | nil => contradiction
  | cons j js ih =>
    rw [List.flatMap_cons]
    by_cases e : i = j
    · subst j
      rw [List.idxOf_append_of_mem ((hq i).mpr rfl), List.idxOf_cons_self]
      simp
    · rw [List.idxOf_append_of_notMem (mt (hq j).mp e), List.idxOf_cons_ne _ (Ne.symm e),
        ih ((List.mem_cons.mp mem).resolve_left e)]
      have len : (row j).length = 6 := rfl
      omega

theorem seek_index {n : ℕ} (i : Fin n) (b : Bool) :
    (controls n).idxOf (.seek i b) = 6 * i.val + b.toNat := by
  rw [row_index i _ (by intro j; cases b <;> simp [row])]
  cases b <;> simp [row]

theorem fetch_index {n : ℕ} (i : Fin n) :
    (controls n).idxOf (.fetch i) = 6 * i.val + 2 := by
  rw [row_index i _ (by intro j; simp [row])]
  simp [row]

theorem carry_index {n : ℕ} (i : Fin n) (a : Atom) :
    (controls n).idxOf (.carry i a) =
      6 * i.val + (match a with | .boundary => 3 | .bit b => 4 + b.toNat) := by
  rw [row_index i _ (by
    intro j
    rcases a with (_|_) | _ <;> simp [row])]
  rcases a with (_|_) | _ <;> simp [row]

theorem control_count (n : ℕ) : (controls n).length = 6*n := by
  have h (l : List (Fin n)) : (l.flatMap row).length = 6*l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
        show (row i).length = 6 from rfl]
      omega
  rw [controls, h, List.length_finRange]

private theorem reverse_print {α : Type} [Primcodable α] (f : α → List Bool)
    (hf : Primrec f) (initial : List Bool) :
    Primrec (fun l : List α => l.foldr (fun a tail => tail ++ f a) initial) :=
  list_foldr (h := fun _ (p : α × List Bool) => p.2 ++ f p.1) Primrec.id (const initial)
    (to₂ (list_append.comp (snd.comp snd) (hf.comp (fst.comp snd))))

private theorem body_prim : Primrec body := by
  refine (reverse_print opcode (dom_bool _) [true,false]).of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons b bs ih => rw [List.foldr_cons, ih, body]

private theorem count_true : Primrec (fun l : List Bool => l.count true) := by
  have hp : PrimrecPred (fun b : Bool => b = true) := Primrec.eq.comp .id (const true)
  refine (list_length.comp (listFilter hp)).of_eq ?_
  intro l
  simp [List.count_eq_countP, List.countP_eq_length_filter]

private theorem table_prim : Primrec U15Layout.table := by
  have hb : Primrec U15Layout.block :=
    list_append.comp ((repeat_bit_prim true).comp
      (nat_sub.comp (const 10) (count_true.comp body_prim))) body_prim
  refine (reverse_print U15Layout.block hb []).of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons b bs ih => rw [List.foldr_cons, ih, U15Layout.table]

/-- The entire variable program ray, including padding and the halt marker. -/
theorem program_prim : Primrec (fun ops : List (List Bool) =>
    SourceMachine.bits (U15Layout.haltCode ++ U15Index.virgin (U15Layout.code ops) ++
      [true]).reverse) := by
  have virgin : Primrec U15Index.virgin :=
    list_flatMap Primrec.id (to₂ ((dom_bool (fun b => [false,b])).comp snd))
  have code : Primrec U15Layout.code := list_append.comp table_prim (const _)
  exact tape_bits_prim.comp (list_reverse.comp (list_concat.comp
    (list_append.comp (const U15Layout.haltCode) (virgin.comp code)) (const true)))

end CA.Effective
