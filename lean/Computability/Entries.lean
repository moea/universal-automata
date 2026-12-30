import Computability.Program
import Computability.Raw

/-! # U15 operation lists for a variable finite machine

Each input state contributes six controls. For each control, exactly four
operations are printed. Only the seek control at the mark reads the input
machine table. All other pairs have a fixed write and either a target
within the same six controls or a halt.
-/

namespace CA.Effective

open Primrec Rule54Lean Clockwise U15Universal U15BiTag

namespace Entries

private def data (w : NW.Write C) : List Bool :=
  w.word.flatMap fun a => frame alphabet ([] : List Unit) (.inl a)

private def active (w : NW.Write C) (k : ℕ) : List Bool :=
  (data w ++ List.replicate (10 * (alphabet.length * (k + 1))) false).tail

private def stop (a : C) (n : ℕ) : List Bool :=
  (data (.one a) ++ (List.replicate (10 * (alphabet.length * (6*n + 1)) + 3) false ++
    [true,true])).tail

private theorem active_eq {n : ℕ} (w : NW.Write C) (q : Q (Fin n)) :
    (output alphabet (controls n) (w, some q)).tail =
      active w ((controls n).idxOf q) := by
  simp only [active, data, output, frames, List.flatMap_append, List.flatMap_map,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, frame, nE]

private theorem stop_eq {n : ℕ} (a : C) :
    (output alphabet (controls n) (.one a, none)).tail = stop a n := by
  simp only [stop, data, output, frames, List.flatMap_append, List.flatMap_map,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, frame, nH, control_count]

private theorem active_prim (w : NW.Write C) : Primrec (active w) :=
  list_tail.comp (list_append.comp (const (data w)) <|
    (repeat_bit_prim false).comp (nat_mul.comp (const 10)
      (nat_mul.comp (const alphabet.length) succ)))

private theorem stop_prim (a : C) : Primrec (stop a) :=
  list_tail.comp (list_append.comp (const (data (.one a))) <| list_append.comp
    ((repeat_bit_prim false).comp (nat_add.comp (nat_mul.comp (const 10)
      (nat_mul.comp (const alphabet.length)
        (succ.comp (nat_mul.comp (const 6) .id)))) (const 3))) (const [true,true]))

private abbrev Context := Raw.Table × ℕ

private def control (z : Context) := Raw.state z.1 z.2

private theorem offset_prim (j : ℕ) : Primrec fun z => 6 * (control z).val + j :=
  nat_add.comp (nat_mul.comp (const 6) (nat_mod.comp snd (Raw.count_prim.comp fst))) (const j)

/-- Output for a defined transition. A right move enters fetch, a left
move enters carry with the written bit. -/
private def move (n : ℕ) (u : Bool × Bool × ℕ) :=
  let i := 6 * (u.2.2 % n)
  bif u.2.1 then active (.one (.data (.bit u.1))) (i + 2)
  else active (.one .mark) (i + (4 + u.1.toNat))

private theorem move_prim : Primrec₂ move := by
  have pos : Primrec fun z : ℕ × Bool × Bool × ℕ => 6 * (z.2.2.2 % z.1) :=
    nat_mul.comp (const 6) (nat_mod.comp (snd.comp (snd.comp snd)) fst)
  have right (b : Bool) :=
    (active_prim (.one (.data (.bit b)))).comp (nat_add.comp pos (const 2))
  refine (Primrec.cond (fst.comp (snd.comp snd))
    (Primrec.cond (fst.comp snd) (right true) (right false))
    ((active_prim (.one .mark)).comp (nat_add.comp pos
      (nat_add.comp (const 4) ((dom_bool Bool.toNat).comp (fst.comp snd)))))).of_eq ?_
  rintro ⟨n, (_|_), d, j⟩ <;> rfl

private theorem seek_mark (b : Bool) : Primrec fun z : Context =>
    pairOp alphabet (controls (Raw.count z.1)) (program (Raw.machine z.1))
      (.seek (control z) b) .mark := by
  have read := Raw.select_prim.comp ((fst (β := ℕ)).pair
    ((nat_mod.comp snd (Raw.count_prim.comp fst)).pair (const b)))
  refine (option_casesOn read ((stop_prim .mark).comp (Raw.count_prim.comp fst))
    (move_prim.comp (Raw.count_prim.comp (fst.comp fst)) snd).to₂).of_eq ?_
  rintro ⟨p,i⟩
  simp only [pairOp, pairOut, program, Raw.machine, control, Raw.entry, Raw.state]
  cases Raw.select p (i % Raw.count p) b with
  | none => exact (stop_eq .mark).symm
  | some u =>
    rcases u with ⟨a, (_|_), j⟩ <;>
      simp [move, active_eq, fetch_index, carry_index]

private def phase {α : Type} (i : α) : Q Unit → Q α
  | .seek _ b => .seek i b
  | .fetch _ => .fetch i
  | .carry _ a => .carry i a

private theorem pair_prim (q : Q Unit) (a : C) : Primrec fun z : Context =>
    pairOp alphabet (controls (Raw.count z.1)) (program (Raw.machine z.1))
      (phase (control z) q) a := by
  cases q with
  | seek _ b =>
    cases a with
    | mark => exact seek_mark b
    | data a =>
      simp only [phase, pairOp, pairOut, program, active_eq, seek_index]
      exact (active_prim _).comp (offset_prim _)
  | fetch =>
    rcases a with _ | (a | _) <;>
      simp only [phase, pairOp, pairOut, program, active_eq, stop_eq, seek_index]
    · exact (stop_prim _).comp (Raw.count_prim.comp fst)
    · exact (active_prim _).comp (offset_prim _)
    · exact (active_prim _).comp (offset_prim _)
  | carry _ x =>
    cases a with
    | mark =>
      cases x <;>
        simp only [phase, pairOp, pairOut, program, active_eq, seek_index] <;>
        exact (active_prim _).comp (offset_prim _)
    | data a =>
      simp only [phase, pairOp, pairOut, program, active_eq, carry_index]
      exact (active_prim _).comp (offset_prim _)

private def group (z : Context) (q : Q Unit) :=
  alphabet.map (pairOp alphabet (controls (Raw.count z.1)) (program (Raw.machine z.1))
    (phase (control z) q))

private theorem group_prim (q : Q Unit) : Primrec fun z => group z q := by
  suffices ∀ l : List C, Primrec fun z : Context =>
      l.map (pairOp alphabet (controls (Raw.count z.1)) (program (Raw.machine z.1))
        (phase (control z) q)) from this alphabet
  intro l
  induction l with
  | nil => exact const []
  | cons a l ih => exact list_cons.comp (pair_prim q a) ih

private def rowOps (z : Context) := (row ()).flatMap (group z)

private theorem row_prim : Primrec rowOps := by
  unfold rowOps
  induction row () with
  | nil => exact const []
  | cons q l ih => exact list_append.comp (group_prim q) ih

private theorem all_rows (p : Raw.Table) :
    (List.range (Raw.count p)).flatMap (fun i => rowOps (p,i)) =
      (controls (Raw.count p)).flatMap (fun q => alphabet.map
        (pairOp alphabet (controls (Raw.count p)) (program (Raw.machine p)) q)) := by
  have h (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [h, List.flatMap_map, controls, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  have hc : control (p,i.val) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  unfold rowOps group
  rw [hc]
  rfl

end Entries

open Entries

/-- All rotations followed by the six groups per state, in the exact
order used by the U15 interpreter. The table size is an input. -/
theorem entries_prim : Primrec fun p : Raw.Table =>
    entries alphabet (controls (Raw.count p)) (program (Raw.machine p)) := by
  refine (list_append.comp (const (alphabet.map (rotOp alphabet ([] : List Unit))))
    (list_flatMap (list_range.comp Raw.count_prim) row_prim.to₂)).of_eq ?_
  intro p
  rw [all_rows]
  rfl

end CA.Effective
