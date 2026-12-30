import Computability.FiniteStart
import Strong

/-! # Primitive recursiveness of the U15 input compiler

The machine and initial control are parameters. Both finite tape rays and
the scanned bit vary. The U15 program on the left is constant. The other
side consists of a header, one block per right bit, a boundary block,
then one block per left bit in reverse order. -/

namespace CA.Effective

open Primrec Rule54Lean SourceMachine Clockwise U15Universal U15BiTag U15Print

/-- Little-endian decoding, retaining the convention for the empty ray. -/
theorem tape_bits_prim : Primrec SourceMachine.bits := by
  have fold : Primrec (fun xs : List Bool =>
      xs.foldr (fun b n => 2 * n + b.toNat) 0) :=
    list_foldr (h := fun _ (p : Bool × ℕ) => 2*p.2 + p.1.toNat) Primrec.id (const 0)
      (to₂ (nat_add.comp (nat_double.comp (snd.comp snd))
        ((dom_bool Bool.toNat).comp (fst.comp snd))))
  apply fold.of_eq
  intro xs
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [List.foldr_cons,ih,SourceMachine.bits]

private theorem expand_bits {α : Type} [Primcodable α] {f : α → List Bool}
    (hf : Primrec f) (g : Bool → List Bool) : Primrec fun a => (f a).flatMap g :=
  list_flatMap (g := fun _ => g) hf (to₂ ((dom_bool g).comp snd))

variable {n : ℕ} (M : Tag.Machine (Fin n)) (q : Fin n)

/-- Primitive recursive in all three components of a tape, including
an arbitrary scanned bit. The two outputs are the actual *numbers*
used by the finite-start stream encoder. -/
theorem compiler_prim :
    Primrec (fun t : List Bool × Bool × List Bool =>
      let c := U15Universal.compile M 0 (q,⟨t.1,t.2.1,t.2.2⟩)
      (c.left,c.right)) := by
  let prog := U15Layout.code (entries alphabet (controls n) (program M))
  let left := (U15Layout.haltCode ++ U15Index.virgin prog ++ [true]).reverse
  let header := fun b => tokens (frames alphabet (controls n)
    [.inr (some (.seek q b)),.inl .mark])
  let data := fun b => tokens (frame alphabet (controls n) (.inl (.data (.bit b))))
  let boundary := tokens (frame alphabet (controls n) (.inl (.data .boundary)))
  have ray : Primrec (fun t : List Bool × Bool × List Bool =>
      header t.2.1 ++ t.2.2.flatMap data ++ boundary ++ t.1.reverse.flatMap data) :=
    list_append.comp
      (list_append.comp
        (list_append.comp ((dom_bool header).comp (fst.comp snd))
          (expand_bits (snd.comp snd) data)) (const boundary))
      (expand_bits (list_reverse.comp fst) data)
  refine ((const (bits left)).pair (tape_bits_prim.comp ray)).of_eq ?_
  rintro ⟨l,b,r⟩
  simp only [U15Universal.compile,state,U15Layout.canonical,U15Interpreter.projectU,
    U15Index.F,prog,left,nwEncoding_form,around,header,data,boundary,tokens,frames,
    List.replicate_zero,List.append_nil,List.map_append,List.map_map,List.map_cons,
    List.map_nil,List.flatMap_cons,List.flatMap_append,List.flatMap_map,List.flatMap_assoc,
    List.flatMap_nil,List.append_assoc,Function.comp_def]

end CA.Effective
