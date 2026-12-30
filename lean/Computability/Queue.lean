import Computability.Program
import Computability.Raw

/-! # The initial queue of the compiled U15 machine

The right tape starts with a unary control field. The remaining symbols
use fixed alphabet codes, even when the input transition table varies. -/
namespace CA.Effective
open Primrec Rule54Lean SourceMachine Clockwise U15Universal U15BiTag U15Print

/-- The right side of the compiler is primitive recursive jointly in
the table, initial state, scanned bit and both tape lists. -/
theorem queue_prim : Primrec (fun v : Raw.Input =>
    let z := Raw.toInstance v
    (U15Universal.compile z.machine 0 (z.state,z.tape)).right) := by
  let title (v : Raw.Input) := 10 * (alphabet.length *
    (6 * (Raw.state v.1 v.2.1).val + v.2.2.2.1.toNat + 1))
  have length_prim : Primrec title :=
    nat_mul.comp (const 10) <| nat_mul.comp (const alphabet.length) <|
      nat_add.comp (nat_add.comp
        (nat_mul.comp (const 6) (nat_mod.comp (fst.comp snd) (Raw.count_prim.comp fst)))
        ((dom_bool Bool.toNat).comp (fst.comp (snd.comp (snd.comp snd))))) (const 1)
  let symbol (a : C) := List.replicate (nA alphabet a) false ++ [true,true]
  let data (b : Bool) := symbol (.data (.bit b))
  have cells {xs : Raw.Input → List Bool} (hx : Primrec xs) :
      Primrec (fun v => (xs v).flatMap data) :=
    list_flatMap hx ((dom_bool data).comp₂ Primrec₂.right)
  have word : Primrec (fun v : Raw.Input =>
      List.replicate (title v) false ++ symbol .mark ++ v.2.2.2.2.flatMap data ++
        symbol (.data .boundary) ++ v.2.2.1.reverse.flatMap data) :=
    list_append.comp (list_append.comp (list_append.comp
      (list_append.comp ((repeat_bit_prim false).comp length_prim) (const (symbol .mark)))
      (cells (snd.comp (snd.comp (snd.comp snd))))) (const (symbol (.data .boundary))))
      (cells (list_reverse.comp (fst.comp (snd.comp snd))))
  have printed := list_flatMap word ((dom_bool token).comp₂ Primrec₂.right)
  refine (tape_bits_prim.comp printed).of_eq ?_
  intro v
  simp only [Raw.toInstance, Raw.start, U15Universal.compile, state, U15Layout.canonical,
    U15Interpreter.projectU, U15Index.F, nwEncoding_form, around, title, symbol, data,
    tokens, frames, frame, nE, seek_index, List.replicate_zero, List.append_nil,
    List.map_append, List.map_map, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_append, List.flatMap_map, List.flatMap_assoc, List.flatMap_nil,
    List.append_assoc, Function.comp_def]

end CA.Effective
