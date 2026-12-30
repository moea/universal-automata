import Computability.PacketBits
import InstanceBinary

/-! # Primitive recursive serialization on a fixed machine

The table and initial control are fixed before the input varies. The
length fields and both tape lists are part of the output, even when
a list is empty or ends in blanks. -/

namespace CA.Effective
open Primrec Rule54Lean Weak.InstanceBinary

theorem gamma_prim : Primrec gamma := by
  have zeros : Primrec (fun n : ℕ => List.replicate n.log2 false) := by
    refine (list_map (g := fun _ _ => false) (list_range.comp log2_prim)
      (to₂ (const false))).of_eq ?_
    intro n
    rw [List.map_const', List.length_range]
  have digits : Primrec (fun n : ℕ => low n n.log2) := by
    refine (list_map (list_range.comp log2_prim) testBit_prim).of_eq ?_
    intro n
    apply List.ext_getElem <;> simp [low]
  exact list_append.comp zeros (list_cons.comp (const true) (list_reverse.comp digits))

theorem listed_prim : Primrec listed :=
  list_append.comp (gamma_prim.comp (succ.comp list_length)) Primrec.id

theorem serialize_prim {n : ℕ} (M : Tag.Machine (Fin n)) (q : Fin n) :
    Primrec (fun t : Bits × Bool × Bits => encode ⟨n,M,q,⟨t.1,t.2.1,t.2.2⟩⟩) :=
  list_append.comp (list_append.comp
    (list_concat.comp (const (header M q)) (fst.comp snd)) (listed_prim.comp fst))
    (listed_prim.comp (snd.comp snd))

end CA.Effective
