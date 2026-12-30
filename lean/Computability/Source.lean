import Computability.Machine
import Computability.Post
import Computability.Serialization

/-! # Hardness for the exact source format

The same table recognizes the complete set on all inputs. Its state and
alphabet are finite. Both the tape word and the encoding including the
table are primitive recursive in the index. -/

namespace CA.Effective
open Primrec Rule54Lean Tag U15Universal Weak.InstanceBinary

theorem fixed_machine :
    ∃ (n : ℕ) (M : Machine (Fin n)) (q : Fin n) (w : ℕ → Bits),
      Primrec w ∧ ∀ i, K i ↔ ∃ k, StopsIn (sourceStep M) k (q,inputTape (w i)) := by
  obtain ⟨Λ,hΛ,B,S,w,hs,hw,h⟩ := binary_tm0
  letI := hΛ
  obtain ⟨n,M,q,hM⟩ := of_post B hs
  exact ⟨n,M,q,w,hw,fun i => (h i).trans (hM (w i))⟩

/-- Print an instance with its input word beginning at the head. -/
def instanceWord {n : ℕ} (M : Machine (Fin n)) (q : Fin n) (w : Bits) :=
  encode ⟨n,M,q,inputTape w⟩

theorem instanceWord_prim {n : ℕ} (M : Machine (Fin n)) (q : Fin n) :
    Primrec (instanceWord M q) :=
  (serialize_prim M q).comp ((const []).pair (list_headI.pair list_tail))

theorem haltingCode_hard : ManyOneReducible K haltingCode := by
  obtain ⟨n,M,q,w,hw,h⟩ := fixed_machine
  refine ⟨fun i => instanceWord M q (w i), ((instanceWord_prim M q).comp hw).to_comp, ?_⟩
  intro i
  simp only [← read_halts, instanceWord, read_encode]
  exact h i

end CA.Effective
