import LogspaceWriters
import LogspaceSize
import PrintLayout

/-!
Writers for the three physical words and their binary serialization. The source
machine and its initial control are fixed before any input bits are read.
All finite blocks, including the two tails, become literal tables.
-/
namespace Detector.Loader
open Rule54Lean SourceMachine U15Universal UniversalCheckpoint U15BiTag U15Print Clockwise

/-- Start on the first bit, or on a blank for the empty input. -/
def inputTape (w : List Bool) : Tape := ⟨[],digit w 0,w.tail⟩

@[simp] theorem inputTape_nil : inputTape [] = ⟨[],false,[]⟩ := rfl

@[simp] theorem inputTape_cons (b : Bool) (bs : List Bool) :
    inputTape (b::bs) = ⟨[],b,bs⟩ := rfl

variable {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n)

/-- Print the interpreter's control, marker, data and boundary. -/
theorem generates_right : Generates (fun w => (initialTape M (i,inputTape w)).right) := by
  let head := fun b => tokens (frames alphabet (controls n) [.inr (some (.seek i b)),.inl .mark])
  let data := fun b => tokens (frame alphabet (controls n) (.inl (.data (.bit b))))
  let stop := tokens (frame alphabet (controls n) (.inl (.data .boundary)))
  have form : (fun w => (initialTape M (i,inputTape w)).right) =
      (fun w => head (digit w 0) ++ w.tail.flatMap data ++ stop) := by
    funext w
    change tokens (frames alphabet (controls n) (nwEncoding i (inputTape w))) = _
    rw [nwEncoding_form,around]
    simp only [inputTape,head,data,stop,tokens,frames,List.reverse_nil,
      List.map_append,List.map_map,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_append,List.flatMap_map,List.flatMap_assoc,List.flatMap_nil,List.append_nil,
      List.append_assoc,Function.comp_def]
  rw [form]
  exact ((Generates.input.choose head).append (Generates.input.tail.expand data)).append
    (Generates.fixed stop)

/-- The actual binary seed including padding, before spatial reversal. -/
def inputSeed (w : List Bool) : List Bool :=
  let t := initialTape M (i,inputTape w)
  compact t (width t)

private def realCode (xs : List Code) : List Bool :=
  Weighted.encode (xs.map Weighted.Token.real)

private def pairCode : Bool → List Bool := fun b =>
  realCode [if b then 56 else 47,57]

private theorem packed (x y : List Bool) (l : Nat) :
    Weighted.encode (Weighted.seed (start x y l 0)) =
      realCode ([18,19] ++ Tag.copies l [39,40] ++ [0,0]) ++ x.flatMap pairCode ++
        realCode [60,57] ++ y.flatMap pairCode ++
        Weighted.encode (List.replicate 3 (Weighted.Token.pad 4)) := by
  unfold pairCode
  simp only [Weighted.encode,Weighted.seed,start,source,realCode,List.map_append,
    List.flatMap_append,List.flatMap_map,List.flatMap_assoc,List.append_assoc,
    show Tag.copies 0 ([78,79] : List Code) = [] from rfl,List.nil_append]

/-- The left tape counter is fixed. Both parity streams are computed
from repeated indexed reads of the interpreter's right tape. -/
theorem generates_seed : Generates (inputSeed M i) := by
  let l := SourceMachine.bits (machineLeft M)
  let front := realCode ([18,19] ++ Tag.copies l [39,40] ++ [0,0])
  let pads := Weighted.encode (List.replicate 3 (Weighted.Token.pad 4))
  let tape := fun w => (initialTape M (i,inputTape w)).right
  let stream := fun (inv : Bool) w => segment
    (fun j => if inv then !(pascal (digit (tape w)) j) else pascal (digit (tape w)) j)
    0 (roundUp (tape w).length)
  have streams (inv : Bool) : Generates (stream inv) :=
    (generates_right M i).stream inv
  have form : inputSeed M i = fun w =>
      front ++ (stream false w).flatMap pairCode ++ realCode [60,57] ++
        (stream true w).flatMap pairCode ++ pads := by
    funext w
    dsimp only [inputSeed,compact,planned]
    rw [left_fixed,packed]
    rfl
  rw [form]
  have x := (streams false).expand pairCode
  have y := (streams true).expand pairCode
  exact ((((Generates.fixed front).append x).append
    (Generates.fixed (realCode [60,57]))).append y).append (Generates.fixed pads)

/-- The blank input also starts with at least one queue bit. -/
theorem seed_nonempty (w : List Bool) : inputSeed M i w ≠ [] := by
  have h : 0 < (inputSeed M i w).length := by
    unfold inputSeed
    rw [compact_length]
    omega
  exact List.ne_nil_of_length_pos h

/-- A writer for each finite word of the physical input, including both
periodic tails in spatial order. The only geometric hypothesis is the
fixed-block decomposition for nonempty queues. -/
theorem generates_layout (layout : List Bool → CA.Weak.Words)
    (decomp : ∃ (l pre r : List Bool) (block last : Bool → List Bool),
      ∀ (b : Bool) (bs : List Bool), (layout (b::bs)).spatial =
        (l, pre ++ bs.reverse.flatMap block ++ last b, r)) :
    Generates (fun w => (layout (inputSeed M i w)).spatial.1) ∧
    Generates (fun w => (layout (inputSeed M i w)).spatial.2.1) ∧
    Generates (fun w => (layout (inputSeed M i w)).spatial.2.2) := by
  obtain ⟨l,pre,r,block,last,h⟩ := decomp
  have form (w : List Bool) :
      (layout (inputSeed M i w)).spatial =
        (l,pre ++ (inputSeed M i w).tail.reverse.flatMap block ++
          last (digit (inputSeed M i w) 0),r) := by
    cases he : inputSeed M i w with
    | nil => exact False.elim (seed_nonempty M i w he)
    | cons b bs => exact h b bs
  simp only [form]
  have seed := generates_seed M i
  have blocks := seed.tail.reverse.expand block
  have middle := ((Generates.fixed pre).append blocks).append (seed.choose last)
  exact ⟨Generates.fixed l,middle,Generates.fixed r⟩

private theorem marked {f : List Bool → List Bool} (h : Generates f) :
    Generates (fun w => field (f w)) :=
  (h.expand (fun b => [false,b])).append (Generates.fixed [true])

/-- A printer for each word in spatial order and one for the whole packet.
The same four writers can be compiled under either execution model. -/
def PrintsThree (P : (List Bool → List Bool) → Prop) (f : List Bool → CA.Weak.Words) : Prop :=
  P (fun w => (f w).spatial.1) ∧ P (fun w => (f w).spatial.2.1) ∧
  P (fun w => (f w).spatial.2.2) ∧ P (fun w => packet (f w).spatial)

theorem PrintsThree.map {P Q : (List Bool → List Bool) → Prop} {f : List Bool → CA.Weak.Words}
    (h : PrintsThree P f) (compile : ∀ {g}, P g → Q g) : PrintsThree Q f :=
  ⟨compile h.1,compile h.2.1,compile h.2.2.1,compile h.2.2.2⟩

theorem printable_compact : PrintsThree Printable (fun w => CA.Weak.queueWords (inputSeed M i w)) := by
  obtain ⟨l,m,r⟩ := generates_layout M i CA.Weak.queueWords CA.Weak.PrintLayout.decomposition
  exact ⟨l.printable,m.printable,r.printable,
    ((marked l).append ((marked m).append (marked r))).printable⟩

#print axioms generates_right
#print axioms generates_seed
#print axioms generates_layout
end Detector.Loader
