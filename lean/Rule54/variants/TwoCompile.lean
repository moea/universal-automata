import LogspaceWriters
import LogspaceSize
import PrintLayout

/-!
Writers for the three physical words and their binary serialization, for the
seed that loads both counters. This module replaces LogspaceCompile in the
`loader2` replay. The source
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

private theorem packed (x1 x2 y : List Bool) :
    Weighted.encode (Weighted.seed (start x1 x2 y 0 0)) =
      realCode [18,19] ++ x1.flatMap pairCode ++ realCode ([86,57] ++ [0,0]) ++
        x2.flatMap pairCode ++ realCode [60,57] ++ y.flatMap pairCode ++
        Weighted.encode (List.replicate 3 (Weighted.Token.pad 4)) := by
  unfold pairCode
  simp only [Weighted.encode,Weighted.seed,start,source,realCode,List.map_append,
    List.flatMap_append,List.flatMap_map,List.flatMap_assoc,List.append_assoc,
    show Tag.copies 0 ([39,40] : List Code) = [] from rfl,
    show Tag.copies 0 ([78,79] : List Code) = [] from rfl,List.nil_append]

/-- Trailing zeros do not change the digits. -/
private theorem digit_zeros (a zs : List Bool) (hz : ∀ x ∈ zs, x = false) :
    digit (a ++ zs) = digit a := by
  funext j
  unfold digit
  by_cases h : j < a.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt h), List.getElem?_eq_none (Nat.le_of_not_lt h)]
    cases e : zs[j - a.length]? with
    | none => rfl
    | some x => rw [hz x (List.mem_of_getElem? e)]; rfl

/-- All streams are computed from repeated indexed reads of the two tape
rays. Each ray is padded with zeros to the common length, so that the four
streams have the same width. -/
theorem generates_seed : Generates (inputSeed M i) := by
  let left := machineLeft M
  let pads := Weighted.encode (List.replicate 3 (Weighted.Token.pad 4))
  let tape := fun w => (initialTape M (i,inputTape w)).right
  let gl := fun w => left ++ (tape w).flatMap (fun _ => [false])
  let gr := fun w => tape w ++ List.replicate left.length false
  have hgl : Generates gl :=
    (Generates.fixed left).append ((generates_right M i).expand (fun _ => [false]))
  have hgr : Generates gr :=
    (generates_right M i).append (Generates.fixed (List.replicate left.length false))
  have dl (w : List Bool) : digit (gl w) = digit left :=
    digit_zeros _ _ (by
      intro x hx
      obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hx
      simpa using h)
  have dr (w : List Bool) : digit (gr w) = digit (tape w) :=
    digit_zeros _ _ (fun x hx => (List.mem_replicate.mp hx).2)
  have ll (w : List Bool) : (gl w).length = left.length + (tape w).length := by
    have e : ∀ v : List Bool, (v.flatMap (fun _ => [false])).length = v.length := by
      intro v
      induction v with
      | nil => rfl
      | cons _ v ih => simp [List.flatMap_cons, ih]
    simp only [gl,List.length_append,e]
  have lr (w : List Bool) : (gr w).length = left.length + (tape w).length := by
    simp only [gr,List.length_append,List.length_replicate]
    omega
  have form : inputSeed M i = fun w =>
      realCode [18,19] ++
        (segment (fun j => if false then !(pascal (digit (gl w)) j) else pascal (digit (gl w)) j)
          0 (roundUp (gl w).length)).flatMap pairCode ++
        realCode ([86,57] ++ [0,0]) ++
        (segment (fun j => if false then !(pascal (digit (gl w)) j) else pascal (digit (gl w)) j)
            0 (roundUp (gl w).length) ++
          segment (fun j => if false then !(pascal (digit (gr w)) j) else pascal (digit (gr w)) j)
            0 (roundUp (gr w).length)).flatMap pairCode ++
        realCode [60,57] ++
        (segment (fun j => if true then !(pascal (digit (gr w)) j) else pascal (digit (gr w)) j)
          0 (roundUp (gr w).length)).flatMap pairCode ++ pads := by
    funext w
    have hl : (initialTape M (i,inputTape w)).left = left := left_fixed M _
    have hN : 2^(width (initialTape M (i,inputTape w))) =
        roundUp (left.length + (tape w).length) := by
      unfold width roundUp
      rw [hl]
    rw [dl,dr,ll,lr]
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [inputSeed,compact,planned]
    rw [hN,hl,packed]
  rw [form]
  have a := (hgl.stream false).expand pairCode
  have b := ((hgl.stream false).append (hgr.stream false)).expand pairCode
  have c := (hgr.stream true).expand pairCode
  exact ((((((Generates.fixed (realCode [18,19])).append a).append
    (Generates.fixed (realCode ([86,57] ++ [0,0])))).append b).append
    (Generates.fixed (realCode [60,57]))).append c).append (Generates.fixed pads)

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
