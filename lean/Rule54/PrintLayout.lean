import Reduction
import LogspacePrinter

/-! The physical three-word output in increasing coordinate order.
Each bit of the reversed queue contributes one 2^26-bit block. Only
the last block (the head of the original queue) contains the pulse.
No enumeration of a period or of an entire block is needed here. -/
namespace CA.Weak.PrintLayout
open Rule54Lean Rule54
open Detector.Program (bank)

abbrev width : Nat := 67108864

/-- One record, with a 14-digit pulse replacing part of the final record. -/
def digits (final b : Bool) (k : Int) : Nibble :=
  if final ∧ 8388608 ≤ k ∧ k < 8388608 + Layout.pulse.length then
    Layout.atDigit Layout.pulse (k-8388608)
  else Layout.atDigit (Layout.record b) k

variable (cy : List Manifest.Word)

theorem data (u : List Bool) (j k : Int) (final b : Bool)
    (hj : 1 ≤ j) (hj' : j ≤ u.length) (hk : 0 ≤ k) (hk' : k < Layout.P)
    (hb : u[((u.length : Int)-j).toNat]? = some b)
    (hf : final = true ↔ j = u.length) :
    Layout.initial cy u (j*Layout.P+k) = digits final b k := by
  have phase : (j*Layout.P+k)/Layout.P = j := by simp only [Layout.P] at *; omega
  have offset : (j*Layout.P+k)%Layout.P = k := by simp only [Layout.P] at *; omega
  have pulse :
      (Layout.anchor u ≤ j*Layout.P+k ∧ j*Layout.P+k < Layout.anchor u + Layout.pulse.length) ↔
        (final ∧ 8388608 ≤ k ∧ k < 8388608 + Layout.pulse.length) := by
    rw [hf,Layout.pulse_length,Layout.anchor]
    simp only [Layout.P] at *
    omega
  simp only [Layout.initial,digits,phase,offset,if_neg (show ¬j ≤ 0 by omega),if_pos hj',hb,
    Option.getD_some,pulse]
  split
  · rename_i h
    rw [show j*Layout.P+k-Layout.anchor u = k-8388608 by
          have := hf.mp h.1
          unfold Layout.anchor Layout.P
          omega]
  · rfl

def part (a : Int → Bool) (x : Int) (n : Nat) : List Bool :=
  List.ofFn fun i : Fin n => a (x+i.val)

def block (final b : Bool) : List Bool := part (ungroup (digits final b)) 0 width

theorem block_length (final b : Bool) : (block final b).length = width := by
  rw [block,part,List.length_ofFn]

private theorem part_add (a : Int → Bool) (x : Int) (m n : Nat) :
    part a x (m+n) = part a x m ++ part a (x+m) n := by
  unfold part
  rw [List.ofFn_add]
  simp only [Fin.coe_castLE,Fin.natAdd,Int.natCast_add,Int.add_assoc]

private theorem chunk (u : List Bool) (j : Int) (final b : Bool)
    (hj : 1 ≤ j) (hj' : j ≤ u.length) (hb : u[((u.length : Int)-j).toNat]? = some b)
    (hf : final = true ↔ j = u.length) :
    part (Layout.bit cy u) (4*(j*Layout.P)) width = block final b := by
  unfold block part
  apply congrArg List.ofFn
  funext i
  have hi : i.val < 67108864 := i.isLt
  unfold Layout.bit ungroup
  rw [Int.zero_add,
    show (4*(j*Layout.P)+i.val)/4 = j*Layout.P+i.val/4 by omega,
    show (4*(j*Layout.P)+i.val)%4 = i.val%4 by omega,
    data cy u j _ final b hj hj' (by omega) (by unfold Layout.P; omega) hb hf]

/-- The seed is written backwards. Starting just after the reversed suffix
`w`, read the next `v.length` blocks without reaching the pulse. -/
private theorem ordinary (b : Bool) (v w : List Bool) :
    part (Layout.bit cy (b :: (v.reverse ++ w))) (4*(((w.length : Int)+1)*Layout.P))
      (v.length*width) = v.flatMap (block false) := by
  induction v generalizing w with
  | nil => rw [List.length_nil,Nat.zero_mul,part,List.ofFn_zero,List.flatMap_nil]
  | cons a v ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.succ_mul,
      Nat.add_comm,part_add,List.flatMap_cons]
    have len : (b :: (v.reverse ++ a::w)).length = v.length+w.length+2 := by simp; omega
    have left := chunk cy (b :: (v.reverse ++ a::w)) ((w.length:Int)+1) false a
      (by omega) (by omega) (by
        rw [show (((b :: (v.reverse ++ a::w)).length:Int)-((w.length:Int)+1)).toNat =
              v.reverse.length+1 by rw [List.length_reverse]; omega,
          List.getElem?_cons_succ,List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self,List.getElem?_cons_zero]) (by simp only [Bool.false_eq_true,false_iff]; omega)
    rw [left, show 4*(((w.length : Int)+1)*Layout.P)+width =
        4*((((a::w).length : Int)+1)*Layout.P) by
        rw [List.length_cons]; unfold width Layout.P; omega, ih (a::w)]

/-- The initial period contributes every bit of block zero after its
first nibble. The first nibble belongs to the stored left period. -/
def lead := part (ungroup (Layout.leftRef cy)) 4 (width-4)

private theorem first (b : Bool) (bs : List Bool) :
    part (Layout.bit cy (b::bs)) 4 (width-4) = lead cy := by
  unfold lead part
  apply congrArg List.ofFn
  funext i
  have hi : i.val < 67108864-4 := i.isLt
  have before : ¬ (Layout.anchor (b::bs) ≤ (4+(i.val:Int))/4 ∧
      (4+(i.val:Int))/4 < Layout.anchor (b::bs) + Layout.pulse.length) := by
    rw [Layout.anchor,List.length_cons]; unfold Layout.P; omega
  have left : (4+(i.val:Int))/4/Layout.P ≤ 0 := by unfold Layout.P; omega
  simp only [Layout.bit,ungroup,Layout.initial,Layout.leftRef,if_neg before,if_pos left]

private theorem middle (b : Bool) (bs : List Bool) :
    part (Layout.bit cy (b::bs)) 4 (4*((((b::bs).length:Int)+1)*Layout.P)-4).toNat =
      lead cy ++ bs.reverse.flatMap (block false) ++ block true b := by
  have h := ordinary cy b bs.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,
    Int.natCast_zero,Int.zero_add] at h
  rw [show (4*((((b::bs).length:Int)+1)*Layout.P)-4).toNat =
      (width-4+bs.length*width)+width by
      rw [List.length_cons]; unfold width Layout.P; omega,
    part_add,part_add,first,show 4+((width-4:Nat):Int) = 4*(1*Layout.P) by decide,h]
  rw [show 4+((width-4+bs.length*width:Nat):Int) = 4*(((b::bs).length:Int)*Layout.P) by
       rw [List.length_cons]; unfold width Layout.P; omega]
  have hb : (b::bs)[((((b::bs).length:Int))-((b::bs).length:Int)).toNat]? = some b := by
    rw [Int.sub_self]; rfl
  rw [chunk cy (b::bs) _ true b (by rw [List.length_cons]; omega) (by omega) hb (by simp)]

def left (n : Nat) :=
  (List.ofFn fun i : Fin n => ungroup (Layout.leftRef cy) (3-i.val)).reverse

def right (n : Nat) := part (ungroup Layout.rightRef) 0 n

private theorem beginning (u : List Bool) (n : Nat) :
    (List.ofFn fun i : Fin n => Layout.bit cy u (3-i.val)).reverse = left cy n := by
  unfold left
  apply congrArg List.reverse
  apply congrArg List.ofFn
  funext i
  rw [Layout.bit,ungroup,ungroup,Layout.left_agrees _ _ _ (by omega)]

private theorem ending (u : List Bool) (n : Nat) :
    part (Layout.bit cy u) (4+((4*(((u.length:Int)+1)*Layout.P)-4).toNat:Int)) n = right n := by
  unfold right part
  apply congrArg List.ofFn
  funext i
  rw [Int.zero_add,show 4+((4*(((u.length:Int)+1)*Layout.P)-4).toNat:Int) =
      4*(((u.length:Int)+1)*Layout.P) by unfold Layout.P; omega]
  unfold Layout.bit ungroup
  rw [Layout.right_agrees _ _ _ (by omega)]
  unfold Layout.rightRef
  rw [show (4*(((u.length:Int)+1)*Layout.P)+i.val)/4%Layout.P =
        (i.val:Int)/4%Layout.P by unfold Layout.P; omega,
      show (4*(((u.length:Int)+1)*Layout.P)+i.val)%4 = (i.val:Int)%4 by omega]

/-- The two period lengths can be supplied symbolically. This keeps
the proof independent of the station program and its offset. -/
theorem spatial (b : Bool) (bs : List Bool) (l r : Nat) :
    let u := b::bs
    let a := Layout.bit cy u
    let m := (4*(((u.length:Int)+1)*Layout.P)-4).toNat
    Words.spatial ⟨l,m,r,fun i => a (3-i.val),fun i => a (4+i.val),fun i => a (4+(m:Int)+i.val)⟩ =
      (left cy (l+1), lead cy ++ bs.reverse.flatMap (block false) ++ block true b, right (r+1)) :=
  by
    apply Prod.ext
    · exact beginning cy (b::bs) (l+1)
    · apply Prod.ext
      · exact middle cy b bs
      · exact ending cy (b::bs) (r+1)

theorem decomposition :
    ∃ (l pre r : List Bool) (f last : Bool → List Bool), ∀ (b : Bool) (bs : List Bool),
      (queueWords (b::bs)).spatial = (l, pre ++ bs.reverse.flatMap f ++ last b, r) := by
  let n := (4*(bank.offset 396 * Layout.P)).toNat-1
  let m := (4*Layout.P).toNat-1
  exact ⟨left bank.cycle (n+1),lead bank.cycle,right (m+1),block false,block true,
    fun b bs => spatial bank.cycle b bs n m⟩

end CA.Weak.PrintLayout
