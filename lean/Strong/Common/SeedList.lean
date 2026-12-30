import GateUniversal
import Literal
import FinitePattern

/-! Split the finite start into the fixed hardware and the variable
input packets. No traversal of the input-dependent enclosing box is needed. -/
namespace CA.Gate.Node.System
open Assembly
def foundation : Scene := fun x y => panel x y || Start.clock x y || Fast.wires x y

/-- The only square enumeration is independent of the input. -/
def fixedSites := Pattern.collect (2^160) foundation
theorem fixed_correct : draw fixedSites = foundation := by
  apply Pattern.exact_pattern
  intro x y far
  simp only [foundation,panel_eq,Fast.wires_eq,Row.boundary Row.trial _ _ far,
    Start.clock_boundary _ _ far, Start.wires_boundary _ _ far,Bool.or_false]

def shotAt (w : Loader.Word) (j : Loader.Index) (i : Nat) : Sites :=
  pose (alongLine (Loader.anchor (translate 1) j) .Y
    (-16-((w.T+3*i : Nat):Int)*Fabric.Q)) .Y H

/-- Place one packet at each nonzero loader letter. -/
def packets (w : Loader.Word) : Sites :=
  (List.finRange 10).flatMap fun j =>
    ((List.range w.width).filter fun i => w.letter i j).flatMap (shotAt w j)

theorem load_correct (w : Loader.Word) : draw (packets w) = Start.load w := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [Start.load,packets,shotAt,draw,List.mem_flatMap,List.mem_filter,List.any_eq_true,
    decide_eq_true_eq,Bool.and_eq_true,and_assoc]

def sparseSites (w : Loader.Word) := fixedSites ++ packets w
theorem sparse_correct (w : Loader.Word) : draw (sparseSites w) = physical w := by
  rw [←literal_eq]
  have e (a b : Sites) : draw (a ++ b) = fun x y => draw a x y || draw b x y := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    simp [draw]
  rw [sparseSites,e,fixed_correct,load_correct]
  funext x y
  simp only [literal,foundation,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]
#print axioms sparseSites
#print axioms sparse_correct
end CA.Gate.Node.System

/-! For compiler output, enumerate just the five potentially nonempty lanes. -/
namespace CA.Loader.Smaller
open Rule54Lean Tag SourceMachine U15Universal
variable {n : Nat} (M : Machine (Fin n)) (z : Fin n × Tape)

theorem constant_header :
    (compiled M z).state = 0 ∧ (compiled M z).scan = false :=
  ⟨rfl,rfl⟩

theorem empty_letters (i : Nat) :
    let l := (compiled M z).letter i
    (l 1,l 2,l 3,l 4,l 5) = (false,false,false,false,false) := by
  simp [Word.letter,(constant_header M z).1,(constant_header M z).2]

open Gate Gate.Node.System

def compressed (w : Word) : Sites :=
  let I := List.range w.width
  shotAt w 0 0 ++ I.flatMap (shotAt w 6) ++ shotAt w 7 (w.width-1) ++
    (I.filter w.left.testBit).flatMap (shotAt w 8) ++
    (I.filter w.right.testBit).flatMap (shotAt w 9)

private theorem pickHead (n : Nat) (h : 0 < n) :
    ((List.range n).filter fun i => decide (i=0)) = [0] := by
  cases n with
  | zero => omega
  | succ n => simp [List.range_succ_eq_map,List.filter_map,Function.comp_def]

private theorem pickLast (n : Nat) (h : 0 < n) :
    ((List.range n).filter fun i => decide (i+1=n)) = [n-1] := by
  cases n with
  | zero => omega
  | succ n =>
    have h : (List.range n).filter (fun i => decide (i = n)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      simp at hi
      simp [Nat.ne_of_lt hi]
    simp [List.range_succ,List.filter_append,h]

private theorem expand_lanes (w : Word) (state : w.state=0) (scan : w.scan=false)
    (out : Index → Nat → Sites) :
    ((List.finRange 10).flatMap fun j => ((List.range w.width).filter fun i => w.letter i j).flatMap (out j)) =
    (let I := List.range w.width
     out 0 0 ++ I.flatMap (out 6) ++ out 7 (w.width-1) ++
       (I.filter w.left.testBit).flatMap (out 8) ++
       (I.filter w.right.testBit).flatMap (out 9)) := by
  rw [show List.finRange 10=[0,1,2,3,4,5,6,7,8,9] by rfl]
  simp only [List.flatMap_cons,List.flatMap_nil]
  have no : (List.range w.width).filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  have yes : (List.range w.width).filter (fun _ => true) = List.range w.width := List.filter_eq_self.mpr (by simp)
  simp [no,yes,Word.letter,scan,state,pickHead _ w.nonempty,
      pickLast _ w.nonempty,List.append_assoc]

theorem packets_eq (w : Word) (state : w.state=0) (scan : w.scan=false) :
    packets w = compressed w := expand_lanes w state scan (shotAt w)

def ones (width a : Nat) := ((List.range width).filter a.testBit).length

private theorem shots_length (w : Word) (j : Index) (xs : List Nat) :
    (xs.flatMap (shotAt w j)).length = 7 * xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have h : (shotAt w j i).length = 7 := by rfl
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons]
    omega

theorem compressed_count (w : Word) :
    (compressed w).length =
      7 * (w.width + 2 + ones w.width w.left + ones w.width w.right) := by
  have h (j : Index) (i : Nat) : (shotAt w j i).length = 7 := by rfl
  simp only [compressed,List.length_append,shots_length,h,List.length_range,ones]
  omega

theorem packet_count {n : Nat} (M : Machine (Fin n)) (z : Fin n × Tape) :
    let w := compiled M z
    (packets w).length = 7 * (w.width + 2 + ones w.width w.left + ones w.width w.right) ∧
    (packets w).length ≤ 7 * (3*w.width + 2) := by
  intro w
  rw [packets_eq w (constant_header M z).1 (constant_header M z).2,compressed_count]
  have h (a : Nat) : ones w.width a ≤ w.width := by
    unfold ones
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have := h w.left
  have := h w.right
  omega
#print axioms packet_count
end CA.Loader.Smaller

namespace CA.Strong
open Rule54Lean Tag SourceMachine Gate Gate.Node.System
variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

def cell : Config Bool := literal (word M z)
def sites : List (Int × Int) := fixedSites ++ Loader.Smaller.compressed (word M z)

theorem sites_eq : sites M z = sparseSites (word M z) := by
  change fixedSites ++ Loader.Smaller.compressed (Loader.compiled M z) =
    fixedSites ++ packets (Loader.compiled M z)
  rw [Loader.Smaller.packets_eq _ (Loader.Smaller.constant_header M z).1
    (Loader.Smaller.constant_header M z).2]

theorem cell_correct : cell M z=encode M z := literal_eq _

theorem draw_sites : Gate.draw (sites M z)=encode M z := by
  rw [sites_eq]
  exact sparse_correct (word M z)

#print axioms sites
#print axioms draw_sites
end CA.Strong
