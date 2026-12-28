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
  simp only [foundation,panel_eq,Fast.wires_eq,Row.boundary _ _ far,
    Start.clock_boundary _ _ far, Start.wires_boundary _ _ far,Bool.or_false]

/-- Place one packet at each nonzero loader letter. -/
def packets (w : Loader.Word) : Sites :=
  (List.finRange 10).flatMap fun j =>
    ((List.range w.width).filter fun i => w.letter i j).flatMap fun i =>
      pose (alongLine (Loader.anchor (translate 1) j) .Y
          (-16-((w.T+3*i : Nat):Int)*Fabric.Q)) .Y H

theorem load_correct (w : Loader.Word) : draw (packets w) = Start.load w := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [Start.load, packets,draw,List.mem_flatMap,List.mem_filter,List.any_eq_true,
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

namespace CA.Strong
open Rule54Lean Tag SourceMachine Gate Gate.Node.System
variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

def cell : Config Bool := literal (word M z)
def sites : List (Int × Int) := sparseSites (word M z)

theorem cell_correct : cell M z=encode M z := literal_eq _

theorem draw_sites : Gate.draw (sites M z)=encode M z :=
  sparse_correct (word M z)

#print axioms sites
#print axioms draw_sites
end CA.Strong
