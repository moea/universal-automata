import GateUniversal
import Literal
import FinitePattern

/-! A finite list of integer coordinates. The formula for a single
coordinate is often much cheaper to use than enumerating the square. -/
namespace CA.Strong
open Rule54Lean Tag SourceMachine Gate Gate.Node.System
variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

def cell : Config Bool := literal (word M z)
def sites : List (Int × Int) := Pattern.collect (extent M z) (cell M z)

theorem cell_correct : cell M z=encode M z := literal_eq _

theorem draw_sites : Gate.draw (sites M z)=encode M z := by
  rw [sites,cell_correct]
  exact Pattern.exact_pattern _ _ (Gate.Node.System.exterior M z)

#print axioms sites
#print axioms draw_sites
end CA.Strong
