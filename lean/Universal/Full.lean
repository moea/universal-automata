/- The four kinds in Section 6 and the seven extra kinds used by the compact construction. -/
import Universal.Street
namespace CA

/-- The kinds with a crossing. Inputs are main, other, in that order. -/
inductive Full where
  | cross | forkA | forkB | andA | andB | joinA | joinB | onlyA | onlyB | turnA | turnB
deriving DecidableEq

def Full.out : Kinds Full
  | .cross, a, b => (a, b)
  | .forkA, a, _ => (a, a)
  | .forkB, _, b => (b, b)
  | .andA, a, b => (a && b, b)
  | .andB, a, b => (a, a && b)
  | .joinA, a, b => (a || b, false)
  | .joinB, a, b => (false, a || b)
  | .onlyA, a, _ => (a, false)
  | .onlyB, _, b => (false, b)
  | .turnA, _, b => (b, false)
  | .turnB, a, _ => (false, a)

end CA
