import Computability.FiniteStart
import Computability.Periodic
import Computability.Complete

/-! The public computability statements use only the standard Lean axioms. -/

open Lean CA.Effective

run_cmd do
  let env ← getEnv
  let roots := #[``eval_prim, ``exists_re, ``point_re, ``matches_prim, ``occurrence_re,
    ``draw_prim, ``dual_prim, ``origin_re, ``dual_origin_re, ``any_tick_re, ``dual_any_tick_re,
    ``patch_eq, ``periodic_prim, ``periodic_re,
    ``rule453_re, ``CEComplete.transfer, ``to_K, ``K_complete, ``complete_of_K]
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in result.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected computability axiom {ax}"
  IO.println s!"Checked {roots.size} computability roots with axioms {result.axioms}"
