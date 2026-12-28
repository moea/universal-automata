import Universal
import TheoremA
import TheoremD
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Check the headline results together. The Rule 54 and finite-start
proofs have separate audits in their respective Lean 4.23 builds. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let roots := #[
    ``CA.theorem_A_all, ``CA.table_A, ``CA.banks_binary_exact,
    ``CA.theorem_B, ``CA.theorem_B_independent,
    ``CA.banks_signal_rules, ``CA.wide_signal_rules, ``CA.two_phase_rules,
    ``CA.absorber, ``CA.planar_universal, ``CA.planar_binary_exact,
    ``CA.Clock.Compiled.bound, ``CA.Clock.Compiled.binary_budget,
    ``CA.Radius42.bound, ``CA.Radius42.binary,
    ``CA.SmallStreet.small_universal, ``CA.SmallStreet.universal64,
    ``CA.SmallStreet.noSingleKind, ``CA.SmallStreet.Four.universal_four,
    ``CA.SmallStreet.Six.universal_six, ``CA.TileSet.runs_U,
    ``CA.theorem_D, ``CA.table_D, ``CA.tableD_rules, ``CA.tableD_delay,
    ``CA.Stripe.rule81, ``CA.Stripe.rule1887, ``CA.Stripe.rule81_54, ``CA.Stripe.rule1887_54,
    ``CA.freezing_no_shifted_switching, ``CA.freezing_not_intrinsically_universal]
  for root in roots do
    let axioms ← collectAxioms root
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {root}"
  IO.println s!"Audited {roots.size} declarations in the main project."
