import StrongPair
import Together
import NoLast
import Flight
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Traverse both the data constructors and the complete proof roots
in the kernel environment. Fail the build on any unexpected axiom. -/
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000

run_cmd do
  let names := #[``CA.Gate.Flight.unique, ``CA.Loader.Smaller.packet_count,
    ``CA.Strong.cell_correct, ``CA.Strong.sites_eq,
    ``Stream15.NoLast.extended,
    ``CA.Together.clock, ``CA.Together.prefixQuiet, ``CA.Together.data,
    ``CA.Together.blank, ``CA.Together.timing, ``CA.OnePort.port_read,
    ``CA.OneLine.port_read, ``CA.Gate.Node.System.load_correct,
    ``CA.Strong.cell, ``CA.Strong.sites, ``CA.Strong.draw_sites,
    ``CA.Gate.Node.System.exterior, ``CA.Gate.Node.System.starts,
    ``CA.Gate.Node.System.strong, ``CA.Gate.Node.System.strong1739,
    ``CA.Strong.rule453, ``CA.Strong.rule1739]
  let env ← getEnv
  let data := #[``CA.Strong.cell, ``CA.Strong.sites, ``CA.Gate.Node.System.extent]
  let (_, constructors) := ((data.forM CollectAxioms.collect).run env).run {}
  for ax in constructors.axioms do
    unless #[``propext, ``Quot.sound].contains ax do
      throwError "Unexpected encoder axiom {ax}"
  IO.println s!"Encoder axioms {constructors.axioms}"
  for n in names do
    unless (env.checked.get.find? n).isSome do throwError "Missing declaration {n}"
    IO.println s!"Auditing {n}"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Combined axioms {s.axioms}"

#check CA.Strong.rule453
#check CA.Strong.rule1739
