import MemoryLower
import FieldCount
import RadiusLower
import InputWidth
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Shared proof roots for the resource bounds. The two installation
    audits separately check the site lists and the concrete radii. -/
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000

run_cmd do
  let names := #[
    ``CA.MemoryLower.gap, ``CA.MemoryLower.write_bound, ``CA.MemoryLower.nine_stride,
    ``CA.MemoryLower.nine_full, ``CA.MemoryLower.Controller.periodic,
    ``CA.MemoryLower.Controller.check, ``CA.MemoryLower.Controller.decide_hit,
    ``CA.MemoryLower.no_finite_reduction, ``CA.MemoryLower.no_clock,
    ``CA.MemoryLower.nine_clock, ``CA.MemoryLower.single_clock,
    ``CA.SerialLine.Stride.rigid, ``CA.SerialLine.Stride.minimum, ``CA.SerialLine.Stride.minimum_overlap,
    ``CA.SerialLine.Stride.attained, ``CA.SerialLine.Stride.overlap_attained, ``CA.SerialLine.Stride.optimal,
    ``CA.SerialLine.FieldCount.minimum, ``CA.SerialLine.FieldCount.attained,
    ``CA.SerialLine.FieldCount.actual, ``CA.SerialLine.FieldCount.pair_bound,
    ``CA.SerialLine.FieldCount.pair_bound_overlap,
    ``CA.RadiusLower.code_size, ``CA.RadiusLower.same_spec, ``CA.RadiusLower.first_spec,
    ``CA.RadiusLower.separate, ``CA.RadiusLower.capacity, ``CA.RadiusLower.diamond_size,
    ``CA.RadiusLower.cuts_size, ``CA.RadiusLower.bounds, ``CA.RadiusLower.budget,
    ``CA.RadiusLower.frame_size, ``CA.RadiusLower.queue_size, ``CA.RadiusLower.width_lower,
    ``CA.RadiusLower.width_exact, ``CA.RadiusLower.input_width]
  let env ← getEnv
  for n in names do
    unless (env.checked.get.find? n).isSome do throwError "Missing declaration {n}"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Resource bounds audited ({names.size} declarations) {s.axioms}"
