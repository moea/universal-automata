import CommonWord
import Variant.CommonWord
import PlanarLogspace
import Lean.Util.CollectAxioms

#check CA.Weak.Planar.Both
#check CA.Weak.Planar.bound
#check CA.Weak.Planar.finite_bound
#check CA.Weak.Planar.Filled
#check CA.Weak.Planar.pair_exact
#check CA.Weak.Planar.filled_bound
#check CA.Weak.Planar.filled_finite_bound

namespace Detector.BankModel

/-- The original and compact banks agree on the probes and on the word
with one extra bit at each end. For reflected circuits, `Alignment.display`
uses `displays_padded` to obtain one more bit on the left from the compact bank. -/
theorem same_observers :
    Unrestricted.Short.probes = Compact.Detector.Unrestricted.Short.probes ∧
    ∀ i : Int, Literal.first - 1 ≤ i → i ≤ Literal.last + 1 →
      Unrestricted.word i = Compact.Detector.Unrestricted.word i := by
  constructor
  · exact Unrestricted.bank_implementation.samples.trans
      Compact.Detector.Unrestricted.bank_implementation.samples.symm
  · intro i l r
    exact (Unrestricted.padded_literal i l r).trans
      (Compact.Detector.Unrestricted.padded_literal i l r).symm

end Detector.BankModel

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000
run_cmd do
  let names := #[
    ``Detector.BankModel.same_observers, ``Compact.Detector.Unrestricted.bank_implementation,
    ``Compact.Detector.Program.offsets, ``Compact.Detector.Program.coordinate,
    ``Compact.Alignment.source, ``Compact.Alignment.printed,
    ``Compact.Alignment.printed_display, ``Compact.Alignment.valid,
    ``CA.Weak.Planar.window, ``CA.Weak.Planar.intrinsic, ``CA.Weak.Planar.pair,
    ``CA.Weak.Planar.window_filled, ``CA.Weak.Planar.intrinsic_filled, ``CA.Weak.Planar.pair_filled,
    ``CA.Weak.Planar.pair_exact, ``CA.Weak.ObserverCounts.cumulative,
    ``CA.Weak.Planar.filled_bound, ``CA.Weak.Planar.filled_finite_bound,
    ``CA.Weak.Planar.bound, ``CA.Weak.Planar.finite_bound]
  let (_, s) := ((names.forM CollectAxioms.collect).run (← getEnv)).run {}
  for ax in s.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Planar axioms: {s.axioms}"
