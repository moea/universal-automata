import Strong

/-! Import the public library alone. The two observers below use different
hosts, layouts, polarities and sampling schedules on the same source input. -/
open CA CA.Gate CA.Strong Rule54Lean Tag SourceMachine

example {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape) :
    (∃ t, run 453 t (draw (sites .nine .r453 M z)) 0 0 = true) ↔
    (∃ t, run 1227 (2*t) (neg (draw (sites .serial .r461 M z))) 0 0 = false) :=
  (correct .nine .r453 M z).anyTick.symm.trans (correct .serial .r461 M z).evenDual

example {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape) :
    (∃ t, run 461 (2*t) (draw (sites .nine .r461 M z)) 0 0 = true) ↔
    (∃ t, run 1739 t (neg (draw (sites .serial .r453 M z))) 0 0 = false) :=
  (correct .nine .r461 M z).even.symm.trans (correct .serial .r453 M z).anyTickDual

example (bits : List Bool) :
    Weak.InstanceBinary.haltingCode bits ↔
    ∃ t, run 453 t (draw (binarySites .nine .r453 bits)) 0 0 = true :=
  (binary .nine .r453 bits).anyTick

-- One spacing and one prefix, with no restriction on the translation or time.
example : ∃ L : Int, 0 < L ∧ ∃ m : Sites, ∀ bits : List Bool,
    Weak.InstanceBinary.haltingCode bits ↔
    ∃ t, MarkerHit 1739 L false (neg (draw (m ++ binarySites .serial .r453 bits))) t := by
  obtain ⟨L,pos,_,hosts⟩ := marker
  obtain ⟨m,works⟩ := hosts .r453
  exact ⟨L,pos,m,fun bits => (marker_binary works bits).dual⟩

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000

run_cmd do
  let env ← getEnv
  let data := #[``CA.Strong.sites, ``CA.Strong.binarySites]
  let (_, encoder) := ((data.forM CollectAxioms.collect).run env).run {}
  for ax in encoder.axioms do
    unless #[``propext, ``Quot.sound].contains ax do
      throwError "Unexpected encoder axiom {ax}"
  let results := #[``CA.Strong.correct, ``CA.Strong.binary, ``CA.Strong.marker_large,
    ``CA.Strong.marker, ``CA.Strong.marker_binary]
  let (_, proof) := ((results.forM CollectAxioms.collect).run env).run {}
  for ax in proof.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected proof axiom {ax}"
  IO.println s!"All four reductions checked. Encoder {encoder.axioms}, proof {proof.axioms}"
