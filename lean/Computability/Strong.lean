import Computability.Reductions
import Computability.Parse
import Computability.Entries
import Computability.Queue
import Computability.Periodic

/-! # Complete origin tests and the serialized reduction

Importing this file gives both the direct reduction from K and the
reduction on arbitrary binary strings. Neither has any effectiveness
hypotheses. The time and space needed by an implementation are separate
questions. -/

namespace CA.Effective
open Gate Strong Weak.InstanceBinary Rule54Lean U15Universal

theorem haltingCode_complete : CEComplete haltingCode :=
  K_complete.transfer haltingCode_re haltingCode_hard

/-- The exact U15 compiler, now with the state count, table, initial
state, head bit and both tape lists all varying. -/
theorem raw_compiler_prim : Primrec (fun v : Raw.Input =>
    let z := Raw.toInstance v
    let c := compile z.machine 0 (z.state,z.tape)
    (c.left,c.right)) := by
  have hProg : Primrec (fun v : Raw.Input =>
      let z := Raw.toInstance v
      (compile z.machine 0 (z.state,z.tape)).left) := by
    simp only [Raw.toInstance, compile, U15BiTag.state, U15Layout.canonical,
      U15Interpreter.projectU, U15Index.F, List.replicate_zero, List.append_nil]
    exact (program_prim.comp entries_prim).comp Primrec.fst
  exact hProg.pair queue_prim

/-- Includes the specified nonhalting fallback on malformed inputs.
Equality here is of ordered lists, before passing to the drawn plane. -/
theorem binarySites_prim (l : Layout) (h : Host) : Primrec (binarySites l h) := by
  obtain ⟨f,hf,he⟩ := sites_prim l h
  refine (hf.comp (raw_compiler_prim.comp Raw.parse_prim)).of_eq ?_
  intro xs
  dsimp only
  rw [Raw.parse_correct]
  exact he _ _

/-- The encoded instance is the same for the two schedules and their
colour exchanges, including the first-hit guarantee. -/
theorem serialized_reduction (l : Layout) (h : Host) :
    Computable (binarySites l h) ∧
    ∀ xs, Reduction h.number h.exchange (binarySites l h xs) (haltingCode xs) :=
  ⟨(binarySites_prim l h).to_comp, binary l h⟩

end CA.Effective

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000

run_cmd do
  let roots := #[``CA.Effective.haltingCode_hard, ``CA.Effective.haltingCode_complete,
    ``CA.Effective.fixed_machine, ``CA.Effective.tape_sites_prim,
    ``CA.Effective.site_reduction, ``CA.Effective.complete_for,
    ``CA.Effective.rule453_complete, ``CA.Effective.rule461_complete,
    ``CA.Effective.raw_compiler_prim, ``CA.Effective.Raw.parse_correct,
    ``CA.Effective.binarySites_prim, ``CA.Effective.serialized_reduction,
    ``CA.Effective.periodic_re]
  let (_, proof) := ((roots.forM CollectAxioms.collect).run (← getEnv)).run {}
  for ax in proof.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Checked {roots.size} finite-start and occurrence roots with axioms {proof.axioms}"
