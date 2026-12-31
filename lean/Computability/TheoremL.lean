import PlanarPrinter
import Computability.Interpreter
import Lean.Util.CollectAxioms

/-! # Pattern occurrence, Theorem L

One fixed binary interpreter changes the quantifier order from a printer
per source table to a printer per host. The only variable-length part of
its input code is the sequence of fixed-width blocks for the original
bits. Neither parsing nor running the interpreter is charged to the
printer. Its halting domain is precisely InstanceBinary.haltingCode.
-/
namespace CA.Weak.Literal
open InstanceBinary Detector.Loader

/-- The tape convention used by the stack-machine compiler agrees even
on the empty word with that used by the Rule 54 and alarm printers. -/
private theorem sameTape (xs : Bits) : Effective.inputTape xs = inputTape xs := by
  cases xs <;> rfl

theorem OnTapesAt.uniformAt {k : ℕ} {fixed : Prop} {r : Rule} (h : OnTapesAt k fixed r) :
    TheoremLAt k fixed r := by
  obtain ⟨n,M,i,_,pre,block,_,_,_,correct⟩ := Effective.fixed_interpreter
  apply serializedAt M i (fun xs => pre ++ xs.flatMap block)
    ((Generates.fixed pre).append (Generates.input.expand block)) _ h
  intro xs
  rw [correct, sameTape]
  rfl

theorem OnTapes.uniform {fixed : Prop} {r : Rule} (h : OnTapes fixed r) :
    TheoremL fixed r := by
  obtain ⟨k,p⟩ := h
  exact ⟨k,p.uniformAt⟩

/-- For every entry of the census the sparse test uses exactly k
distinct physical coordinates. The same printed start also supports
the aligned triple and the square, including on the exchanged host. -/
theorem literal_pair_exact {m k : ℕ} (mem : (m,k) ∈ ObserverCounts.sizes) :
    TheoremLAt k (m ∈ Detector.Counts.bandStarts) (Rule.ofNat m) ∧
    TheoremLAt k (m ∈ Detector.Counts.bandStarts) (Rule.ofNat m).exch := by
  obtain ⟨j,hj,a,b⟩ := pair_size (ObserverCounts.mem mem).1
  exact ObserverCounts.single hj mem ▸ And.intro a.uniformAt b.uniformAt

/-- At most ten distinct sparse sites on the very plane printed for
the horizontal grid test and the filled square, including exchanges. -/
theorem literal_ten :
    BoundFor (fun r => ∃ k ≤ 10, TheoremLAt k False r) (ObserverCounts.atMost 10) 334 648 := by
  refine BoundFor.sublist ?_ ObserverCounts.ten_counts ?_
  · intro m hm
    obtain ⟨_,_,mem⟩ := ObserverCounts.witness hm
    exact (ObserverCounts.mem mem).1
  · intro m hm
    obtain ⟨k,le,mem⟩ := ObserverCounts.witness hm
    obtain ⟨a,b⟩ := literal_pair_exact mem
    have drop {r} (t : TheoremLAt k (m ∈ Detector.Counts.bandStarts) r) : TheoremLAt k False r := by
      obtain ⟨o,c,len,tiles,_,obs⟩ := t
      exact ⟨o,c,len,tiles,False.elim,obs⟩
    exact ⟨⟨k,le,drop a⟩,⟨k,le,drop b⟩⟩

/-- The printer, observer triple, and where applicable the change
bitmap are simultaneous witnesses for each member of an exchange pair. -/
theorem literal_pair {m : ℕ} (hm : m ∈ allRules) :
    TheoremL (m ∈ Detector.Counts.bandStarts) (Rule.ofNat m) ∧
    TheoremL (m ∈ Detector.Counts.bandStarts) (Rule.ofNat m).exch := by
  obtain ⟨a,b⟩ := pair hm
  exact ⟨a.uniform,b.uniform⟩

theorem literal_bound : BoundFor (TheoremL False) allRules 335 650 := by
  apply BoundFor.all
  intro m hm
  obtain ⟨a,b⟩ := pair hm
  exact ⟨(a.weaken False.elim).uniform,(b.weaken False.elim).uniform⟩

theorem literal_finite_bound :
    BoundFor (TheoremL True) Detector.Counts.bandStarts 82 152 := by
  obtain ⟨_,_,_,len,num,nodup,unique,subset,_⟩ := Detector.Counts.band_count
  apply BoundFor.sublist subset ⟨len,nodup,num,unique⟩
  intro m hm
  obtain ⟨a,b⟩ := pair (subset m hm)
  exact ⟨(a.weaken (fun _ => hm)).uniform,(b.weaken (fun _ => hm)).uniform⟩

/-- Literal logspace output on all binary strings, with three fixed
halting tests on the same plane and a fixed reference for the second list. -/
theorem theorem_L :
    BoundFor (TheoremL False) allRules 335 650 ∧
    BoundFor (TheoremL True) Detector.Counts.bandStarts 82 152 :=
  ⟨literal_bound,literal_finite_bound⟩

end CA.Weak.Literal

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000
run_cmd do
  let roots := #[``CA.Effective.fixed_interpreter,
    ``Detector.Loader.Generates.comp, ``Detector.Loader.Generates.tabulate,
    ``CA.Weak.Rectangles.Window.layout, ``CA.Weak.Rectangles.Window.represents,
    ``CA.Weak.Rectangles.Window.generates, ``CA.Weak.Literal.changePrinter,
    ``CA.Weak.Literal.chart_distinct, ``CA.Weak.Literal.literal_pair_exact, ``CA.Weak.Literal.literal_ten,
    ``CA.Weak.Literal.intrinsic, ``CA.Weak.Literal.pair, ``CA.Weak.Literal.serialized,
    ``CA.Weak.Literal.OnTapes.uniform, ``CA.Weak.Literal.literal_pair,
    ``CA.Weak.Literal.literal_bound, ``CA.Weak.Literal.literal_finite_bound,
    ``CA.Weak.Literal.theorem_L]
  let (_, proof) := ((roots.forM CollectAxioms.collect).run (← getEnv)).run {}
  for ax in proof.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected Theorem L axiom {ax}"
  IO.println s!"Checked {roots.size} literal printer roots with axioms {proof.axioms}"
