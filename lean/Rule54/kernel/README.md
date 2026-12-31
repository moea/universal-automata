# Kernel verification of the Rule 54 collisions

The collision proofs here support the [three-cell halting test and its planar simulations](../README.md#main-theorems) in [the Rule 54 article](../../../papers/rule54/rule54.pdf) and [the planar census](../../../papers/census/census.pdf). See the section on verification for the proof boundary.

Run [`python3 lean/Rule54/check.py --jobs 3`](../check.py) from the repository root. The [main proof notes](../README.md#reproduce-from-the-repository-root) give the two Lean versions and the pinned source revision. All proof generation happens in a temporary directory. Lower the job count to limit memory use.

The checker reports all 56 batches and lists the declarations audited.

The result needed by the upstream proof and the fixed-grid detector is

```lean
theorem all_collisions : Manifest.TransportValid ∧ Manifest.WritersValid
```

This build proves that conjunction from ordinary Lean terms. It reuses the upstream mathematical lemmas about evolution, intervals and coverage. Its only inputs for constructing individual jumps are the two witness files from the pinned revision. It uses no second upstream branch, compiled proof archive or native plugin.

The names `Rule54Native` and `NativeReplay.all_collisions` remain in the import interface for compatibility. [replay.py](replay.py) generates a module under that name containing a direct application of `Rule54Lean.KernelReplay.all_collisions`. The original native module is never compiled or imported in the default run.

## Proof outline

1. **Reconstruct the evolution.** A witness points to two overlapping input windows for a given collision. [Builder.lean](Builder.lean) follows their references through the shared database of 1,301,192 records. It builds a proof for each required jump, sharing previously constructed subtrees and proof terms within a batch. The leaf rule in [Jump.lean](Jump.lean) computes the two outputs of the upstream four-cell rule `H`. The inductive rule combines five smaller proofs by the upstream `HashLife.jump_join` theorem. Each proof is submitted to the kernel using `Lean.addDecl`. The generator is free to choose hints. A bad choice cannot prove a false jump by this method.
2. **Check the complete boundary words.** Each four-bit digit is XORed with the background value 13. [Code.lean](Code.lean) proves that the resulting base-16 integer determines the entire word at a given length. The first digit is least significant. Concatenating a word of length n with another gives `a + 16^n * b`. This is an exact representation, so no collision-resistance assumption is involved.
3. **Compute the required words efficiently.** [Words.lean](Words.lean) proves closed formulas for repeated words and the eastbound transformation. [Specification.lean](Specification.lean) proves that the short descriptions agree with `BulkCases.spec`. For writer cases it also checks the power-of-two time against the original rounding convention. [Boundary.lean](Boundary.lean) checks the pieces are disjoint and inside the required bounds. It identifies all four input halves and both output windows. The upstream `checked_fixture` lemma extends the result to the entire integer line by finite propagation speed.
4. **Cover the manifest.** Each of 55 batches covers 512 consecutive fixtures. The final batch covers 154, giving 28,314 altogether. [Assemble.lean](Assemble.lean) checks the corresponding pairs of jumps against their fixtures and joins the lists of proved keys. The kernel must accept this concatenation as the upstream `BulkCases.keys` by definitional equality. The upstream `BulkCases.cover` then supplies both manifest propositions, including the additional obligations proved by its own lemmas.

The first stage certifies the computations used by the prescribed roots. There is no claim about unused fields or unreachable records in the witness files. The final claim is exactly the manifest conjunction.

## Axiom audit

[Audit.lean](Audit.lean) uses the same dependency collector as Lean's `#print axioms`. Its named roots include the collision theorem, upstream sampler and universality theorems, common periodic tails, the three-cell detector, each planar family, all three bounds, the rule comparisons and the scope of the still-wire theorem. The audit checks that all named declarations exist, traverses their combined dependencies, and fails on any axiom outside

```text
propext    Classical.choice    Quot.sound
```

A separate traversal for each declaration would repeatedly read about 1.2 GiB of generated jump proofs. The driver defers the `#print axioms` lines to this shared traversal in temporary copies of the upstream `Rule54WeakUniversality.lean` and the local modules [Complete.lean](../Complete.lean), [Periodic.lean](../Periodic.lean) and [Pairs.lean](../Pairs.lean). It leaves theorem statements and proofs unchanged.

The proof uses Lean 4.23.0 and its kernel, including built-in natural-number reduction. The untrusted code that constructs terms runs during elaboration. The final declarations do not depend on `Lean.ofReduceBool`, `Lean.trustCompiler` or any admitted proposition. An independent implementation of the Lean kernel has not been used.

The two unconditional roots in [LowerBound.lean](../LowerBound.lean) are `CA.Weak.rule54_bound` for 296 classes and `CA.Weak.unconditional_bound` for 335 classes (650 numbered rules). The latter adds all thirteen intrinsic simulations and 26 Rule 54 circuits. The audit includes the common encoding in [Direct54](../Direct54.lean), the two-step confinement argument in [Box](../Box.lean), the generic Cook transfer, the supplementary local one-probe lemmas and all four original [stripe theorems](../../Universal/Stripe81.lean) for 131 and 1775, together with the [two-addition readout and its exchange](../../Universal/Stripe81/Two.lean) and the [25 generated Rule 54 towers](../Circuits/towers.json). [Rule 474](../../Theorem252.lean) uses a background of temporal period four, while the uniform backgrounds of rules 595 and 603 alternate. [`CA.Weak.lower_bound`](../UniversalCount.lean) takes [`CA.Weak.Cook`](../Reduction.lean) as its sole hypothesis and proves the reduction for all 336 classes (652 numbered rules), adding just 1283 and 1785. Auditing the implication checks its proof without asserting the premise. Cook’s compiler theorem itself remains external.

## Relation to upstream work

[Upstream issue 1](https://github.com/SpectralOP/rule54/issues/1) records an independent collision audit and the author's report of a separate kernel-only verification. The [upstream conversion notes](https://github.com/SpectralOP/rule54/blob/716fcc37f624146709fd19ac904a30124b7fa701/KERNEL-AUDIT-NOTES.txt) describe a partitioned database checker. This repository generates proofs of the required jumps directly and checks the boundaries using the packed encoding above. The original [pinned upstream proof](https://github.com/SpectralOP/rule54/tree/2be37e794e10230edf76c3546af7b595976b7c4c/lean) remains the source of the machine, cellular automaton, manifest and witness data.
