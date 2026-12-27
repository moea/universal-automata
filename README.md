# Enumerating Universal Cellular Automata with Two States and Four Neighbours

This repository contains the paper, its proofs in Lean 4, and the patterns it uses.

We prove weak computational universality for at least **129 of 2,080 exchange classes** or **256 of 4,096 numbered rules**. Lean checks this bound assuming only [Cook’s compiler theorem](lean/Rule54/Reduction.lean) for Rule 110. Ten classes are intrinsically universal, 25 further classes run Rule 110 and 94 more run Rule 54. The bound for the 94 classes (186 numbered rules) is unconditional. Rule 3312 simplifies Banks’ intrinsically universal rule by counting live neighbours without regard to their arrangement. Rule 990 counts all five cells alike and runs Rule 54.

| | |
|---|---|
| [`paper/paper.pdf`](paper/paper.pdf) | the paper, typeset from [`paper/paper.tex`](paper/paper.tex) with the [Makefile](paper/Makefile) (`make -C paper`) |
| [`lean/`](lean) | the main [Lake project](lean/lakefile.toml) for Theorems A–D |
| [`lean/Rule54/`](lean/Rule54/README.md) | the proofs for Theorems E and F, the Rule 54 searches and the catalogue counts |
| [`data/`](data/README.md) | the patterns as text, for reading and for use in other programs |

## What is proved

Run Lake commands in [`lean/`](lean) and the Python command from the repository root. The [build instructions](#checking-the-proofs) give the full sequence, timings and memory requirements.

| Result | Lean statements and files | Command |
|---|---|---|
| **Lower bound**. 129 classes and 256 numbered rules assuming Cook, 94 and 186 unconditionally | `CA.Weak.lower_bound` in [UniversalCount.lean](lean/Rule54/UniversalCount.lean) and `CA.Weak.rule54_bound` in [LowerBound.lean](lean/Rule54/LowerBound.lean). [How to read the hypotheses](lean/Rule54/README.md#the-combined-lower-bound) | `python3 lean/Rule54/check.py --jobs 3` |
| **Theorem A**. Ten rules and their exchanges are intrinsically universal | `CA.theorem_A` in [TheoremA.lean](lean/TheoremA.lean) | `lake build TheoremA` |
| Definition 1. Simulations compose and survive exchange of live and dead | `CA.Runs`, `CA.Sim`, `CA.Simulates` in [Basic.lean](lean/Universal/Basic.lean), `CA.Simulates.trans` in [Composition.lean](lean/Universal/Composition.lean) and `CA.Simulates.exch` in [Rules.lean](lean/Universal/Rules.lean) | `lake build TheoremA` |
| Lemma 1. Which rules carry the two signals | `CA.banks_signal_rules`, `CA.wide_signal_rules` and `CA.two_phase_rules` in [Signals.lean](lean/Universal/Signals.lean) | `lake build Universal.Signals` |
| **Theorem B**. In the twelve rules with B2a on that carry either signal, wires cannot bend and separate pieces cannot influence one another | `CA.theorem_B` and `CA.theorem_B_independent` in [Signals.lean](lean/Universal/Signals.lean), using [Bend.lean](lean/Universal/Bend.lean) | `lake build Universal.Signals` |
| Section 8. A missing cell stops the signal | `CA.absorber` in [Absorber.lean](lean/Universal/Absorber.lean) | `lake build` |
| Lemma 2. Four operations on the streets | `CA.FourStreets.four_blocks` in [Clock/Four.lean](lean/Universal/Clock/Four.lean), using [Street.lean](lean/Universal/Street.lean), [Full.lean](lean/Universal/Full.lean) and [CrossingBlocks.lean](lean/Universal/CrossingBlocks.lean) | `lake build Universal.Clock` |
| Lemmas 3 and 4. The clock and the cost of a scheduled circuit | `CA.Clock.Compiled.bound` in [Clock/Bound.lean](lean/Universal/Clock/Bound.lean) and the other [clock proofs](lean/Universal/Clock/) | `lake build Universal.Clock` |
| **Theorem C**. The street automaton U is intrinsically universal | `CA.planar_universal` in [Crossing.lean](lean/Universal/Crossing.lean), using [Macro.lean](lean/Universal/Macro.lean), [Plane.lean](lean/Universal/Plane.lean) and [Radius.lean](lean/Universal/Radius.lean) | `lake build Universal.Crossing` |
| Lemma 5. The tile checks give a simulation of U | `CA.TileSet.sharedSeams`, `assembly`, `decode` and `simulates` in [Tiles.lean](lean/Universal/Tiles.lean) and the [checks for each rule](lean/Universal/Tiles/) | `lake build TheoremA` |
| **Theorem D**. Twenty-five further rules and their exchanges run Rule 110 forever | `CA.theorem_D`, `CA.table_D` and `CA.tableD_delay` (including the parameters in Section 9) in [TheoremD.lean](lean/TheoremD.lean) | `lake build TheoremD` |
| **Theorem E**. Three dead cells on a fixed grid detect halting in Rule 54 | `Detector.rule54_fixed_grid` in [Complete.lean](lean/Rule54/Complete.lean) | `python3 lean/Rule54/check.py --jobs 3` |
| **Theorem F**. Effective starts and halting equivalences for 94 classes including exchanges | [Complete.lean](lean/Rule54/Complete.lean), [Periodic.lean](lean/Rule54/Periodic.lean) and [Pairs.lean](lean/Rule54/Pairs.lean). The [common reduction](lean/Rule54/Reduction.lean) proves the exchange argument. | Same Python command |
| Sections 1–3. Counting rules, exchange classes and comparisons with Banks | `Detector.Pairs.total` and `Detector.Pairs.numbered` in [Pairs.lean](lean/Rule54/Pairs.lean), `Detector.Counts.catalogue` and `Detector.Counts.comparison` in [Counts.lean](lean/Rule54/Counts.lean) | Same Python command |
| Section 9. How to read each cell of Rule 110 | `CA.RunsRule110With` in [Rule110.lean](lean/Universal/Rule110.lean) | `lake build TheoremD` |
| Section 9. From finite checks to all generations | `CA.runs110_of_tower` in [Climb.lean](lean/Universal/Climb.lean) and the [finite checks for each rule](lean/Universal/D/) | `lake build TheoremD` |
| Section 9. A cell in every lowest block of rule 3272 blinks forever on the all-ones input | `CA.R3272.blinks_forever`, `lowest_block` and `plane_blinks` in [Blink.lean](lean/Universal/Blink.lean) | `lake build TheoremD` |
| **Proposition 2**. Four rules of Theorem D and their exchanges are not intrinsically universal, even with rectangular blocks and a shift | `CA.proposition_2` and `CA.proposition_2_definition_1` in [Freezing.lean](lean/Universal/Freezing.lean) | `lake build` |

The two builds use the same [catalogue](lean/Universal/Catalogue.lean) for the ten representatives of Theorem A and the 25 of Theorem D. The Rule 54 count starts with the concatenation of those lists.

The two parts of Theorem B share the [local observation in Bend.lean](lean/Universal/Bend.lean). `CA.Piece.rectangle` gives the geometry of each connected component. `CA.wires_are_straight` uses just B2a and B3 on and S2a off, leaving 512 numbered rules. With B0 and B1 off as well, `CA.stays_inside` and `CA.pieces_independent` apply to 128 numbered rules. Theorem B specialises these results to the twelve signal rules with B2a on. [Strip54.lean](lean/Rule54/Strip54.lean) checks the counts and confirms that all nine finite strips satisfy both sets of conditions.

In [Climb.lean](lean/Universal/Climb.lean), `CA.Tower.Valid.checked_rows` extends the finite tests to all input rows. `tiling` checks the seams, `assembly` identifies the packed blocks with the global orbit, and `decode` gives the readout at the specified coordinates. Theorem D follows by forgetting the costs in the verified table. The [worked example for rule 452](data/README.md#seam-histories-for-rule-452) explains the certificate data.

[CookTransfer.lean](lean/Rule54/CookTransfer.lean) gives two reductions from the same fourteen-bit word. For Theorem A, choose a target that runs Rule 110 along each row and observe a pixel where the two blocks differ. For Theorem D, use the probe in each successive block, accounting for drift and polarity. [QueueTransfer.lean](lean/Rule54/QueueTransfer.lean) proves the independent Rule 54 reduction. All three give the same [sufficient form of Definition 2](lean/Rule54/Observation.lean).

## The two constructions in Section 6

[The clock construction](lean/Universal/Clock.lean) and [the two-wave construction](lean/Universal/Crossing.lean) share [the 13 by 13 blocks](lean/Universal/CrossingBlocks.lean). Both are included in the default build.

- [CA.Clock.Compiled.bound](lean/Universal/Clock/Bound.lean) gives the exact simulation for a circuit with a valid schedule. Section 6 constructs such a schedule from an arbitrary local rule on paper. The Lean files check the routing, reset and cost, along with [parts of the circuit argument](lean/Universal/Clock/Logic.lean).
- The complete Lean proof of Theorem C uses the two-wave construction in Section 6.4. `CA.planar_vn_exact` gives its costs for any nonempty finite alphabet with the von Neumann neighbourhood. For two states, `CA.planar_binary_exact` gives side 1,274 and time 8,232 in U.

The two-wave construction uses [seven additional tile kinds](lean/Universal/Full.lean). To [reduce the radius by one](lean/Universal/Radius.lean), each cell stores its own state and its four neighbours’ states in one step and consults the resulting lists in the next.

## Using the patterns

The [data README](data/README.md) describes the [six sets of tiles](data/tiles/), the [Rule 110 blocks](data/rule110.json) and the [examples in Section 13](data/not-proved/). For Rule 110, see the [coordinate conversion and worked example for rule 3744](data/README.md#coordinates-in-section-9). Run [`python3 data/check_patterns.py`](data/check_patterns.py) from the repository root to [compare the JSON patterns with their Lean definitions](data/README.md#checking-the-patterns).

## Checking the proofs

Install Lean with [elan](https://github.com/leanprover/elan). It fetches the version specified in [`lean/lean-toolchain`](lean/lean-toolchain). Theorems A–D use Lean alone. Run these commands from the repository root.

```
cd lean
lake build              # the general theory, with Theorems B and C
lake build TheoremA
lake build TheoremD
```

| command | time | memory |
|---|---|---|
| `lake build` and `lake build TheoremA` together | 1 to 2 minutes | about 12 GB (allow 16 GB) |
| `lake build TheoremD` | about 12 minutes | about 6 GB |

These measurements were made on a computer with 18 cores. The 25 rule files for Theorem D form two import chains, starting at 452 and 1476 and ending at 3784 and 3808 respectively. This allows two large certificate checks at a time. Each check can require 1–4 GB of memory. The individual patterns and proofs are independent of this scheduling choice.

Each theorem prints the axioms it uses. These should be `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms of Lean, and nothing else; `sorryAx` in such a list would mean a gap.

Theorems E and F and the combined bound use a [separate checker](lean/Rule54/check.py) because the upstream proof uses Lean 4.23.0 and the main project uses Lean 4.37.1. From the repository root, run the command below. It downloads [the pinned Rule 54 source](https://github.com/SpectralOP/rule54/tree/2be37e794e10230edf76c3546af7b595976b7c4c), rebuilds Theorems A and D under Lean 4.23.0, checks 28,314 collision cases in 56 batches and audits the resulting proofs together. This command suffices to verify the combined bound from a clean checkout. The [build notes](lean/Rule54/README.md#reproduce-from-the-repository-root) explain the two toolchains and the [kernel check](lean/Rule54/kernel/README.md).

```sh
python3 lean/Rule54/check.py --jobs 3
```

## What to read

Lean guarantees the proofs, not that the statements mean what the paper says. To check that for Theorem A, read:

1. [`Universal/Basic.lean`](lean/Universal/Basic.lean) defines `Runs` for given space and time costs. `Sim` hides the costs and `Simulates` applies it to the two global maps (Definition 1). [Composition.lean](lean/Universal/Composition.lean) proves the composition laws.
2. [`Universal/Rules.lean`](lean/Universal/Rules.lean) defines the 4,096 rules, their numbers and exchange of live and dead.
3. [`TheoremA.lean`](lean/TheoremA.lean) gives the statement of Theorem A.

For Theorem D read `RunsRule110With` in [`Universal/Rule110.lean`](lean/Universal/Rule110.lean), and the statement in [`TheoremD.lean`](lean/TheoremD.lean).

For Theorems E and F, see [how the three-cell test works](lean/Rule54/Geometry.md) and the [proof map](lean/Rule54/README.md#proof-map). The [search notes](lean/Rule54/BlockSearch.md) describe how to reproduce the code search.

## Licence

- **The paper**, that is, everything in `paper/` including the figures: © 2026 Moe Aboulkheir, licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](paper/LICENSE).
- **Everything else**, including the proofs in `lean/` and the patterns in `data/`: dedicated to the public domain under [CC0 1.0 Universal](LICENSE).
