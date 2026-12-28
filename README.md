# Universality in Two-State Isotropic Cellular Automata on the Square Grid

The [three papers](papers/README.md) share one catalogue of 4,096 planar rules and a Lean 4 development. Build the PDFs with `make -C papers`.

| Paper | Question | Lean results |
|---|---|---|
| I · [Finite-Start Computation in Two-State Isotropic Cellular Automata on the Square Grid](papers/finite-start/finite-start.pdf) | Can a finite pattern on an initially empty plane perform an unbounded computation? | H |
| II · [Intrinsic Universality in Thirteen Two-State Isotropic Cellular Automata](papers/intrinsic/intrinsic.pdf) | Which rules simulate arbitrary planar cellular automata by exact block replacement? | A–C |
| III · [Fixed-Grid Halting in Elementary Rule 54 and 335 Classes of Planar Cellular Automata](papers/census/census.pdf) | How many rules can report a halt with a fixed pattern and observation grid? | D–G and the counts |

**Strong computational universality from finite starts.** In rules 453 and 461 there is an explicit finite list of live cells for each binary Turing machine and its input. The origin is live at some even time exactly if the machine halts. The uniform background alternates. Complementing the start and the test gives 1739 and 1227. These [two classes](lean/Strong/README.md) are also intrinsically universal. The finite-box argument in Paper I excludes strong universality in the other eleven intrinsic classes. Across the catalogue, the [one-step](lean/Rule54/Counts.lean) and [two-step](lean/Rule54/Box.lean) confinement tests cover 793 classes (1,554 numbered rules). The [literature notes](papers/finite-start/strong-literature.md) compare this result with earlier definitions and constructions.

For **335 exchange classes (650 numbered rules)**, detecting a fixed pattern on a fixed grid is computably enumerable complete on finitely described, piecewise-periodic starts. Lean checks the reductions from halting and the counts. Paper III supplies the computability arguments for the encoders and the upper bound. This result is independent of Cook’s Rule 110 compiler. The disjoint families running Rule 54 give 13 intrinsic simulations + 296 direct codes + 26 circuits = 335 classes. Twenty classes are their own exchanges, so the numbered rules total 2 × 335 − 20 = 650. In four classes the rules are provably incapable of intrinsic universality. A separate Rule 110 simulation in rule 1121 and its exchange 1949 gives **336 of 2,080 classes (652 of 4,096 rules)** assuming [Cook’s compiler theorem](lean/Rule54/Reduction.lean).

Rule 3312 simplifies Banks’ intrinsically universal rule by counting live neighbours without regard to their arrangement. Rule 252 flips a cell exactly when at least two neighbours are live. Its simulation encodes a bit in the arrival time of a particle. Rule 990 counts all five cells alike and runs Rule 54.

In **82 classes (152 numbered rules)** the inputs differ at only finitely many sites of one fixed piecewise-periodic plane per host. The confinement test rules out a uniform background in **42** of these classes. For the distinction between finite changes and the finite starts of Paper I, see [Fixed-Grid Halting in Elementary Rule 54 and 335 Classes of Planar Cellular Automata](papers/census/census.pdf).

| Directory | Contents |
|---|---|
| [`papers/`](papers/README.md) | Manuscripts, [proof index](papers/proofs.md) and build targets |
| [`lean/`](lean) | the main [Lake project](lean/lakefile.toml) for Theorems A–D |
| [`lean/Rule54/`](lean/Rule54/README.md) | the proofs for Theorems E, F and G, the Rule 54 searches and the catalogue counts |
| [`lean/Strong/`](lean/Strong/README.md) | Theorem H, the finite starts and the proofs of physical assembly |
| [`data/`](data/README.md) | the patterns as text, for reading and for use in other programs |

## What is proved

The section and proposition numbers are local to each paper. Theorem letters are stable across the three. See the [proof index](papers/proofs.md) for the corresponding builds and pages.

Run Lake commands in [`lean/`](lean) and the Python commands from the repository root. The [build instructions](#checking-the-proofs) give the full sequence, timings and memory requirements.

| Result | Lean statements and files | Command |
|---|---|---|
| **Lower bound**. 335 classes and 650 numbered rules unconditionally, 336 and 652 assuming Cook | `CA.Weak.lower_bound` in [UniversalCount.lean](lean/Rule54/UniversalCount.lean) and `CA.Weak.unconditional_bound` in [LowerBound.lean](lean/Rule54/LowerBound.lean). [How to read the hypotheses](lean/Rule54/README.md#the-combined-lower-bound) | `python3 lean/Rule54/check.py --jobs 3` |
| **Theorem A**. Thirteen rules and their exchanges are intrinsically universal | `CA.theorem_A_all` in [TheoremA.lean](lean/TheoremA.lean) combines ten wire and three particle constructions | `lake build TheoremA` |
| Definition 1. Simulations compose and survive exchange of live and dead | `CA.Runs`, `CA.Sim`, `CA.Simulates` in [Basic.lean](lean/Universal/Basic.lean), `CA.Simulates.trans` in [Composition.lean](lean/Universal/Composition.lean) and `CA.Simulates.exch` in [Rules.lean](lean/Universal/Rules.lean) | `lake build TheoremA` |
| Lemma 1. Which rules carry the two signals | `CA.banks_signal_rules`, `CA.wide_signal_rules` and `CA.two_phase_rules` in [Signals.lean](lean/Universal/Signals.lean) | `lake build Universal.Signals` |
| **Theorem B**. In the twelve rules with B2a on that carry either signal, thick still wires cannot bend. Pieces evolve independently if all initial live cells lie in the filled support | `CA.theorem_B` and `CA.theorem_B_independent` in [Signals.lean](lean/Universal/Signals.lean), using [Bend.lean](lean/Universal/Bend.lean) | `lake build Universal.Signals` |
| Paper II, Section 8. A missing cell stops the signal | `CA.absorber` in [Absorber.lean](lean/Universal/Absorber.lean) | `lake build` |
| Lemma 2. Seven operation families on the streets | `CA.blocks13_exact` in [CrossingBlocks.lean](lean/Universal/CrossingBlocks.lean) for all [thirteen operations](lean/Universal/Full.lean). [Clock/Four.lean](lean/Universal/Clock/Four.lean) restricts these to four | `lake build Universal.Clock` |
| Appendix C, Lemmas 4 and 5. The clock and the cost of a scheduled circuit | `CA.Clock.Compiled.bound` in [Clock/Bound.lean](lean/Universal/Clock/Bound.lean) and the other [clock proofs](lean/Universal/Clock/) | `lake build Universal.Clock` |
| **Theorem C**. The street automaton U is intrinsically universal | `CA.planar_universal` in [Crossing.lean](lean/Universal/Crossing.lean), using [Macro.lean](lean/Universal/Macro.lean), [Plane.lean](lean/Universal/Plane.lean) and [Radius.lean](lean/Universal/Radius.lean) | `lake build Universal.Crossing` |
| **Paper II, Proposition 2**. A binary radius-three rule simulated in three ticks with 42 states | `CA.Radius42.binary` in [Radius42.lean](lean/Universal/Radius42.lean) | `lake build Universal.Radius42` |
| **Paper II, Proposition 3**. Four- and six-state intrinsically universal cross rules | [Four.lean](lean/Universal/Four.lean), [Six.lean](lean/Universal/Six.lean) and the projected street in [Checker.lean](lean/Universal/Checker.lean) | `lake build Universal` |
| Paper II, Appendix B. One signal per tile and the 64-run test | `CA.SmallStreet.small_universal`, `compact_vn_exact`, `universal64` and `noSingleKind` in [SmallStreet.lean](lean/Universal/SmallStreet.lean) | `lake build Universal.SmallStreet` |
| Lemma 3. The tile checks give a simulation of U | `CA.TileSet.sharedSeams`, `assembly`, `decode`, `runs_U` and `simulates` in [Tiles.lean](lean/Universal/Tiles.lean) and the [checks for each rule](lean/Universal/Tiles/) | `lake build TheoremA` |
| **Theorem D**. Twenty-six further rules and their exchanges run Rule 110 forever | `CA.theorem_D`, `CA.table_D` and `CA.tableD_delay` (including the parameters in Paper III, Section 5) in [TheoremD.lean](lean/TheoremD.lean) | `lake build TheoremD` |
| **Theorem E**. Three dead cells on a fixed grid detect halting in Rule 54 | `Detector.rule54_fixed_grid` in [Complete.lean](lean/Rule54/Complete.lean) | `python3 lean/Rule54/check.py --jobs 3` |
| **Theorem F**. Direct Rule 54 encodings for 296 classes and their exchanges | [Complete.lean](lean/Rule54/Complete.lean), [Periodic.lean](lean/Rule54/Periodic.lean), [Window.lean](lean/Rule54/Window.lean), [Pairs.lean](lean/Rule54/Pairs.lean), [StaggeredCodes.lean](lean/Rule54/StaggeredCodes.lean) and [StaggeredPairs.lean](lean/Rule54/StaggeredPairs.lean). The [common reduction](lean/Rule54/Reduction.lean) proves the exchange argument. | Same Python command |
| **Theorem G**. All 26 classes of Theorem D run Rule 54 on separate layouts | `CA.Weak.circuits` and `CA.Weak.all_towers54` in [LowerBound.lean](lean/Rule54/LowerBound.lean). [UniversalCount.lean](lean/Rule54/UniversalCount.lean) proves `CA.Weak.separation` for four of them | Same Python command |
| **Paper III, Proposition 5**. Rule 1121 runs Rule 110 in a 21-row strip | `CA.Direct110.Shield.orbit` in [Shield.lean](lean/Rule54/Shield.lean) and `CA.Weak.strip110_read` in [ShieldTransfer.lean](lean/Rule54/ShieldTransfer.lean) | Same Python command |
| Paper III. Counting rules and exchange classes | `CA.Weak.lower_bound` in [UniversalCount.lean](lean/Rule54/UniversalCount.lean), `Detector.Counts.catalogue` and `Detector.Counts.comparison` in [Counts.lean](lean/Rule54/Counts.lean) | Same Python command |
| **Paper III, finite changes**. 32 more classes, giving 82 classes and 152 numbered rules | `CA.Band.extra` in [BandTransfer.lean](lean/Rule54/BandTransfer.lean) and `Detector.Counts.band_count` in [BandCount.lean](lean/Rule54/BandCount.lean). The first 50 transfers are written proofs. | Same Python command |
| **Theorem H**. A finite start and one fixed observer in two exchange classes | `CA.Strong.rule453` and `rule1739` in [Rule453](lean/Strong/Rule453/StrongPair.lean), `rule461` and `rule1227` in [Rule461](lean/Strong/Rule461/StrongPair.lean) | `python3 -B lean/Strong/check.py --jobs 4` |
| Paper III, Section 5. How to read each cell of Rule 110 | `CA.RunsRule110With` in [Rule110.lean](lean/Universal/Rule110.lean) | `lake build TheoremD` |
| Paper III, Section 5. From finite checks to all generations | `CA.runs110_of_tower` in [Climb.lean](lean/Universal/Climb.lean) for the [25 JSON towers](lean/Universal/D/) and [the separate stripe proof for 81](lean/Universal/Stripe81.lean) | `lake build TheoremD` |
| Paper III, Section 5. A cell in every lowest block of rule 3272 blinks forever on the all-ones input | `CA.R3272.blinks_forever`, `lowest_block` and `plane_blinks` in [Blink.lean](lean/Universal/Blink.lean) | `lake build TheoremD` |
| **Paper III, Proposition 4**. Four rules of Theorem D and their exchanges are not intrinsically universal, even with rectangular blocks and a shift | `CA.freezing_no_shifted_switching` and `CA.freezing_not_intrinsically_universal` in [Freezing.lean](lean/Universal/Freezing.lean) | `lake build` |

Both builds use the [catalogue](lean/Universal/Catalogue.lean) for the ten wire constructions and the 26 Rule 110 constructions. The timing construction [252/3087](lean/Theorem252.lean) and the blinking classes [453/1739](lean/Theorem453.lean) and [461/1227](lean/Theorem461.lean) complete the intrinsic list. [`CA.table_A`](lean/TheoremA.lean) checks all thirteen exchange numbers and the 26 distinct rule numbers. The same file proves `CA.printed_costs` for every row of the physical cost table, including its exchange. The combined proof checks distinctness up to exchange, including all 167 [staggered encodings](data/staggered.csv).

The two parts of Theorem B share the [local observation in Bend.lean](lean/Universal/Bend.lean). `CA.Piece.rectangle` gives the geometry of each connected component. `CA.wires_are_straight` uses just B2a and B3 on and S2a off, leaving 512 numbered rules. With B0 and B1 off as well, `CA.stays_inside` and `CA.pieces_independent` apply to 128 numbered rules. Theorem B specialises these results to the twelve signal rules with B2a on. The separate [independence argument](lean/Universal/Independence.lean) only needs a condition on births that holds for 896 numbered rules. [Widths.lean](lean/Universal/Widths.lean) treats width two and the two-phase signal at every width from three onwards. [Strip54.lean](lean/Rule54/Strip54.lean) checks the counts and confirms that the nine one-bit strips and the strip for 3156 satisfy both sets of conditions.

For the 25 towers in [rule110.json](data/rule110.json), `CA.Tower.Valid.checked_rows` in [Climb.lean](lean/Universal/Climb.lean) extends the finite tests to all input rows. `tiling` checks the seams, `assembly` identifies the packed blocks with the global orbit, and `decode` gives the readout at the specified coordinates. Theorem D follows by forgetting the costs in the verified table. The [worked example for rule 452](data/README.md#seam-histories-for-rule-452) explains the certificate data.

**Rule 81 and its exchange 1887.** The remaining class in Theorems D and G uses [Péter Naszvadi’s Rule 110 stripe](https://conwaylife.com/forums/viewtopic.php?p=128058#p128058). Adding two live cells at (30,22) and (49,20) in each 128 × 64 component gives Rule 54 with the same input and readout. Coordinates start at (0,0) in the component’s upper left, with x increasing rightwards and y downwards. The [two-cell proof](lean/Universal/Stripe81/Two.lean) uses an additional pulse state. [Stripe81.lean](lean/Universal/Stripe81.lean) covers the original Rule 110 layout and the three-cell Rule 54 variant with (40,32) added. All advance one generation every 516 ticks. Run [the two-cell checker](data/search/two81.py) with `python3 -B data/search/two81.py` or open the [three-cell example](data/stripe81-54.rle) and follow the [readout instructions](data/README.md#rule-81-on-a-cylinder).

[QueueTransfer.lean](lean/Rule54/QueueTransfer.lean) uses Theorem E twice. For Theorem A, run Rule 54 along every row and test the colour of zero at a pixel distinguishing the two blocks. For Theorem F, use the 296 direct codes. The staggered codes allow a finite dependence on the column number. [TowerTransfer.lean](lean/Rule54/TowerTransfer.lean) reads the same three bits on moving rows in Theorem G. Only the [strip in 1121](lean/Rule54/ShieldTransfer.lean) needs Cook’s word to enter the larger count. All use the same [sufficient form of Definition 2](lean/Rule54/Observation.lean).

## The two constructions in Paper II, Section 6 and Appendix C

[The clock construction](lean/Universal/Clock.lean) and [the two-wave construction](lean/Universal/Crossing.lean) share [the 13 by 13 blocks](lean/Universal/CrossingBlocks.lean). Both are included in the default build.

- [CA.Clock.Compiled.bound](lean/Universal/Clock/Bound.lean) gives the exact simulation for a circuit with a valid schedule. Appendix C constructs such a schedule from an arbitrary local rule on paper. The [routing details and size estimates](lean/Universal/Clock/README.md) give the coordinates and gate counts. The Lean files check the routing, reset and cost, along with [parts of the circuit argument](lean/Universal/Clock/Logic.lean).
- The complete Lean proof of Theorem C uses the two-wave construction in Section 6.2. `CA.planar_vn_exact` gives its costs for any nonempty finite alphabet with the von Neumann neighbourhood. For two states, `CA.planar_binary_exact` gives side 650 and time 4,200 in U.

Both use only **pass** and **gate** in U. The [intermediate operations](lean/Universal/Full.lean) have seven families and thirteen port orders in all. The clock uses four. The [two-wave layout](lean/Universal/WaveKinds.lean) uses nine, omitting `andA`, `andB`, `joinA` and `vetoB`. Both lookup tables have q³ rows. The first selects a triple (centre, west, north). The second proposes (output, east, south). At their intersection a veto kills the candidate if the proposed output disagrees with the rule. The resulting square has side L = 4 + 16q + 8q³ and period 2L in intermediate tiles and ticks. The side in U is 13L/2 cells and the time is 42L steps. See `CA.WaveExample.lookup3312` for all 64 test intersections in the binary example.

Its executable encoding `waveCode` and proof `waveRealizes` are in [Plane.lean](lean/Universal/Plane.lean). For any finite neighbourhood, [Radius.lean](lean/Universal/Radius.lean) routes one register along each offset path. With q symbols, m offsets and maximum Manhattan distance r (at least one), Section 6.3 gives q + (r − 1)qᵐ states and r ticks. Both U and V use this reduction. Appendix A gives a separate 42-state optimization for binary radius three.

The [four-picture criterion](lean/Universal/SmallStreet.lean) proves that four different pictures in each orientation suffice for injectivity. The one-bit restriction V keeps the side and time of the two-wave construction. It needs 64 local runs with matching seams, exact reset and an injective code. Each existing certificate checks the full 128 runs for U. The [checkerboard projection](lean/Universal/Checker.lean) reduces the test further to 40 runs. Both tests allow the [same time-dependent seams](lean/Universal/Tiles.lean) as the full test. The ten `runs_U` theorems, `CA.R453.runs` and `CA.R461.runs` keep the factors `2 * W` and `G` explicit. [CA.banks_binary_exact](lean/TheoremA.lean) composes these for a binary cross in rule 3824, giving side 89,700 and time 365,400. In rule 252 the [corresponding costs](lean/Theorem252.lean) are 832,000 and 7,812,000.

## Timed particles in Rule 252

One step of the street automaton U takes **1,860 ticks** on a **1,280 × 1,280 block** per cell. Its four tiles each have side 640. Both bit values use a three-site particle. A one arrives earlier. Two clocks inside each tile provide reference pulses and return to their starting pictures after every step.

Run `lake build Theorem252` in [lean/](lean) to check [the simulation and both universality theorems](lean/Theorem252.lean). The kernel checks all 128 combinations of kind, orientation, old bits and inputs. At tick 176 the four choices of old bits have converged. The [proof of this split](lean/Theorem252/Split.lean) lets the four runs share their remaining 1,684 updates. [The layout](data/search/rule252/layout.py) and [the reconstruction instructions](data/README.md#the-patterns) give the geometry and starting patterns. Lean checks the supplied data independently of the generator.

## The blinking classes

Open [the local replay](data/461.html) in a browser and select [Rule 453](data/461.html#453) or [Rule 461](data/461.html#461). A moving particle represents a bit on an alternating background. Period-four devices steer it, inhibit it, or split it. In 461 the [two tiles](data/tiles/461.txt) have side 176 and delay 868. Four rotated tiles give an exact block of side 352 for one street cell. Turning off birth at two opposite neighbours gives Rule 453. Its [two tiles](data/tiles/453.txt) use a five-cell intermediate particle in the gate. They have side 280 and delay 1,128, so a street cell has side 560. The [time-dependent seam proof](lean/Universal/Tiles.lean) and all 128 local computations per rule use the Lean kernel.

## Using the patterns

The [data README](data/README.md) describes the [nine sets of tiles](data/tiles/), the [25 Rule 110 towers](data/rule110.json), the [stripe in rule 81](data/README.md#rule-81-on-a-cylinder) and the [experimental examples](data/not-proved/). For Rule 110, see the [coordinate conversion and worked example for rule 3744](data/README.md#coordinates-for-theorem-d). Run [`python3 data/check_patterns.py`](data/check_patterns.py) from the repository root to [compare the patterns with their Lean definitions](data/README.md#checking-the-patterns).

## Checking the proofs

Install Lean with [elan](https://github.com/leanprover/elan). It fetches the version specified in [`lean/lean-toolchain`](lean/lean-toolchain). Theorems A–D use Lean alone. Run these commands from the repository root.

```
cd lean
lake build              # the general theory, with Theorems B and C
lake build TheoremA     # includes all three particle constructions
lake build TheoremD
```

| command | time | memory |
|---|---|---|
| General theory and ten wire proofs, before adding the particle constructions | 1 to 2 minutes | about 12 GB (allow 16 GB) |
| `lake build TheoremD` | about 12 minutes | about 6 GB |

These earlier measurements on a computer with 18 cores exclude the four- and six-state proofs, all three particle constructions and the separate stripe proof for 81. With prerequisites cached, the additional kernel checks took about three minutes for 461 and five minutes for 453. The Rule 252 check takes about two minutes with the general theory cached. Its eight groups of timing checks run in sequence to limit memory use. The 25 files in [Universal/D](lean/Universal/D/) form two import chains, starting at 452 and 1476 and ending at 3784 and 3808 respectively. This allows two large certificate checks at a time. Each check can require 1–4 GB of memory. The individual patterns and proofs are independent of this scheduling choice.

`lake build Audit` checks the headline results of the main project together and fails on dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The Rule 54 and finite-start builds run their own audits.

Theorems E–G and the combined bound use a [separate checker](lean/Rule54/check.py) because the upstream proof uses Lean 4.23.0 and the main project uses Lean 4.37.1. From the repository root, run the command below with a C++17 compiler available to generate the [25 tower certificates](lean/Rule54/Circuits/generate.py). It downloads [the pinned Rule 54 source](https://github.com/SpectralOP/rule54/tree/2be37e794e10230edf76c3546af7b595976b7c4c), rebuilds Theorem A, the stripe for 81 and the shared tower and freezing proofs under Lean 4.23.0, checks 28,314 collision cases in 56 batches and audits the resulting proofs together. This command suffices to verify the combined bound from a clean checkout. The [build notes](lean/Rule54/README.md#reproduce-from-the-repository-root) explain the two toolchains and the [kernel check](lean/Rule54/kernel/README.md).

```sh
python3 lean/Rule54/check.py --jobs 3
```

To keep a build for local lemmas or reuse its collision proofs, see [Retaining a joint build](lean/Rule54/README.md#retaining-a-joint-build). The [ordered circuit searches](data/README.md#ordered-circuits) and [four-tick test](lean/Rule54/BlockSearch.md#four-ticks) explain the limits of two simplifications.

Paper I’s [one-state example](lean/Strong/Common/OneState.lean) has width 8,071 and startup slot 65,536. The marked tape requires 59,353 variable list entries and the blank tape 59,073, before deduplication and in addition to the fixed hardware. The example checks individual sites without enumerating the hardware. Both builds compare their evaluations with the [published values](lean/Strong/manifest.json).

The [finite-start checker](lean/Strong/README.md#reproduce) builds both pairs with Lean 4.23.0. It imports the pinned machine compiler and needs no Rule 54 collision checks. It generates the layout tables under a temporary directory and audits the resulting proofs. Use a trusted retained build with `--reuse DIR` to skip the prerequisite build.

```sh
python3 -B lean/Strong/check.py --jobs 4
```

## What to read

To compare the formal statements of Theorem A with the paper, start with these files.

1. [`Universal/Basic.lean`](lean/Universal/Basic.lean) defines `Runs` for given space and time costs. `Sim` hides the costs and `Simulates` applies it to the two global maps (Definition 1). [Composition.lean](lean/Universal/Composition.lean) proves the composition laws.
2. [`Universal/Rules.lean`](lean/Universal/Rules.lean) defines the 4,096 rules, their numbers and exchange of live and dead.
3. [`TheoremA.lean`](lean/TheoremA.lean) combines the ten wire proofs with the three particle proofs in [`Theorem252.lean`](lean/Theorem252.lean), [`Theorem453.lean`](lean/Theorem453.lean) and [`Theorem461.lean`](lean/Theorem461.lean).

For Theorem D read `RunsRule110With` in [`Universal/Rule110.lean`](lean/Universal/Rule110.lean), and the statement in [`TheoremD.lean`](lean/TheoremD.lean).

For Theorems E, F and G, see [how the three-cell test works](lean/Rule54/Geometry.md) and the [proof map](lean/Rule54/README.md#proof-map). The [search notes](lean/Rule54/BlockSearch.md) describe how to reproduce the code search.

## Licence

- **The papers**, that is, everything in `papers/` including the figures: © 2026 Moe Aboulkheir, licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](papers/LICENSE).
- **Everything else**, including the proofs in `lean/` and the patterns in `data/`: dedicated to the public domain under [CC0 1.0 Universal](LICENSE).
