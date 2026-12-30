# Universality in Two-State Isotropic Cellular Automata on the Square Grid

## [Open the interactive visualization](https://moea.github.io/universal-automata/)

[Explore all 4,096 rules](https://moea.github.io/universal-automata/#atlas) · [Run the tape machine](https://moea.github.io/universal-automata/#machine) · [Trace a block simulation](https://moea.github.io/universal-automata/#intrinsic) · [Compare 296 encodings](https://moea.github.io/universal-automata/#transfer) · [Inspect the eight probes](https://moea.github.io/universal-automata/#detector)

## Papers and proofs

The [three papers](papers/README.md) share one catalogue of 4,096 planar rules and a Lean 4 development. Build the PDFs with `make -C papers`.

| Paper | Question | Lean results |
|---|---|---|
| [Finite-Start Computation in Two-State Isotropic Cellular Automata on the Square Grid](papers/finite-start/finite-start.pdf) | Can a finite pattern on an initially empty plane perform an unbounded computation? | H′ |
| [Intrinsic Universality in Thirteen Two-State Isotropic Cellular Automata](papers/intrinsic/intrinsic.pdf) | Which rules simulate arbitrary planar cellular automata by exact block replacement? | A–C |
| [Halting by Pattern Occurrence in Elementary Rule 54 and 335 Classes of Planar Cellular Automata](papers/census/census.pdf) | How many rules can report a halt with a fixed pattern anywhere at any time? | D–G and I–L |

**Intrinsic universality supplement.** [Smaller Alphabets and Tile Sets for Intrinsic Simulation](papers/intrinsic/optimisations.pdf) shows how to simulate binary rules of Manhattan radius three with 37 states. It also gives universal cross rules with four or six states and reduces the number of local tile checks from 128 to 64 or 40. See the [TeX source](papers/intrinsic/optimisations.tex) and [proof index](papers/proofs.md#intrinsic-supplement).

**Pattern occurrence supplement.** [Alternative Circuit Constructions and Rule 110 Simulations](papers/census/supplement.pdf) gives the full Rule 110 construction in Theorem D, a two-cell modification of rule 81 and the protected strip in 1121. [Appendix A](papers/census/supplement.pdf#page=5) proves the nineteen-site Rule 54 test with a separate clock. The [TeX source](papers/census/supplement.tex) and [proof index](papers/proofs.md#circuit-supplement) accompany the article.

**Strong computational universality from finite starts.** In rules 453 and 461 there is an explicit finite list of live cells for each binary Turing machine and its input. The origin is live at some time exactly if the machine halts. The [13-site terminal](lean/Strong/Common/Beacon.lean) first lights the origin ten ticks after the packet arrives. This first hit is even, so sampling at even ticks suffices on encoded starts. The construction uses [one diagonal shared by clock and tape](lean/Strong/README.md#autonomous-installation). The one-line controller uses 27 registers and writes each field 42 slots after reading its predecessor. The uniform background alternates. Complementing the start and the test gives 1739 and 1227.

Adding a second terminal gives a [four-site test anywhere](lean/Computability/Marker.lean) on finite changes to either uniform plane. Read **1001** horizontally in 453 and 461 or **0110** in 1739 and 1227 at any fixed sufficiently large odd spacing. These [two classes](lean/Strong/README.md) are also intrinsically universal. The [finite-box argument](papers/finite-start/finite-start.pdf) gives decidable occurrence in the other eleven intrinsic classes on uniform exteriors. Across the catalogue, the [one-step](lean/Rule54/Counts.lean) and [two-step](lean/Rule54/Diamond.lean) confinement tests cover at least 804 classes (1,576 numbered rules). The [literature notes](papers/finite-start/strong-literature.md) compare this result with earlier definitions and constructions.

In [Lemma 5 of the pattern occurrence article](papers/census/census.pdf#page=36), four affine rules let a single change travel arbitrarily far. Their [grid occurrence problem](lean/Rule54/AffineDecision.lean) is decidable even on arbitrary piecewise-periodic planes. They add three exchange classes, bringing the lower bound for finite changes to either uniform plane to **807 classes (1,580 rules)**.

For **335 exchange classes (650 numbered rules)**, detecting a fixed pattern anywhere at any time is computably enumerable complete on finitely described, piecewise-periodic starts. The [unrestricted patterns](lean/Rule54/SparseCount.lean) specify at most **12 cells** each. The [same start](lean/Computability/TheoremL.lean) supports a [three-cell grid test](lean/Rule54/LowerBound.lean) and a [filled square](papers/census/census.pdf#page=5) at any time and translation. Lean checks one logspace transducer per rule on all binary strings, with the machine table part of the input. It prints at most five [tiled rectangles](lean/Rule54/PrintedPlane.lean) in linear output length. All three tests detect precisely the encodings of halting instances, so malformed inputs never pass. [Appendix D of the pattern occurrence article](papers/census/census.pdf#page=40) explains the [fixed interpreter](lean/Computability/Interpreter.lean) and the [printers](lean/Rule54/PlanarPrinter.lean). This result is independent of Cook’s Rule 110 compiler. The 296 direct codes and 26 circuits use Rule 54 for all three tests. The direct codes use at most 11 specified cells, the 25 wire circuits use 10 and the stripe for rule 81 uses 12. [Proposition 3](papers/census/census.pdf#page=24) applies to every intrinsically universal host under the square, zero-drift definition. Its [alarm](lean/Rule54/FourCells.lean) needs one pixel on the grid and uses four collinear cells for unrestricted occurrence. Twenty classes are their own exchanges, so the numbered rules total 2 × 335 − 20 = 650. In four classes the rules are provably incapable of intrinsic universality. A separate Rule 110 simulation in rule 1121 and its exchange 1949 gives **336 of 2,080 classes (652 of 4,096 rules)** assuming [Cook’s compiler theorem](lean/Rule54/Reduction.lean).

Rule 3312 simplifies Banks’ intrinsically universal rule by counting live neighbours without regard to their arrangement. Rule 252 flips a cell exactly when at least two neighbours are live. Its simulation encodes a bit in the arrival time of a particle. Rule 990 counts all five cells alike and runs Rule 54.

In **82 classes (152 numbered rules)** all three tests work on changes to one fixed piecewise-periodic plane per host. A second [logspace transducer](lean/Rule54/ChangePrinter.lean) prints a bitmap of the changes in a rectangle of constant height and linear width. These include 43 direct codes confined to one band, the 26 circuits and the 13 intrinsic hosts. The confinement test rules out a uniform background in **42** of these classes. For the distinction between finite changes to a periodic plane and finite starts on a uniform plane, see [Halting by Pattern Occurrence in Elementary Rule 54 and 335 Classes of Planar Cellular Automata](papers/census/census.pdf).

**Point prediction.** [Proposition 6](papers/census/census.pdf#page=38) proves P-completeness under logspace many-one reductions for the 13 intrinsic classes (26 rules), even for the fixed question of whether the origin is live at a given unary time. The initial square has zero exterior. Lean verifies the simulations and the paper gives the complexity proof. Appendix C discusses prior results under NC reductions for two freezing classes. The uniform transfer to 27 further classes assumes logspace hardness of Rule 110 prediction independently of Cook’s halting test.

**Elementary Rule 54.** The [unrestricted observer](lean/Rule54/Unrestricted.md) tests [eight simultaneous bits](lean/Rule54/ShortDetector.lean) or one contiguous word. The [logspace loader](lean/Rule54/Logspace.md) preserves both tests on one printed row. The printed middle has linear length, but the release sweep takes exponential time. A [corollary](papers/census/census.pdf#page=31) shortens the span of the eight probes by changing a single production. Lean verifies logarithmic space on a single work tape, the resulting orbit and the obstruction to printing the original starts in this space.

| Directory | Contents |
|---|---|
| [`papers/`](papers/README.md) | Manuscripts, [proof index](papers/proofs.md) and build targets |
| [`lean/`](lean) | the main [Lake project](lean/lakefile.toml) for Theorems A–D and the [guide to the intrinsic simulations](lean/Universal/README.md) |
| [`lean/Rule54/`](lean/Rule54/README.md) | the proofs for Theorems E–G and I–L, the Rule 54 searches and the catalogue counts |
| [`lean/Strong/`](lean/Strong/README.md) | [`import Strong`](lean/Strong/README.md#one-import-for-both-layouts) gives the first-hit theorem for both hosts and both layouts |
| [`lean/Computability/`](lean/Computability/README.md) | Mathlib proofs of finite-start completeness and primitive recursive serialization |
| [`data/`](data/README.md) | the patterns as text, for reading and for use in other programs |

## What is proved

The section and proposition numbers are local to each paper. Theorem letters are stable across the three. See the [proof index](papers/proofs.md) for the corresponding builds and pages.

Run Lake commands in [`lean/`](lean) and the Python commands from the repository root. The [build instructions](#checking-the-proofs) give the full sequence, timings and memory requirements.

| Result | Lean statements and files | Command |
|---|---|---|
| **Fixed-grid lower bound**. 335 classes and 650 numbered rules unconditionally, 336 and 652 assuming Cook | `CA.Weak.lower_bound` in [UniversalCount.lean](lean/Rule54/UniversalCount.lean) and `CA.Weak.three_grid_bound` in [LowerBound.lean](lean/Rule54/LowerBound.lean). [How to read the hypotheses](lean/Rule54/README.md#the-combined-lower-bound) | `python3 lean/Rule54/check.py --jobs 3` |
| **Theorem A**. Thirteen rules and their exchanges are intrinsically universal | `CA.theorem_A` in [TheoremA.lean](lean/TheoremA.lean) combines six wire and three particle designs. `CA.shared_tiles` identifies the repeated tables. | `lake build TheoremA` |
| Definition 1. Simulations compose and survive exchange of live and dead | `CA.Runs`, `CA.Sim`, `CA.Simulates` in [Basic.lean](lean/Universal/Basic.lean), `CA.Simulates.trans` in [Composition.lean](lean/Universal/Composition.lean) and `CA.Simulates.exch` in [Rules.lean](lean/Universal/Rules.lean) | `lake build TheoremA` |
| **[Theorem A′](papers/intrinsic/intrinsic.pdf#page=5)**. Optimal worst-case side and time for a labelled cross rule | [Balanced construction](lean/Universal/BalancedPlane.lean), [two-block count](lean/Universal/BlockLower.lean) and [matching bounds for the 26 hosts and every fixed universal host](lean/BalancedHosts.lean) | `lake build BalancedHosts` |
| [Lemma 4](papers/intrinsic/intrinsic.pdf#page=22). Which rules carry the two signals | `CA.banks_signal_rules`, `CA.wide_signal_rules` and `CA.two_phase_rules` in [Signals.lean](lean/Universal/Signals.lean) | `lake build Universal.Signals` |
| **Theorem B**. In the twelve rules with B2a on that carry either signal, each filled component of a still pattern containing a 2 × 2 square consists of whole rows or whole columns. Pieces evolve independently if all initial live cells lie in the filled support | `CA.theorem_B` and `CA.theorem_B_independent` in [Signals.lean](lean/Universal/Signals.lean), using [Bend.lean](lean/Universal/Bend.lean) | `lake build Universal.Signals` |
| [Section 8](papers/intrinsic/intrinsic.pdf#page=23). A missing cell stops the signal | `CA.absorber` in [Absorber.lean](lean/Universal/Absorber.lean) | `lake build` |
| [Lemma 1](papers/intrinsic/intrinsic.pdf#page=8). Seven operation families on the streets | `CA.blocks13_exact` in [CrossingBlocks.lean](lean/Universal/CrossingBlocks.lean) for all [thirteen operations](lean/Universal/Full.lean). [Clock/Four.lean](lean/Universal/Clock/Four.lean) restricts these to four | `lake build Universal.Clock` |
| [Section 10](papers/intrinsic/intrinsic.pdf#page=27) and [clock construction](lean/Universal/Clock/README.md). Cost of a scheduled circuit | `CA.Clock.Compiled.bound` in [Clock/Bound.lean](lean/Universal/Clock/Bound.lean) and the other [clock proofs](lean/Universal/Clock/) | `lake build Universal.Clock` |
| **Theorem C**. The street automaton U is intrinsically universal | `CA.planar_universal` in [Crossing.lean](lean/Universal/Crossing.lean), using [Macro.lean](lean/Universal/Macro.lean), [Plane.lean](lean/Universal/Plane.lean) and [Radius.lean](lean/Universal/Radius.lean) | `lake build Universal.Crossing` |
| **[Intrinsic supplement, Proposition 3](papers/intrinsic/optimisations.pdf#page=1)**. A binary rule of Manhattan radius three simulated in three steps with 37 states | `CA.Radius37.binary` in [Radius37.lean](lean/Universal/Radius37.lean) | `lake build Universal.Radius37` |
| **[Intrinsic supplement, Proposition 4](papers/intrinsic/optimisations.pdf#page=4)**. Four- and six-state intrinsically universal cross rules | [Four.lean](lean/Universal/Four.lean), [Six.lean](lean/Universal/Six.lean) and the projected street in [Checker.lean](lean/Universal/Checker.lean) | `lake build Universal` |
| [Intrinsic supplement, §B.1](papers/intrinsic/optimisations.pdf#page=3). One signal bit per tile and the 64-run test | `CA.SmallStreet.small_universal`, `compact_vn_exact`, `universal_64_runs` and `noSingleKind` in [SmallStreet.lean](lean/Universal/SmallStreet.lean) | `lake build Universal.SmallStreet` |
| [Lemma 2](papers/intrinsic/intrinsic.pdf#page=9). The two waves reset the workspace on every round | `CA.waveRealizes` and `CA.street_vn_exact` in [Plane.lean](lean/Universal/Plane.lean) | `lake build Universal.Plane` |
| [Lemma 3](papers/intrinsic/intrinsic.pdf#page=17). The tile checks give a simulation of U | `CA.TileSet.sharedSeams`, `assembly`, `decode`, `runs_U` and `simulates` in [Tiles.lean](lean/Universal/Tiles.lean) and the [checks for each rule](lean/Universal/Tiles/) | `lake build TheoremA` |
| **Theorem D**. Twenty-six further rules and their exchanges run Rule 110 forever | `CA.theorem_D`, `CA.table_D` and `CA.tableD_delay` (including [the parameters in Table 1 of the circuit supplement](papers/census/supplement.pdf#page=3)) in [TheoremD.lean](lean/TheoremD.lean) | `lake build TheoremD` |
| **Theorem E**. Three dead cells on a fixed grid detect halting in Rule 54 | `Detector.rule54_fixed_grid` in [Complete.lean](lean/Rule54/Complete.lean) | `python3 lean/Rule54/check.py --jobs 3` |
| **Theorem F**. Direct Rule 54 encodings for 296 classes and their exchanges | [Complete.lean](lean/Rule54/Complete.lean), [Periodic.lean](lean/Rule54/Periodic.lean), [Window.lean](lean/Rule54/Window.lean), [Pairs.lean](lean/Rule54/Pairs.lean), [StaggeredCodes.lean](lean/Rule54/StaggeredCodes.lean) and [StaggeredPairs.lean](lean/Rule54/StaggeredPairs.lean). The [common reduction](lean/Rule54/Reduction.lean) proves the exchange argument. | Same Python command |
| **Theorem G**. All 26 classes of Theorem D run Rule 54 on separate layouts | `CA.Weak.circuits` and `CA.Weak.all_towers54` in [LowerBound.lean](lean/Rule54/LowerBound.lean). [UniversalCount.lean](lean/Rule54/UniversalCount.lean) proves `CA.Weak.separation` for four of them | Same Python command |
| **[Circuit supplement, Proposition 2](papers/census/supplement.pdf#page=5)**. Rule 1121 runs Rule 110 in a 21-row strip | `CA.Direct110.Shield.orbit` in [Shield.lean](lean/Rule54/Shield.lean) and `CA.Weak.strip110_read` in [ShieldTransfer.lean](lean/Rule54/ShieldTransfer.lean) | Same Python command |
| **Pattern occurrence**. Counting rules and exchange classes | `CA.Weak.lower_bound` in [UniversalCount.lean](lean/Rule54/UniversalCount.lean), `Detector.Counts.catalogue` and `Detector.Counts.comparison` in [Counts.lean](lean/Rule54/Counts.lean) | Same Python command |
| **Pattern occurrence, finite changes**. 82 classes and 152 numbered rules with unrestricted observation | `CA.Weak.sparse_finite_bound` in [SparseCount.lean](lean/Rule54/SparseCount.lean) combines the [43 direct bands](lean/Rule54/SparseCatalogue.lean), [26 circuits](lean/Rule54/UnrestrictedCensus.lean) and [13 intrinsic hosts](lean/Rule54/FourCells.lean). | [Occurrence audit](papers/README.md#build) |
| **Theorem H′**. Will the origin ever be live? | `CA.SerialLine.anyTick453` and `anyTick1739` in [Rule453](lean/Strong/Rule453/SerialPair.lean), `anyTick461` and `anyTick1227` in [Rule461](lean/Strong/Rule461/SerialPair.lean). [First hit](lean/Strong/Serial/SerialFinal.lean) gives even sampling (H) on the same list. | `python3 -B lean/Strong/check.py --serial --jobs 4` |
| **Finite-start computation, completeness corollary**. Arbitrary finite lists | [Reduction from a complete source](lean/Computability/Reductions.lean) and [serialized encoder](lean/Computability/Strong.lean) | [Mathlib supplement](lean/Computability/README.md#run-the-checks) |
| **Finite-start computation, Propositions 3–4**. One diagonal for clock and tape | [Packed controller](lean/Strong/Common/SerialRegister.lean), [register count](lean/Strong/Serial/Logic.lean) and [physical layout](lean/Strong/Serial/SerialHardware.lean). [SerialAudit](lean/Strong/Serial/SerialAudit.lean) checks the axiom sets. | `python3 -B lean/Strong/check.py --serial --jobs 4` |
| **Finite-start computation, Propositions 7–9**. Memory, timing and radius lower bounds | [Resource bounds](lean/Strong/README.md#resource-bounds) and [shared audit](lean/Strong/Common/OptimalAudit.lean). The general radius result uses a universal source with the given encoder as a computable subroutine. | Either finite-start build |
| **Theorem I**. One word at any position and time | [Eight probes](lean/Rule54/ShortDetector.lean), [the full word](lean/Rule54/Unrestricted.lean) and [its equality with the word used by Theorem J](lean/Rule54/variants/PlanarAudit.lean). [Appendix A](papers/census/census.pdf#page=35) follows the eight probes through rule 452. The [circuit supplement](papers/census/supplement.pdf#page=5) gives a 19-site test with a separate clock. [Appendix E](papers/census/census.pdf#page=41) works through a collision and its clearance checks. | Joint audit |
| **Theorem J**, its shorter-span corollary and Proposition 4. Printing the start on a single work tape | [Direct compilation of the printer](lean/Rule54/TuringLogspace.lean), [loader and output decoding](lean/Rule54/variants/LoaderAudit.lean), [combined program](lean/Rule54/variants/CombinedAudit.lean) and [lower bound for the original start](lean/Rule54/TuringLower.lean) | [Combined, Loader and Joint audits](papers/README.md#build) |
| **Theorem K**. Unrestricted occurrence in 335 classes, or 336 assuming Cook | [At most 12 cells in all 335 classes](lean/Rule54/SparseCount.lean) and [conditional extension](lean/Rule54/UnrestrictedCount.lean) | [Occurrence audit](papers/README.md#build) |
| **Theorem L and corollary**. Grid, sparse and filled-square tests on one logspace start | [Full statement](lean/Computability/TheoremL.lean), [distinct coordinates](lean/Rule54/DistinctObservers.lean), [tiled rectangles and change bitmaps](lean/Rule54/PrintedPlane.lean), [packet theorem](lean/Rule54/PlanarLogspace.lean) | [Printed and Planar audits](papers/README.md#build) |
| **Pattern occurrence, Lemma 5**. Decidability without confinement | [Affine rules](lean/Rule54/AffineRules.lean), [binary automaton](lean/Rule54/AffineAutomaton.lean) and [grid occurrence checker](lean/Rule54/AffineDecision.lean) | [Occurrence audit](papers/README.md#build) |
| [Circuit supplement, §1](papers/census/supplement.pdf). How to read each cell of Rule 110 | `CA.RunsRule110With` in [Rule110.lean](lean/Universal/Rule110.lean) | `lake build TheoremD` |
| [Circuit supplement, §3](papers/census/supplement.pdf#page=3). From finite checks to all generations | `CA.runs110_of_tower` in [Climb.lean](lean/Universal/Climb.lean) for the [25 JSON towers](lean/Universal/D/) and [the separate stripe proof for 81](lean/Universal/Stripe81.lean) | `lake build TheoremD` |
| [Circuit supplement, §3](papers/census/supplement.pdf#page=4). A cell in every lowest block of rule 3272 blinks forever on the all-ones input | `CA.R3272.blinks_forever`, `lowest_block` and `plane_blinks` in [Blink.lean](lean/Universal/Blink.lean) | `lake build TheoremD` |
| **Pattern occurrence, Proposition 5**. Four rules of Theorem D and their exchanges are not intrinsically universal, even with rectangular blocks and a shift | `CA.freezing_no_shifted_switching` and `CA.freezing_not_intrinsically_universal` in [Freezing.lean](lean/Universal/Freezing.lean) | `lake build` |

Both builds use the [catalogue](lean/Universal/Catalogue.lean) for the ten wire constructions and the 26 Rule 110 constructions. The timing construction [252/3087](lean/Theorem252.lean) and the blinking classes [453/1739](lean/Theorem453.lean) and [461/1227](lean/Theorem461.lean) complete the intrinsic list. [`CA.table_A`](lean/TheoremA.lean) checks all thirteen exchange numbers and the 26 distinct rule numbers. The same file derives `CA.theorem_A_numbered` and `CA.printed_costs` from one list of certified costs for the thirteen rules and their exchanges. The combined proof checks distinctness up to exchange, including all 167 [staggered encodings](data/staggered.csv).

The two parts of Theorem B share the [local observation in Bend.lean](lean/Universal/Bend.lean). `CA.Piece.rectangle` gives the geometry of each connected component. `CA.wires_are_straight` uses just B2a and B3 on and S2a off, leaving 512 numbered rules. With B0 and B1 off as well, `CA.stays_inside` and `CA.pieces_independent` apply to 128 numbered rules. Theorem B specialises these results to the twelve signal rules with B2a on. The separate [independence argument](lean/Universal/Independence.lean) only needs a condition on births that holds for 896 numbered rules. In [Widths.lean](lean/Universal/Widths.lean), `CA.Widths.signal_rules` lists exactly the 24 rules carrying either signal at some width of at least two. [Strip54.lean](lean/Rule54/Strip54.lean) checks the counts and confirms that the nine one-bit strips and the strip for 3156 satisfy both sets of conditions.

For the 25 towers in [rule110.json](data/rule110.json), `CA.Tower.Valid.checked_rows` in [Climb.lean](lean/Universal/Climb.lean) extends the finite tests to all input rows. `tiling` checks the seams, `assembly` identifies the packed blocks with the global orbit, and `decode` gives the readout at the specified coordinates. Theorem D follows by forgetting the costs in the verified table. The [worked example for rule 452](data/README.md#seam-histories-for-rule-452) explains the certificate data.

**[Rule 81 and its exchange 1887](papers/census/supplement.pdf#page=2).** The remaining class in Theorems D and G uses [Péter Naszvadi’s Rule 110 stripe](https://conwaylife.com/forums/viewtopic.php?p=128058#p128058). Adding two live cells at (30,22) and (49,20) in each 128 × 64 component gives Rule 54 with the same input and readout. Coordinates start at (0,0) in the component’s upper left, with x increasing rightwards and y downwards. The [two-cell proof](lean/Universal/Stripe81/Two.lean) uses an additional pulse state. [Stripe81.lean](lean/Universal/Stripe81.lean) covers the original Rule 110 layout and the three-cell Rule 54 variant with (40,32) added. All advance one generation every 516 ticks. Run [the two-cell checker](data/search/two81.py) with `python3 -B data/search/two81.py` or open the [three-cell example](data/stripe81-54.rle) and follow the [readout instructions](data/README.md#rule-81-on-a-cylinder).

[QueueTransfer.lean](lean/Rule54/QueueTransfer.lean) uses Theorem E twice. For Theorem A, run Rule 54 along every row and test the colour of zero at a pixel distinguishing the two blocks. For Theorem F, use the 296 direct codes. The staggered codes allow a finite dependence on the column number. [TowerTransfer.lean](lean/Rule54/TowerTransfer.lean) reads the same three bits on moving rows in Theorem G. Only the [strip in 1121](lean/Rule54/ShieldTransfer.lean) needs Cook’s word to enter the larger count. All use the same [sufficient form of Definition 2](lean/Rule54/Observation.lean).

[Proposition 2 of the intrinsic universality article](papers/intrinsic/intrinsic.pdf#page=24) shows that every intrinsically universal host in Definition 1 admits a fixed periodic exterior and a fixed square pattern for which occurrence anywhere at any time is computably enumerable complete. This remains true with the corner fixed at the origin. Allowing drift can separate the two searches. The [`periodic_at` reduction](lean/Rule54/UnrestrictedIntrinsic.lean) uses a spreading alarm with alternating colours. For a host of radius at most $R$ and a simulation of side $w$ and time $g$, the [filled square](lean/Rule54/IntrinsicAlarm.lean) has side $2Rg+2w$. The paper supplies the computability argument. Eleven of the thirteen classes have decidable pattern occurrence for finite changes to either uniform exterior.

## The two waves and the common clock supplement

[The clock construction](lean/Universal/Clock.lean) and [the two-wave construction](lean/Universal/Crossing.lean) share [the 13 by 13 blocks](lean/Universal/CrossingBlocks.lean). Both are included in the default build.

- [CA.Clock.Compiled.bound](lean/Universal/Clock/Bound.lean) gives the exact simulation for a circuit with a valid schedule. The [clock construction](lean/Universal/Clock/README.md) constructs such a schedule from an arbitrary local rule and gives the coordinates and gate counts. The Lean files check the routing, reset and cost, along with [parts of the circuit argument](lean/Universal/Clock/Logic.lean).
- The complete Lean proof of Theorem C uses the two-wave construction in Section 5.2. `CA.planar_vn_exact` gives its costs for any nonempty finite alphabet with the von Neumann neighbourhood. For two states, `CA.planar_binary_exact` gives side 650 and time 4,200 in U.

Both use only **pass** and **gate** in U. The [intermediate operations](lean/Universal/Full.lean) have seven families and thirteen port orders in all. The clock uses four. The [cubic two-wave layout](lean/Universal/WaveKinds.lean) uses nine, omitting `andA`, `andB`, `joinA` and `vetoB`. The second lookup has q³ rows crossing q³ columns from the first lookup. The first selects a triple (centre, west, north). The second proposes (output, east, south). At their intersection a veto kills the candidate if the proposed output disagrees with the rule. The square has L = 4 + 16q + 8q³ operations on each side. One round lasts 2L ticks. The side in U is 13L/2 cells and the time is 42L steps. See `CA.WaveExample.lookup3312` for all 64 test intersections in the binary example.

Section 5.3 [splits the centre symbol between the tables](papers/intrinsic/intrinsic.pdf#page=14) and stores the output in binary. The [balanced layout](lean/Universal/BalancedMacro.lean) gives side and time $O(q^{5/2}\sqrt{\log q})$ in all 26 hosts. The [two-block count](papers/intrinsic/intrinsic.pdf#page=5) and [composition through 3824](papers/intrinsic/intrinsic.pdf#page=6) give the same optimal order in every fixed intrinsically universal host of Definition 1. For each $q\ge4$, one target forces both lower bounds across all such hosts, even allowing a fixed translation per round. The constants may depend on the host. See [the proof guide](lean/Universal/README.md#matching-bounds-for-a-labelled-cross-rule) for the constants and hypotheses.

The fixed wiring `programOf` depends only on the target rule and alphabet. The block encoding `waveCode` and proof `waveRealizes` are in [Plane.lean](lean/Universal/Plane.lean). For any finite neighbourhood, [Radius.lean](lean/Universal/Radius.lean) routes one register along each offset path. With q symbols, m offsets and maximum Manhattan distance r (at least one), Section 5.4 gives q + (r − 1)qᵐ states and r ticks. Both U and V use this reduction.

### Smaller alphabets and tile sets

For binary targets of Manhattan radius three, [Section A of the intrinsic supplement](papers/intrinsic/optimisations.pdf) reduces the [disjoint construction](lean/Universal/Radius42.lean) from 42 states to 37 by [reusing states between phases](lean/Universal/Radius37.lean). Both constructions simulate one step in three updates without enlarging the grid.

Section B retains just one signal bit per tile in the street automaton V. This preserves the side and time of the cubic layout. The [four-picture criterion](lean/Universal/SmallStreet.lean) needs 64 local runs and four distinct pictures per orientation. The [checkerboard projection](lean/Universal/Checker.lean) reduces the test further to 40 runs. Both tests require exact reset and allow the [same time-dependent seams](lean/Universal/Tiles.lean) as the full test.

The existing certificates check all 128 runs for U. The ten `runs_U` theorems, `CA.R453.runs` and `CA.R461.runs` keep the factors `2 * W` and `G` explicit. [CA.banks_binary_exact](lean/TheoremA.lean) composes these for a binary cross in rule 3824, giving side 89,700 and time 365,400. In rule 252 the [corresponding costs](lean/Theorem252.lean) are 832,000 and 7,812,000.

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

Theorems E–G and I–L use a [separate checker](lean/Rule54/check.py) because the upstream proof uses Lean 4.23.0 and the main project uses Lean 4.37.1. From the repository root, run the command below with a C++17 compiler available to generate the [25 tower certificates](lean/Rule54/Circuits/generate.py). It downloads [the pinned Rule 54 source](https://github.com/SpectralOP/rule54/tree/2be37e794e10230edf76c3546af7b595976b7c4c), rebuilds Theorem A, the stripe for 81 and the shared tower and freezing proofs under Lean 4.23.0, checks 28,314 collision cases in 56 batches and audits the resulting proofs together. This command verifies the grid bound from a clean checkout. The [build notes](lean/Rule54/README.md#reproduce-from-the-repository-root) explain the two toolchains and the [kernel check](lean/Rule54/kernel/README.md).

```sh
python3 lean/Rule54/check.py --jobs 3
```

For Theorem K and Lemma 5 of the pattern occurrence article, add `--occurrence`. For Theorem L retain the `variants.py planar` output, then run [`printed.py`](lean/Rule54/printed.py) with the pinned Mathlib checkout. The [full sequence](papers/README.md#build) also checks the station programs for Theorem J and the shorter marker.

To keep a build for local lemmas or reuse its collision proofs, see [Retaining a joint build](lean/Rule54/README.md#retaining-a-joint-build). The [ordered circuit searches](data/README.md#ordered-circuits) and [four-tick test](lean/Rule54/BlockSearch.md#four-ticks) explain the limits of two simplifications.

The [one-state finite-start example](lean/Strong/Serial/SerialExample.lean) has width 8,071 and enable slot 2,097,152. The marked tape adds 59,346 variable sites and the blank tape 59,066. The [point queries](lean/Strong/README.md) check individual sites without enumerating the fixed hardware. The optional [parallel design](papers/finite-start/parallel.tex) in Appendix B processes pairs three slots apart instead of 36. It requires 635 more panel devices. Both builds compare their evaluations with the [published values](lean/Strong/manifest.json).

A single [finite-start library](lean/Strong/Strong.lean) exposes
`CA.Strong.correct` on machines and tapes and `CA.Strong.binary` on
arbitrary bit strings. Run `python3 -B lean/Strong/library.py --keep "$LIB"`
for an unused output directory. The [build guide](lean/Strong/README.md#one-import-for-both-layouts)
also covers reusing the four certificates and checking a standalone client.
The [Mathlib supplement](lean/Computability/README.md) proves
[completeness on arbitrary finite lists](lean/Computability/Reductions.lean)
for both schedules and both polarities. It also proves that the
[exact encoder](lean/Computability/Strong.lean) is primitive recursive
on arbitrary bit strings, including the machine table.

The [finite-start checker](lean/Strong/README.md#reproduce) builds both pairs with Lean 4.23.0. It imports the pinned machine compiler and needs no Rule 54 collision checks. It generates the layout tables under a temporary directory and audits the resulting proofs. Use a trusted retained build with `--reuse DIR` to skip the prerequisite build.

```sh
python3 -B lean/Strong/check.py --serial --jobs 4
# Optional benchmark in Appendix B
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
