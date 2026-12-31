# Universality in Two-State Isotropic Cellular Automata on the Square Grid

## Papers and proofs

Can a rule that simulates every planar cellular automaton still have a decidable pattern search? Banks’ rule 3506 does, **if the input is a finite change to a uniform plane**. Give it a repeating tiling instead, change finitely many cells, and a fixed square can signal the halting of any machine. The difference is what the background supplies before the input arrives.

The [four papers](papers/README.md) cover elementary Rule 54 on the line and 4,096 rules on the square grid. Exchanging the two colours pairs most rules, leaving 2,080 classes. The [reading guide](papers/README.md#following-a-proof) gives a short route into each construction. Build the PDFs with `make -C papers`.

**Rule numbers** follow [Wolfram’s convention](papers/README.md#reading-a-rule-number) throughout the papers and visualization. Lean identifiers, filenames and command arguments retain their original numbers. For example, `python3 -B papers/wolfram.py 3506` returns `3824`, the identifier for Banks’ rule in Lean.

| Paper | Question | Lean results |
|---|---|---|
| [Finite-Start Computation in Two-State Isotropic Cellular Automata on the Square Grid](papers/finite-start/finite-start.pdf) | Can a finite pattern on an initially empty plane perform an unbounded computation? | 1–3 |
| [Optimal Costs of Exact Square-Block Simulation and Thirteen Universal Classes of Two-State Isotropic Cellular Automata](papers/intrinsic/intrinsic.pdf) | How large and how slow must the blocks of a universal simulator be? | 1–5 |
| [A Fixed Halting Word and Linear-Size Inputs for Elementary Rule 54](papers/rule54/rule54.pdf) | Can one word detect a halt at any position and time, with both periodic tails fixed? | 1–5 |
| [Preserving Pattern Occurrence in Planar Cellular Automata](papers/census/census.pdf) | When does a planar simulation preserve a search over all translations and times? | 1–5 |

<sub>[Interactive visualization](https://moea.github.io/universal-automata/) · [Rule atlas](https://moea.github.io/universal-automata/#atlas) · [Banks’ rule 3506](https://moea.github.io/universal-automata/#atlas?wolfram=3506) · [Tape machine](https://moea.github.io/universal-automata/#machine) · [Block simulation](https://moea.github.io/universal-automata/#intrinsic) · [296 encodings](https://moea.github.io/universal-automata/#transfer) · [Eight probes](https://moea.github.io/universal-automata/#detector)</sub>

**Finite starts.** In 595 and 603 a [single diagonal](lean/Strong/README.md#autonomous-installation) serves as clock and tape. With a fixed interpreter, an $n$-bit machine and tape description gives a finite list of live cells within radius $O(n+1)$. [Printing their coordinates](papers/finite-start/finite-start.pdf#page=21) takes $O((n+1)\log(n+2))$ bits. The origin eventually lights if and only if the machine halts. On these lists the first hit is even, ten ticks after a packet reaches the [terminal](lean/Strong/Common/Beacon.lean). The uniform background itself alternates. Complement the starting plane and the test for 1087 and 1055. A [second terminal](lean/Computability/Marker.lean) permits an unrestricted search for **1001** (or **0110** after exchange) at any sufficiently large odd spacing. See the [literature comparison](papers/finite-start/strong-literature.md).

**Intrinsic simulation.** Thirteen classes simulate every planar cellular automaton by replacing each symbol with a square block. For $q$-state cross rules the optimal worst-case costs are $\Theta(q^5\log q)$ host cells per encoded target cell and $\Theta(q^{5/2}\sqrt{\log q})$ host ticks per target step. [Theorem 1](papers/intrinsic/intrinsic.pdf#page=4) gives a single family forcing both bounds in every fixed universal host, even with drift. Both bounds are attainable without drift. The [intrinsic supplement](papers/intrinsic/optimisations.pdf) gives each binary radius-three target its own 37-state simulator and also constructs fixed universal rules with four and six states.

**Elementary Rule 54.** Vukovic’s original rows already have fixed periodic tails and phases. [Theorem 1](papers/rule54/rule54.pdf#page=2) detects halting by a fixed word anywhere at any time and keeps the tails and phases fixed while shortening the input. For a fixed machine, a logspace printer emits $O(n+1)$ bits for the finite middle on an $n$-bit input. [Loading the tape](papers/rule54/rule54.pdf#page=15) takes exponentially many elementary Rule 54 steps. The [one-state example](papers/rule54/supplement.pdf#page=6) shows how large the constant in the length bound can be. On blank input the [same 8,071-bit stack as in finite-start](papers/finite-start/supplement.pdf#page=11) appears as a unary counter, giving more than $2^{8105}$ cells in the middle. The [loader](lean/Rule54/Logspace.md) builds the other counter during the evolution.

**Planar pattern occurrence.** In at least **262 classes**, a pattern occurs anywhere on a Rule 54 orbit if and only if its encoding occurs anywhere on the corresponding planar orbit. This holds for every starting row and every finite pattern containing both colours. In 236 direct classes one host site per source site suffices. A [guarded readout](papers/census/census.pdf#page=2) recovers an entire generation from one nonconstant line in 26 circuit classes. It needs two extra sites in 25 classes and four in the other.

**Fixed halting tests.** In **335 classes (650 rules)**, each rule has a logspace printer that describes the initial plane using at most five tiled rectangles. The description takes $O(n+1)$ bits on an $n$-bit input. Three fixed tests on that same plane each detect exactly the halting instances. One reads three sites on a grid. The others search anywhere for a sparse pattern or a fully specified square. The sparse test uses at most ten sites in 334 classes (648 rules) and twelve for 131 and its exchange, 1775. They may succeed at different places and times. A malformed input to the printer yields a valid plane on which all three fail. In **82 classes (152 rules)** the [printer can give just the changes](lean/Rule54/ChangePrinter.lean) to a suitable reference plane fixed for that rule. In **42 of these 82 classes**, [changing the background](papers/census/census.pdf#page=18) to either uniform plane makes all three searches decidable.

For the simplest planar example, stack identical copies of a row. Rule 766 now runs elementary Rule 54 on every row. Its [eight-bit halt signal](lean/Rule54/Unrestricted.md) works even between simulated steps. The [census supplement](papers/census/supplement.pdf) opens with a linked index of all 335 classes. For unrestricted rectangle occurrence, assuming [Cook’s Rule 110 compiler](lean/Rule54/Reduction.lean) adds 1283 and its exchange 1785. The three tests on a common input still cover **335 classes**.

**Point prediction** asks a different question. Given a time in unary and a finite square on a zero exterior, is the origin live at that time? [Proposition 3 of the Rule 110 note](papers/census/rule110.pdf#page=7) proves P-completeness under logspace reductions for the thirteen intrinsic classes. The complexity argument is on paper. Lean checks the simulations.

| Directory | Contents |
|---|---|
| [`papers/`](papers/README.md) | Manuscripts, [proof index](papers/proofs.md) and build targets |
| [`lean/`](lean) | the [Lake project](lean/lakefile.toml) for the intrinsic results and Rule 110 circuits, with a [guide to the intrinsic simulations](lean/Universal/README.md) |
| [`lean/Rule54/`](lean/Rule54/README.md) | the Rule 54 and planar proofs, searches and catalogue counts |
| [`lean/Strong/`](lean/Strong/README.md) | [`import Strong`](lean/Strong/README.md#one-import-for-both-layouts) gives the first-hit theorem for both hosts and both layouts |
| [`lean/Computability/`](lean/Computability/README.md) | Mathlib proofs of finite-start completeness and primitive recursive serialization |
| [`data/`](data/README.md) | the patterns as text, for reading and for use in other programs |

## What is proved

Each paper numbers its theorems locally. The Rule 110 circuit theorem now appears as Theorem 1 of a [separate note](papers/census/rule110.pdf). See the [proof index](papers/proofs.md) for the corresponding builds and pages.

Run Lake commands in [`lean/`](lean) and the Python commands from the repository root. The [build instructions](#checking-the-proofs) give the full sequence, timings and memory requirements.

| Result | Lean statements and files | Command |
|---|---|---|
| **Fixed-grid lower bound**. 335 classes and 650 numbered rules unconditionally, 336 and 652 assuming Cook | `CA.Weak.lower_bound` in [UniversalCount.lean](lean/Rule54/UniversalCount.lean) and `CA.Weak.three_grid_bound` in [LowerBound.lean](lean/Rule54/LowerBound.lean). [How to read the hypotheses](lean/Rule54/README.md#the-combined-lower-bound) | `python3 lean/Rule54/check.py --jobs 3` |
| Definition 1. Simulations compose and survive exchange of live and dead | `CA.Runs`, `CA.Sim`, `CA.Simulates` in [Basic.lean](lean/Universal/Basic.lean), `CA.Simulates.trans` in [Composition.lean](lean/Universal/Composition.lean) and `CA.Simulates.exch` in [Rules.lean](lean/Universal/Rules.lean) | `lake build TheoremA` |
| **[Intrinsic Theorem 1](papers/intrinsic/intrinsic.pdf#page=4)**. Optimal costs in every universal host | [`CA.Balanced.optimal_costs_in_universal_hosts`](lean/BalancedHosts.lean) transfers a single hard family from rule 3506 to every universal host | `lake build BalancedHosts` |
| **[Intrinsic Theorem 2](papers/intrinsic/intrinsic.pdf#page=14)**. Thirteen rules and their exchanges are intrinsically universal | `CA.thirteen_universal_classes` in [TheoremA.lean](lean/TheoremA.lean) combines six wire and three particle designs. `CA.shared_tiles` identifies the repeated tables. | `lake build TheoremA` |
| **[Intrinsic Theorem 3](papers/intrinsic/intrinsic.pdf#page=14)**. One hard target for all 4,096 rules and uniform bounds for the thirteen classes | The joint lower bound is proved on paper. For a separate hard target per host, [`CA.Balanced.uniform_costs_for_thirteen_classes`](lean/BalancedHosts.lean) combines the [balanced construction](lean/Universal/BalancedPlane.lean) with the [two-block count](lean/Universal/BlockLower.lean) | `lake build BalancedHosts` |
| **[Intrinsic Theorem 4](papers/intrinsic/intrinsic.pdf#page=14)**. The street automaton U is intrinsically universal | `CA.planar_street_universal` in [Crossing.lean](lean/Universal/Crossing.lean), using [Macro.lean](lean/Universal/Macro.lean), [Plane.lean](lean/Universal/Plane.lean) and [Radius.lean](lean/Universal/Radius.lean) | `lake build Universal.Crossing` |
| **[Intrinsic supplement, Theorem 5](papers/intrinsic/optimisations.pdf#page=10)**. In the twelve rules with B2a on that carry either signal, each filled component of a still pattern containing a 2 × 2 square consists of whole rows or whole columns. Pieces evolve independently if all initial live cells lie in the filled support | `CA.still_wire_geometry` and `CA.still_wire_independence` in [Signals.lean](lean/Universal/Signals.lean), using [Bend.lean](lean/Universal/Bend.lean) | `lake build Universal.Signals` |
| [Lemma 3](papers/intrinsic/intrinsic.pdf#page=15). Seven operation families on the streets | `CA.blocks13_exact` in [CrossingBlocks.lean](lean/Universal/CrossingBlocks.lean) for all [thirteen operations](lean/Universal/Full.lean). [Clock/Four.lean](lean/Universal/Clock/Four.lean) restricts these to four | `lake build Universal.Clock` |
| [Supplementary Lemma 2′](papers/intrinsic/optimisations.pdf#page=3). In the cubic layout the two waves reset the workspace on every round | `CA.waveRealizes` and `CA.street_vn_exact` in [Plane.lean](lean/Universal/Plane.lean) | `lake build Universal.Plane` |
| [Lemma 4](papers/intrinsic/intrinsic.pdf#page=16). The tile checks give a simulation of U | `CA.TileSet.sharedSeams`, `assembly`, `decode`, `runs_U` and `simulates` in [Tiles.lean](lean/Universal/Tiles.lean) and the [checks for each rule](lean/Universal/Tiles/) | `lake build TheoremA` |
| **[Compact cubic layout, §6.2](papers/intrinsic/intrinsic.pdf#page=17)**. Smaller side and delay in all 26 hosts | `CA.Compact.planar_binary_exact` in [Compact.lean](lean/Universal/Compact.lean) and `CA.Compact.host_vn_exact` in [CompactHosts.lean](lean/Universal/CompactHosts.lean) | `lake build Universal.CompactHosts` |
| [Section 8](papers/intrinsic/intrinsic.pdf#page=20) and [clock construction](lean/Universal/Clock/README.md). Cost of a scheduled circuit | `CA.Clock.Compiled.bound` in [Clock/Bound.lean](lean/Universal/Clock/Bound.lean) and the other [clock proofs](lean/Universal/Clock/) | `lake build Universal.Clock` |
| [Supplementary Lemma 5](papers/intrinsic/optimisations.pdf#page=9). Which rules carry the two signals | `CA.banks_signal_rules`, `CA.wide_signal_rules` and `CA.two_phase_rules` in [Signals.lean](lean/Universal/Signals.lean) | `lake build Universal.Signals` |
| [Supplementary §C.2](papers/intrinsic/optimisations.pdf#page=11). A missing cell stops the signal | `CA.absorber` in [Absorber.lean](lean/Universal/Absorber.lean) | `lake build` |
| **[Intrinsic supplement, Proposition 3](papers/intrinsic/optimisations.pdf#page=1)**. For each binary radius-three rule, a 37-state simulator taking three steps | `CA.Radius37.binary` in [Radius37.lean](lean/Universal/Radius37.lean) | `lake build Universal.Radius37` |
| **[Intrinsic supplement, Proposition 4](papers/intrinsic/optimisations.pdf#page=7)**. Four- and six-state intrinsically universal cross rules | [Four.lean](lean/Universal/Four.lean), [Six.lean](lean/Universal/Six.lean) and the projected street in [Checker.lean](lean/Universal/Checker.lean) | `lake build Universal` |
| [Intrinsic supplement, §B.2](papers/intrinsic/optimisations.pdf#page=7). One signal bit per tile and the 64-run test | `CA.SmallStreet.small_universal`, `compact_vn_exact`, `universal_64_runs` and `noSingleKind` in [SmallStreet.lean](lean/Universal/SmallStreet.lean) | `lake build Universal.SmallStreet` |
| **[Rule 54 Theorem 1](papers/rule54/rule54.pdf#page=2)**. Fixed tails and fixed targets for arbitrary machine descriptions | [Fixed interpreter](lean/Computability/Interpreter.lean) and [printed display](lean/Rule54/LoaderAlignment.lean) | [Printed and Planar audits](papers/README.md#build) |
| **[Rule 54 Theorem 2](papers/rule54/rule54.pdf#page=3)**. Three dead cells on a fixed grid detect halting in Rule 54 | `Detector.rule54_fixed_grid` in [Complete.lean](lean/Rule54/Complete.lean) | `python3 lean/Rule54/check.py --jobs 3` |
| **[Rule 54 Theorem 3](papers/rule54/rule54.pdf#page=10)**. One word at any position and time | [Eight probes](lean/Rule54/ShortDetector.lean), [the full word](lean/Rule54/Unrestricted.lean) and [its equality with the word used by Theorem 4](lean/Rule54/variants/PlanarAudit.lean). [Planar Appendix F](papers/census/supplement.pdf#page=10) follows the eight probes through rule 594. An [alternative proof](papers/census/clock.pdf) uses a separate clock and 19 sites. [Rule 54 Appendix A](papers/rule54/supplement.pdf) works through a collision and its clearance checks. | Joint audit |
| **[Rule 54 Theorem 4](papers/rule54/rule54.pdf#page=12)**, [Proposition 1](papers/rule54/rule54.pdf#page=12) and the [shorter marker in Appendix C](papers/rule54/supplement.pdf#page=8). Printing the start on a single work tape | [Direct compilation of the printer](lean/Rule54/TuringLogspace.lean), [loader and output decoding](lean/Rule54/variants/LoaderAudit.lean), [combined program](lean/Rule54/variants/CombinedAudit.lean) and [lower bound for the original start](lean/Rule54/TuringLower.lean) | [Combined, Loader and Joint audits](papers/README.md#build) |
| **[Rule 54 Theorem 5](papers/rule54/rule54.pdf#page=16)**. A marked row for planar transfer | [Shared statement](papers/shared/marked-row.tex) and [alignment](lean/Rule54/LoaderAlignment.lean) | Planar audit |
| **[Census Theorem 1](papers/census/census.pdf#page=2)**. Mixed patterns and filled rectangles in 26 circuit classes | [Row recovery](lean/Rule54/CircuitOccurrence.lean), [block interiors](lean/Rule54/CircuitPictures.lean), [rectangles](lean/Rule54/CircuitRectangles.lean) and [all layouts](lean/Rule54/CircuitCatalogue.lean) | [Joint and Occurrence audits](papers/README.md#build) |
| **[Census Theorem 2](papers/census/census.pdf#page=7)**. Single-use circuits run Rule 54 in 26 classes | `CA.Weak.circuits` and `CA.Weak.all_towers54` in [LowerBound.lean](lean/Rule54/LowerBound.lean). [UniversalCount.lean](lean/Rule54/UniversalCount.lean) proves `CA.Weak.separation` for four of them | Joint audit |
| **[Census Theorem 3](papers/census/census.pdf#page=9)**. Direct Rule 54 encodings for 296 classes and their exchanges | [Complete.lean](lean/Rule54/Complete.lean), [Periodic.lean](lean/Rule54/Periodic.lean), [Window.lean](lean/Rule54/Window.lean), [Pairs.lean](lean/Rule54/Pairs.lean), [StaggeredCodes.lean](lean/Rule54/StaggeredCodes.lean) and [StaggeredPairs.lean](lean/Rule54/StaggeredPairs.lean). The [common reduction](lean/Rule54/Reduction.lean) proves the exchange argument. | Joint audit |
| **[Census corollary to Theorem 3](papers/census/census.pdf#page=10)**. One probe per site for mixed queries in 236 classes and all queries in 88 of them | [MixedDirect.lean](lean/Rule54/MixedDirect.lean) | Occurrence audit |
| **[Census Theorem 4](papers/census/census.pdf#page=11)**. Unrestricted search in direct simulations | [Aligned displays](lean/Rule54/DirectOccurrence.lean) and [guard catalogue](lean/Rule54/SparseCatalogue.lean) | Joint and Occurrence audits |
| **[Census Theorem 5](papers/census/census.pdf#page=14)**. Grid, sparse and fully specified square tests on one logspace start | [Full statement and `literal_ten` for 334 classes (648 rules)](lean/Computability/TheoremL.lean), [distinct coordinates](lean/Rule54/DistinctObservers.lean), [tiled rectangles and change bitmaps](lean/Rule54/PrintedPlane.lean), [packet theorem](lean/Rule54/PlanarLogspace.lean) | [Printed and Planar audits](papers/README.md#build) |
| **[Rule 110 note, Theorem 1](papers/census/rule110.pdf#page=3)**. Single-use circuits run Rule 110 in the same 26 classes | `CA.theorem_D`, `CA.table_D` and `CA.tableD_delay` (including [the parameters in Table 1](papers/census/rule110.pdf#page=3)) in [TheoremD.lean](lean/TheoremD.lean) | `lake build TheoremD` |
| **[Rule 110 note, Proposition 2](papers/census/rule110.pdf#page=5)**. Rule 1283 runs Rule 110 in a 21-row strip | `CA.Direct110.Shield.orbit` in [Shield.lean](lean/Rule54/Shield.lean) and `CA.Weak.strip110_read` in [ShieldTransfer.lean](lean/Rule54/ShieldTransfer.lean) | Same Python command |
| **Pattern occurrence**. Counting rules and exchange classes | `CA.Weak.lower_bound` in [UniversalCount.lean](lean/Rule54/UniversalCount.lean), `Detector.Counts.catalogue` and `Detector.Counts.comparison` in [Counts.lean](lean/Rule54/Counts.lean) | Same Python command |
| **Pattern occurrence, finite changes**. 82 classes and 152 numbered rules with unrestricted observation | `CA.Weak.sparse_finite_bound` in [SparseCount.lean](lean/Rule54/SparseCount.lean) combines the [43 direct bands](lean/Rule54/SparseCatalogue.lean), [26 circuits](lean/Rule54/UnrestrictedCensus.lean) and [13 intrinsic hosts](lean/Rule54/FourCells.lean). | [Occurrence audit](papers/README.md#build) |
| **Planar census and Rule 110 note**. Unrestricted occurrence in 335 classes, or 336 assuming Cook | [At most 12 cells in all 335 classes](lean/Rule54/SparseCount.lean) and [conditional extension](lean/Rule54/UnrestrictedCount.lean) | [Occurrence audit](papers/README.md#build) |
| **Planar supplement, Appendix H**. Deciding grid occurrence for the affine rules | [Affine rules](lean/Rule54/AffineRules.lean), [binary automaton](lean/Rule54/AffineAutomaton.lean) and [grid occurrence checker](lean/Rule54/AffineDecision.lean) | [Occurrence audit](papers/README.md#build) |
| **[Planar Appendix H](papers/census/supplement.pdf#page=12)**. Grid occurrence is decidable in at least 26 classes (46 rules) on tiled starts and 809 classes (1,584 rules) on uniform exteriors | [Combined procedures](lean/Rule54/WalkDecision.lean), [short orbits](lean/Rule54/ShortDecision.lean) and [equal neighbours](lean/Rule54/FrozenDecision.lean) | [Occurrence audit](papers/README.md#build) |
| [Rule 110 note, §1](papers/census/rule110.pdf). How to read each cell of Rule 110 | `CA.RunsRule110With` in [Rule110.lean](lean/Universal/Rule110.lean) | `lake build TheoremD` |
| [Rule 110 note, §1.2](papers/census/rule110.pdf#page=3). From finite checks to all generations | `CA.runs110_of_tower` in [Climb.lean](lean/Universal/Climb.lean) for the [25 JSON towers](lean/Universal/D/) and [the separate stripe proof for 131](lean/Universal/Stripe81.lean) | `lake build TheoremD` |
| [Rule 110 note, §1.2](papers/census/rule110.pdf#page=4). A cell in every lowest block of rule 3098 blinks forever on the all-ones input | `CA.R3272.blinks_forever`, `lowest_block` and `plane_blinks` in [Blink.lean](lean/Universal/Blink.lean) | `lake build TheoremD` |
| **Census Proposition 4**. Four of the Rule 110 circuit hosts and their exchanges fail intrinsic universality even with rectangular blocks and a shift | `CA.freezing_no_shifted_switching` and `CA.freezing_not_intrinsically_universal` in [Freezing.lean](lean/Universal/Freezing.lean) | `lake build` |
| **[Finite-start Theorem 1](papers/finite-start/finite-start.pdf#page=3)**. Halting at the origin | `CA.SerialLine.anyTick453` and `anyTick1739` in [Rule453](lean/Strong/Rule453/SerialPair.lean), `anyTick461` and `anyTick1227` in [Rule461](lean/Strong/Rule461/SerialPair.lean). [First hit](lean/Strong/Serial/SerialFinal.lean) gives even sampling on the same list. | `python3 -B lean/Strong/check.py --serial --jobs 4` |
| **[Finite-start Theorem 2](papers/finite-start/finite-start.pdf#page=19)**. Four-site occurrence anywhere | [`CA.Strong.marker_large`](lean/Strong/Strong.lean) gives the physical reduction. [`CA.Effective.marker_complete`](lean/Computability/Marker.lean) proves completeness. | [Mathlib supplement](lean/Computability/README.md#run-the-checks) |
| **[Finite-start Theorem 3](papers/finite-start/finite-start.pdf#page=24)**. Decidable occurrence in 804 exchange classes | [Diamond confinement and counts](lean/Rule54/Diamond.lean) and the [grid decision procedure](lean/Rule54/GridDecision.lean) | Joint audit |
| **Finite-start computation, completeness corollary**. Arbitrary finite lists | [Reduction from a complete source](lean/Computability/Reductions.lean) and [serialized encoder](lean/Computability/Strong.lean) | [Mathlib supplement](lean/Computability/README.md#run-the-checks) |
| **Finite-start computation, Propositions 3–5**. One diagonal for clock and tape | [Packed controller](lean/Strong/Common/SerialRegister.lean), [register count](lean/Strong/Serial/Logic.lean) and [physical layout](lean/Strong/Serial/SerialHardware.lean). [SerialAudit](lean/Strong/Serial/SerialAudit.lean) checks the axiom sets. | `python3 -B lean/Strong/check.py --serial --jobs 4` |
| **Finite-start computation, Propositions 6–7 and supplement, Appendix D**. Memory, timing and radius lower bounds | [Resource bounds](lean/Strong/README.md#resource-bounds) and [shared audit](lean/Strong/Common/OptimalAudit.lean). The general radius result uses a universal source with the given encoder as a computable subroutine. | Either finite-start build |

Both builds use the [catalogue](lean/Universal/Catalogue.lean) for the ten wire constructions and the 26 Rule 110 constructions. The timing construction [474/3149](lean/Theorem252.lean) and the blinking classes [595/1087](lean/Theorem453.lean) and [603/1055](lean/Theorem461.lean) complete the intrinsic list. [`CA.intrinsic_exchange_table`](lean/TheoremA.lean) checks all thirteen exchange numbers and the 26 distinct rule numbers. The same file derives `CA.intrinsic_numbered_hosts` and `CA.printed_costs` from one list of certified costs for the thirteen rules and their exchanges. The combined proof checks distinctness up to exchange, including all 167 [staggered encodings](data/staggered.csv).

The two parts of intrinsic Theorem 5 share the [local observation in Bend.lean](lean/Universal/Bend.lean). `CA.Piece.rectangle` gives the geometry of each connected component. `CA.wires_are_straight` uses just B2a and B3 on and S2a off, leaving 512 numbered rules. With B0 and B1 off as well, `CA.stays_inside` and `CA.pieces_independent` apply to 128 numbered rules. Theorem 5 specialises these results to the twelve signal rules with B2a on. The separate [independence argument](lean/Universal/Independence.lean) only needs a condition on births that holds for 896 numbered rules. In [Widths.lean](lean/Universal/Widths.lean), `CA.Widths.signal_rules` lists exactly the 24 rules carrying either signal at some width of at least two. [Strip54.lean](lean/Rule54/Strip54.lean) checks the counts and confirms that the nine one-bit strips and the strip for 3266 satisfy both sets of conditions.

For the 25 towers in [rule110.json](data/rule110.json), `CA.Tower.Valid.checked_rows` in [Climb.lean](lean/Universal/Climb.lean) extends the finite tests to all input rows. `tiling` checks the seams, `assembly` identifies the packed blocks with the global orbit, and `decode` gives the readout at the specified coordinates. Theorem 1 of the Rule 110 note follows by forgetting the costs in the verified table. The [worked example for rule 594](data/README.md#seam-histories-for-rule-594) explains the certificate data.

**[Rule 131 and its exchange 1775](papers/census/rule110.pdf#page=2).** The remaining class in both circuit constructions uses [Péter Naszvadi’s Rule 110 stripe](https://conwaylife.com/forums/viewtopic.php?p=128058#p128058). Adding two live cells at (30,22) and (49,20) in each 128 × 64 component gives Rule 54 with the same input and readout. Coordinates start at (0,0) in the component’s upper left, with x increasing rightwards and y downwards. The [two-cell proof](lean/Universal/Stripe81/Two.lean) uses an additional pulse state. [Stripe81.lean](lean/Universal/Stripe81.lean) covers the original Rule 110 layout and the three-cell Rule 54 variant with (40,32) added. All advance one generation every 516 ticks. Run [the two-cell checker](data/search/two81.py) with `python3 -B data/search/two81.py` or open the [three-cell example](data/stripe81-54.rle) and follow the [readout instructions](data/README.md#rule-131-on-a-cylinder).

[QueueTransfer.lean](lean/Rule54/QueueTransfer.lean) uses the fixed-grid test of Rule 54 Theorem 2 twice. For the thirteen universal classes, run Rule 54 along every row and test the colour of zero at a pixel distinguishing the two blocks. For census Theorem 3, use the 296 direct codes. The staggered codes allow a finite dependence on the column number. [TowerTransfer.lean](lean/Rule54/TowerTransfer.lean) reads the same three bits on moving rows in census Theorem 2. Only the [strip in 1283](lean/Rule54/ShieldTransfer.lean) needs Cook’s word to enter the larger count. All use the same [sufficient form of Definition 2](lean/Rule54/Observation.lean).

[Proposition 2 of the intrinsic universality article](papers/intrinsic/intrinsic.pdf#page=18) shows that every intrinsically universal host in Definition 1 admits a fixed periodic exterior and a fixed square pattern for which occurrence anywhere at any time is computably enumerable complete. This remains true with the corner fixed at the origin. The same start admits an unrestricted test on four equally spaced vertical sites. Allowing drift can separate the two square searches. The [`periodic_at` reduction](lean/Rule54/UnrestrictedIntrinsic.lean) uses a spreading alarm with alternating colours. For a host of radius at most $R$ and a simulation of side $w$ and time $g$, the [filled square](lean/Rule54/IntrinsicAlarm.lean) has side $2Rg+2w$. The paper supplies the computability argument. Eleven of the thirteen classes have decidable pattern occurrence for finite changes to either uniform exterior.

## The two waves and the common clock supplement

[The clock construction](lean/Universal/Clock.lean) and [the two-wave construction](lean/Universal/Crossing.lean) share [the 13 by 13 blocks](lean/Universal/CrossingBlocks.lean). Both are included in the default build.

- [CA.Clock.Compiled.bound](lean/Universal/Clock/Bound.lean) gives the exact simulation for a circuit with a valid schedule. The [clock construction](lean/Universal/Clock/README.md) constructs such a schedule from an arbitrary local rule and gives the coordinates and gate counts. The Lean files check the routing, reset and cost, along with [parts of the circuit argument](lean/Universal/Clock/Logic.lean).
- The Lean proof of intrinsic Theorem 4 uses the cubic lookup in [Supplementary Appendix B.1](papers/intrinsic/optimisations.pdf#page=3). `CA.planar_vn_exact` gives its costs for any nonempty finite alphabet with the von Neumann neighbourhood. For two states, `CA.planar_binary_exact` gives side 650 and time 4,200 in U.

Both use only **pass** and **gate** in U. The [intermediate operations](lean/Universal/Full.lean) have seven families and thirteen port orders in all. The clock uses four. The [original cubic and balanced layouts](lean/Universal/WaveKinds.lean) both omit `andA`, `andB`, `joinA` and `vetoB`, leaving nine operations. In the cubic layout the second lookup has q³ rows crossing q³ columns from the first lookup. The first selects a triple (centre, west, north). The second proposes (output, east, south). At their intersection a veto kills the candidate if the proposed output disagrees with the rule. The square has L = 4 + 16q + 8q³ operations on each side. One round lasts 2L ticks. The side in U is 13L/2 cells and the time is 42L steps. See `CA.WaveExample.lookup3312` for all 64 test intersections in the binary example.

For $q\ge2$ the [compact cubic layout](papers/intrinsic/optimisations.pdf#page=6) places a clearing row between the last two storage rows. Both clearing rows now use the same port order, leaving [eight operations](lean/Universal/Compact.lean). The side is $L=16q+8q^3-8$. For a binary cross this gives side 44 and delay 176 in X, hence side 572 and delay 3,696 in U. In every physical host, both the block side and the number of host ticks per target step fall by 12%.

Section 4.2 [splits the centre symbol between the tables](papers/intrinsic/intrinsic.pdf#page=6) and stores the output in binary. The [balanced layout](lean/Universal/BalancedMacro.lean) gives side and time $O(q^{5/2}\sqrt{\log q})$ in all 26 hosts. The [two-block count](papers/intrinsic/intrinsic.pdf#page=5) gives the matching lower bound. The [proof using the operation automaton](papers/intrinsic/intrinsic.pdf#page=13) transfers these bounds to every fixed intrinsically universal host of Definition 1. Lean applies the same transfer with [3506 as reference host](lean/BalancedHosts.lean). For each $q\ge4$, one target forces both lower bounds across all such hosts, even allowing a fixed translation per round. The constants may depend on the host. See [the proof guide](lean/Universal/README.md#matching-bounds-for-a-labelled-cross-rule) for the constants and hypotheses.

The fixed wiring `programOf` depends only on the target rule and alphabet. The original cubic block encoding `waveCode` and proof `waveRealizes` are in [Plane.lean](lean/Universal/Plane.lean). For any finite neighbourhood, [Radius.lean](lean/Universal/Radius.lean) routes one register along each offset path. With q symbols, m offsets and maximum Manhattan distance r (at least one), the radius reduction gives q + (r − 1)qᵐ states and r ticks. Both U and V use this reduction.

### Smaller alphabets and tile sets

For binary targets of Manhattan radius three, [Section A of the intrinsic supplement](papers/intrinsic/optimisations.pdf) reduces the [disjoint construction](lean/Universal/Radius42.lean) from 42 states to 37 by [reusing states between phases](lean/Universal/Radius37.lean). Both constructions simulate one step in three updates without enlarging the grid.

Section B retains just one signal bit per tile in the street automaton V. This preserves the side and time of the original cubic layout. The [four-picture criterion](lean/Universal/SmallStreet.lean) needs 64 local runs and four distinct pictures per orientation. The 40-run [checkerboard criterion](lean/Universal/Checker.lean) establishes universality by distinguishing the cubic storage exits. Both tests require exact reset and allow the [same time-dependent seams](lean/Universal/Tiles.lean) as the full test.

The existing certificates check all 128 runs for U. The ten `runs_U` theorems, `CA.R453.runs` and `CA.R461.runs` keep the factors `2 * W` and `G` explicit. For the original cubic layout, [CA.banks_binary_exact](lean/TheoremA.lean) composes these for a binary cross in rule 3506, giving side 89,700 and time 365,400. In rule 474 the [corresponding costs](lean/Theorem252.lean) are 832,000 and 7,812,000. The [compact layout](lean/Universal/CompactHosts.lean) gives side 78,936 and delay 321,552 in 3506 and side 732,160 and delay 6,874,560 in 474.

## Timed particles in Rule 474

One step of the street automaton U takes **1,860 ticks** on a **1,280 × 1,280 block** per cell. Its four tiles each have side 640. Both bit values use a three-site particle. A one arrives earlier. Two clocks inside each tile provide reference pulses and return to their starting pictures after every step.

Run `lake build Theorem252` in [lean/](lean) to check [the simulation and both universality theorems](lean/Theorem252.lean). The kernel checks all 128 combinations of kind, orientation, old bits and inputs. At tick 176 the four choices of old bits have converged. The [proof of this split](lean/Theorem252/Split.lean) lets the four runs share their remaining 1,684 updates. [The layout](data/search/rule252/layout.py) and [the reconstruction instructions](data/README.md#the-patterns) give the geometry and starting patterns. Lean checks the supplied data independently of the generator.

## The blinking classes

Open [the local replay](data/461.html) in a browser and select [Rule 595](data/461.html#595) or [Rule 603](data/461.html#603). A moving particle represents a bit on an alternating background. Period-four devices steer it, inhibit it, or split it. In 603 the [two tiles](data/tiles/461.txt) have side 176 and delay 868. Four rotated tiles give an exact block of side 352 for one street cell. Turning off birth at two opposite neighbours gives Rule 595. Its [two tiles](data/tiles/453.txt) use a five-cell intermediate particle in the gate. They have side 280 and delay 1,128, so a street cell has side 560. The [time-dependent seam proof](lean/Universal/Tiles.lean) and all 128 local computations per rule use the Lean kernel.

## Using the patterns

The [data README](data/README.md) describes the [nine sets of tiles](data/tiles/), the [25 Rule 110 towers](data/rule110.json), the [stripe in rule 131](data/README.md#rule-131-on-a-cylinder) and the [experimental examples](data/not-proved/). For Rule 110, see the [coordinate conversion and worked example for rule 3376](data/README.md#rule-110-readout-coordinates). Run [`python3 data/check_patterns.py`](data/check_patterns.py) from the repository root to [compare the patterns with their Lean definitions](data/README.md#checking-the-patterns).

## Checking the proofs

Install Lean with [elan](https://github.com/leanprover/elan). It fetches the version specified in [`lean/lean-toolchain`](lean/lean-toolchain). The Lean proofs for intrinsic simulation and Theorem 1 of the Rule 110 note require no external library. The joint choice of a hard target in intrinsic Theorem 3 has a written proof. Run these commands from the repository root.

```
cd lean
lake build              # the general theory, with intrinsic Theorems 4 and 5
lake build TheoremA     # includes all three particle constructions
lake build BalancedHosts  # optimal costs for the thirteen classes and for arbitrary universal hosts
lake build TheoremD
```

| command | time | memory |
|---|---|---|
| General theory and ten wire proofs, before adding the particle constructions | 1 to 2 minutes | about 12 GB (allow 16 GB) |
| `lake build TheoremD` | about 12 minutes | about 6 GB |

These earlier measurements on a computer with 18 cores exclude the four- and six-state proofs, all three particle constructions and the separate stripe proof for 131. With prerequisites cached, the additional kernel checks took about three minutes for 603 and five minutes for 595. The Rule 474 check takes about two minutes with the general theory cached. Its eight groups of timing checks run in sequence to limit memory use. The 25 files in [Universal/D](lean/Universal/D/) form two import chains from `R452` to `R3784` and from `R1476` to `R3808`. This allows two large certificate checks at a time. Each check can require 1–4 GB of memory. The individual patterns and proofs are independent of this scheduling choice.

`lake build Audit` checks the headline results of the main project together and fails on dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The Rule 54 and finite-start builds run their own audits.

Census Theorems 1–5 use a [separate checker](lean/Rule54/check.py) because the upstream proof uses Lean 4.23.0 and the main project uses Lean 4.37.1. From the repository root, run the command below with a C++17 compiler available to generate the [25 tower certificates](lean/Rule54/Circuits/generate.py). It downloads [the pinned Rule 54 source](https://github.com/SpectralOP/rule54/tree/2be37e794e10230edf76c3546af7b595976b7c4c), rebuilds the intrinsic hosts, the stripe for 131 and the shared tower and freezing proofs under Lean 4.23.0, checks 28,314 collision cases in 56 batches and audits the resulting proofs together. This command verifies the grid bound from a clean checkout. The [build notes](lean/Rule54/README.md#reproduce-from-the-repository-root) explain the two toolchains and the [kernel check](lean/Rule54/kernel/README.md).

```sh
python3 lean/Rule54/check.py --jobs 3
```

For unrestricted planar searches and the decision procedures, add `--occurrence`. For census Theorem 5 retain the `variants.py planar` output, then run [`printed.py`](lean/Rule54/printed.py) with the pinned Mathlib checkout. The [full sequence](papers/README.md#build) also checks the station programs for Rule 54 Theorem 4 and the shorter marker.

To keep a build for local lemmas or reuse its collision proofs, see [Retaining a joint build](lean/Rule54/README.md#retaining-a-joint-build). The [ordered circuit searches](data/README.md#ordered-circuits) and [four-tick test](lean/Rule54/BlockSearch.md#four-ticks) explain the limits of two simplifications.

The [one-state finite-start example](lean/Strong/Serial/SerialExample.lean) has width 8,071 and enable slot 2,097,152. The loader occupies 59,346 sites for the marked tape and 59,066 for the blank tape. The [point queries](lean/Strong/README.md) check individual sites without enumerating the fixed hardware. The [parallel design in Appendix B of the supplement](papers/finite-start/supplement.pdf#page=8) processes pairs three slots apart instead of 36. It requires 635 more panel devices. Both builds compare their evaluations with the [published values](lean/Strong/manifest.json).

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

To compare the Lean statements with Theorem 2 of the intrinsic simulation paper, start with these files.

1. [`Universal/Basic.lean`](lean/Universal/Basic.lean) defines `Runs` for given space and time costs. `Sim` hides the costs and `Simulates` applies it to the two global maps (Definition 1). [Composition.lean](lean/Universal/Composition.lean) proves the composition laws.
2. [`Universal/Rules.lean`](lean/Universal/Rules.lean) defines the 4,096 rules, their numbers and exchange of live and dead.
3. [`TheoremA.lean`](lean/TheoremA.lean) combines the ten wire proofs with the three particle proofs in [`Theorem252.lean`](lean/Theorem252.lean), [`Theorem453.lean`](lean/Theorem453.lean) and [`Theorem461.lean`](lean/Theorem461.lean).

For Theorem 1 of the Rule 110 note read `RunsRule110With` in [`Universal/Rule110.lean`](lean/Universal/Rule110.lean), and the statement in [`TheoremD.lean`](lean/TheoremD.lean).

For Rule 54 Theorem 2 and census Theorems 2 and 3, see [how the three-cell test works](lean/Rule54/Geometry.md) and the [proof map](lean/Rule54/README.md#proof-map). The [search notes](lean/Rule54/BlockSearch.md) describe how to reproduce the code search.

## Licence

- **The papers**, that is, everything in `papers/` including the figures: © 2026 Moe Aboulkheir, licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](papers/LICENSE).
- **Everything else**, including the proofs in `lean/` and the patterns in `data/`: dedicated to the public domain under [CC0 1.0 Universal](LICENSE).
