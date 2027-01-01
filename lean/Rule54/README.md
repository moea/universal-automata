# The Rule 54 detector and its use in 335 classes

The text uses [Wolfram numbers](../../papers/README.md#reading-a-rule-number) for planar rules. Lean, CSV files and programs use the identifiers from `Rule.ofNat`. For instance, `python3 -B papers/wolfram.py 594` gives the key `452` for the worked circuit. The elementary rules keep their usual numbers.

[Complete.lean](Complete.lean) proves [Theorem 44 of the Rule 54 paper](../../papers/rule54/rule54.pdf#page=26), the fixed-grid test for elementary Rule 54. A finite-state binary Turing machine halts on its input exactly when three specified cells are simultaneously dead somewhere on a fixed spacetime grid. The grid and pattern work for every machine and input. The [repository README](../../README.md#what-is-proved) maps the results to their Lean statements.

**Unrestricted occurrence.** [Theorem 49](Unrestricted.md) allows every position and every elementary time. [Eight bits](ShortDetector.lean) suffice on the original Rule 54 row. The [planar transfer](SparseCount.lean) gives unrestricted tests with at most ten specified cells in all 296 direct classes. For [arbitrary mixed queries](MixedDirect.lean) one probe per site suffices in 236 direct classes (470 rules). In 88 of them (176 rules) this works even for monochromatic queries. The [conditional extension](UnrestrictedCount.lean) adds a class under Cook’s hypothesis with a separate rectangle. Check these totals with `--occurrence`.

**A word of 304 cells.** With one changed production of the tag system, a [word of 304 cells](interior/README.md) occurs in the orbit if and only if the machine halts, and then exactly once. [Theorem 22](../../papers/rule54/rule54.pdf#page=17) combines it with a short start and with two periodic tails that are fixed for all machines. See [`tape_word`](variants/TerminalCombined.lean). Independently of Lean, [`direct.cpp`](direct.cpp) evolves the full row of each of the 32,052 encounters and searches every row for the word. It takes about four minutes of processor time.

**Logspace input for Rule 54.** [Theorem 36](../../papers/rule54/rule54.pdf#page=23) fixes the periodic backgrounds and the target for one fixed interpreter. [Theorem 54](../../papers/shared/marked-row.tex) states exactly what the planar paper imports. The [logspace analysis](Logspace.md) proves an output obstruction for the original compiler. Corollary 51 uses a compact seed with the long word. For each marker, a single transducer supports the word and its eight probes on the same output. See [Loader](variants/LoaderAudit.lean) and [Combined](variants/CombinedAudit.lean). Both space bounds use the [same Turing transducer model](Turing.lean) with one work tape.

**Census Theorem 7.2 (three halting tests on one plane in 335 classes).** [`CA.Weak.Literal.theorem_L`](../Computability/TheoremL.lean) fixes one logspace transducer for each of **650 rules**. Its input is any binary string, including a variable machine table. It prints at most five tiled rectangles in $O(n+1)$ bits for an $n$-bit input. On that one plane each of three fixed tests detects exactly the strings encoding halting instances. The tests use three distinct horizontal sites on an affine grid, at most twelve sites anywhere, and a [fully specified square pattern](SquareTest.lean) anywhere. Their matches may occur at different times and places. Malformed strings give no match.

In **82 classes (152 rules)** a second logspace transducer prints a [bitmap of flips](ChangePrinter.lean) against one fixed tiled plane per rule. Its rectangle has height bounded by a constant and area $O(n+1)$. Lean checks both output formats and their agreement with the tested plane. The deduction of logspace completeness is a written argument. See the [proof guide](Logspace.md#literal-rectangles-for-arbitrary-binary-inputs) and [reproduction commands](Logspace.md#checking-census-theorem-72).

The [host index](../../papers/census/supplement.pdf#page=3) gives the chosen code, cut and probe positions for a named representative. [ObserverCounts.lean](ObserverCounts.lean) counts classes and rule numbers at six sparse-test budgets. `Planar.pair_exact` ties each entry to the length of the actual test on the common start, including for the exchanged rule. [`Literal.literal_ten`](../Computability/TheoremL.lean) gives at most ten distinct sites on that start in 334 classes (648 rules). Only 131 and 1775 use twelve in this catalogue. These are upper bounds on the number of sites needed.

**335 exchange classes and 650 numbered rules work without Cook.** The thirteen intrinsic classes from [intrinsic Theorem 6.1](../TheoremA.lean) can simulate Rule 54 on every row. One pixel distinguishes the two encoded values. Census Theorem 3.3 gives direct encodings in another 296 classes. Of these, 263 use one tick per generation and 33 use two. [Direct54](Direct54.lean) packages each encoding with its phase update, local decoder and the detector using that same starting map in `CA.Weak.Staggered.certified`. Census Theorem 4.7 supplies Rule 54 circuits in the same 26 classes as the Rule 110 circuits of [Theorem 1 of the note](../TheoremD.lean). These families are disjoint up to exchange, giving 13 + 296 + 26 = 335 classes. Twenty classes are their own exchanges, so there are 2 × 335 − 20 = 650 numbered rules. [Counts.lean](Counts.lean) checks their list. A strip for Rule 110 adds one more class with Cook’s compiler theorem, giving **336 of 2,080 exchange classes and 652 of 4,096 numbered rules**.

| Where the lower bound comes from | Added classes | Cumulative total |
|---|---:|---:|
| Intrinsic hosts with the Rule 54 detector | 13 | 13 |
| Rule 54 in one-bit strips with a dead exterior | 9 | 22 |
| Rule 54 in constant columns | 64 | 86 |
| Rule 54 in other static periodic columns | 4 | 90 |
| Rule 54 in periodic columns with two alternating phases | 5 | 95 |
| Rule 54 in columns depending on neighbouring bits | 35 | 130 |
| Rule 54 using two columns and two ticks | 12 | 142 |
| Staggered columns, one tick | 146 | 288 |
| Staggered data and spacer columns, two ticks | 21 | 309 |
| Rule 54 in the JSON towers | 25 | 334 |
| Rule 54 in the stripe for 131 and 1775 | 1 | 335 |
| Rule 110 strip with Cook’s compiler | 1 | 336 |

Earlier Lean comments cite Appendix D for the binary input format, now in Appendix G of the planar supplement. Census Theorem 5.2 transfers general mixed patterns to circuit hosts. Theorem S4 of its supplement treats the direct codes. The sparse tests of Theorem 7.2 use the same readings.

**Rule 110 status.** The [Rule 110 note](../../papers/census/rule110.pdf) gives the proof and [readout table](../../papers/census/rule110.pdf#page=3) for Theorem 1. See [the separate index](../../papers/proofs.md#rule-110-and-prediction) for the Lean declarations. All 26 classes of census Theorem 4.7 also have explicit Rule 110 circuits. In rule 1283 an [injective block code](Direct110.lean) runs Rule 110 in parallel on independent nine-row bands. Both this code and the two-column Rule 54 codes use the [same local check](PairTile.lean). The [strip](Shield.lean) simulates every row for all time even with an arbitrary exterior. [ShieldTransfer.lean](ShieldTransfer.lean) uses Cook to obtain a halting reduction for that strip. None of the 336 classes overlaps the [15 candidates with single-use parts](../../data/README.md#candidates-for-computational-universality), even after exchanging live and dead.

For finite changes to either uniform exterior, the finite-box argument makes grid occurrence decidable in at least **804 classes (1,576 rules)**, including **49 classes (90 rules)** in the unconditional list. [Counts](Counts.lean) handles 784 classes in which one exceptional neighbour cannot affect a cell in the uniform exterior after the first step. [Diamond](Diamond.lean) adds twenty alternating classes where each dark diagonal half-plane is restored every two steps. None of these twenty is in the unconditional list or the band list. [Box](Box.lean) gives a sharper square bound for nine of them when the starting radius exceeds one. The [separate finite-start proof](../Strong/README.md) gives a fixed halting test on finite changes to a uniform plane for 595 and 603 and their exchanges. Both classes already occur in the intrinsic list.

### Deciding occurrence on tiled starts

For [1172, 2923, 2726 and 1369](AffineRules.lean) a change at the origin reaches
`(t,0)` at every tick. [The affine decision lemma](../../papers/census/supplement.pdf#page=20) uses
binary sections instead of a fixed box. [TiledSections](TiledSections.lean)
stores one period of each tail along both axes. The [automaton](AffineAutomaton.lean)
reads the same coordinate and time digits for every prescribed site.
[GridAutomaton](GridAutomaton.lean) searches the reachable states together
with the carries for the integer grid generators. The state space can be
very large even for small tiles.

In [AffineDecision](AffineDecision.lean), `CA.Affine.rectangles_iff` verifies
`checkRectangles` for any valid tiled description, finite pattern and grid.
`CA.Affine.decisions` combines the four rules with confinement in `checkFinite`,
covering **807 classes (1,580 rules)** on finite changes to either uniform plane.
[WalkRules](WalkRules.lean) identifies the exact distance and parity conditions
for the two disjunctions and their colour exchanges. Together with the constants,
identity and negation, these give eight classes on tiled starts.

For 16 more classes [ShortRules](ShortRules.lean) proves that the fourth
iterate equals the second on every plane. [ShortDecision](ShortDecision.lean)
checks four frames against a grid using the original tail periods.
In 3888 and 207, [FrozenRules](FrozenRules.lean) proves that the sites with
an equal neighbour spread one layer per tick. [FrozenAutomaton](FrozenAutomaton.lean)
reads the binary digits of each first arrival time, capped at the observation
time. [FrozenDecision](FrozenDecision.lean) tests all sites at a common grid
point. A digit can have two choices per prescribed site, so even small searches
can be expensive.

[WalkDecision](WalkDecision.lean) combines these checks for **26 classes
(46 rules)** on tiled starts and **809 classes (1,584 rules)** on finite changes
to either uniform plane. All eighteen additions already pass confinement.
Excluding weak universality for the 26 tiled classes
assumes source undecidability and effective composition with the encoder.
Run `check.py --occurrence` for the proofs and executable examples.

### Finite changes to a fixed plane

For **82 classes (152 rules)** the same reduction allows every position and time, uses at most 12 specified cells and changes only finitely many sites of a fixed plane per host. [SparseCount](SparseCount.lean) proves `CA.Weak.sparse_finite_bound` by choosing a reference input and using its output as the common exterior. The [43 single-band codes](SparseCatalogue.lean), [26 circuits](CircuitStamp.lean) and [13 intrinsic hosts](FourCells.lean) account for the full list.

The [worked example with rule 2142](../../papers/census/census.pdf#page=10) shows how to choose two adjacent rows that do not depend on the input. The [column table](../../papers/census/supplement.pdf#page=13) underlines these rows. [BandTables](BandTables.lean) and [BandOrbit](BandOrbit.lean) check 32 of the cuts, including the intermediate tick for paired codes. [SparseBandView](SparseBandView.lean) and [SparseBand](SparseBand.lean) include the other eleven and transfer the periodic evolutions to both sides of each cut. The source row fills one vertical period with the zero source encoded above and below it. The [combined replay](../../data/search/band_cuts.py) tests the splices independently. The earlier [grid transfer](BandTransfer.lean) for the 32 additions remains available in the default build.

Of the 82 classes, [42 satisfy confinement](BandCount.lean), so they cannot use a uniform background. Two classes admit both the origin test of finite-start Theorem 1.2 and [four-site occurrence anywhere](../Computability/Marker.lean) on uniform backgrounds. This leaves 38 classes (68 rules) open here for both questions.

The default build checks the 28,314 collision fixtures with [kernel proof terms](kernel/README.md). The axiom audit covers the upstream universality theorems, the fixed-grid detector and the planar transfers. Only `propext`, `Classical.choice` and `Quot.sound` occur.

For the two programs in Rule 54 Theorem 49 and Corollary 51, [LiteralWord](LiteralWord.lean)
defines a single target independently of either program. In each build
[CommonWord](CommonWord.lean) compares this target with the displayed
word, including two extra bits on the left and one on the right.
The [bank model](BankModel.lean) lets the seed and marker vary independently.
[`same_observers`](variants/PlanarAudit.lean) compares the eight probes
and the entire padded word across the two programs. Using
[LoaderAlignment](LoaderAlignment.lean), `compact_display` proves that a
halt produces the original word on the compact orbit with both margins
at the same alignment, as required by [Display](SquareTest.lean).
The [replay guide](Unrestricted.md#reproduction)
explains how to compare the source manifests of the two proofs.

## The combined lower bound

The four fixed-grid theorems below live in `CA.Weak`. Every bound includes distinct representatives, the exact number of rule numbers after exchange, and a halting reduction for each of those rule numbers.

```lean
theorem lower_bound (cook : Cook) : Bound augmented 336 652
theorem unconditional_bound : Bound allRules 335 650
theorem census_bound : Bound (extra ++ rulesD) 322 624
theorem rule54_bound : Bound extra 296 572
```

1. [Instance.lean](Instance.lean) defines the source problem for each binary Turing machine on a two-way infinite tape with finite input. [Reduction.lean](Reduction.lean) defines the counter programs and the hypothesis `Cook`. It asserts that a single terminating counter program constructs two nonempty periodic tails and a finite middle. The word `01101001101000` occurs somewhere in the Rule 110 orbit exactly when the source machine halts. This is the external [compiler theorem in Cook’s Section 1](https://arxiv.org/pdf/0906.3248). It is an explicit argument to the first proof. The other three proofs use the concrete Rule 54 compiler directly.
2. [Observation.lean](Observation.lean) defines a sufficient special case of Definition 2. Only the three finite words vary with the input. A finite substitution table (`Stamp`) tiles each horizontal region by columns, strips or blocks with caps. Each entry sees three consecutive bits, a source-column residue, the column inside a block and its vertical level. Even an exterior level can depend on these arguments. The actual strip and tower codes give it a constant colour. A window uses one extra bit at each end of the middle word, moving each periodic cut one column into its tail. A `Test` gives a finite horizontal pattern and two integer grid generators. `Test.nonnegative` proves that testing natural generations covers exactly the nonnegative times of this grid.
3. In `Universal` the encoder, table and test are fixed before quantifying over inputs. Compilation must finish on every input, and every completed output must satisfy the halting equivalence. The budget counts instructions only for the counter program. The Rule 54 encoder returns its finite data for any budget, including zero. This supplies no time bound for computing those data. The only encoders allowed are a finite counter program or the verified Rule 54 construction. In particular an arbitrary function on machines cannot encode an answer to the halting problem.
4. [CookTransfer.lean](CookTransfer.lean) transfers the word test to the circuits of Theorem 1 of the Rule 110 note under Cook’s compiler hypothesis. [QueueTransfer.lean](QueueTransfer.lean) reconstructs the precise Rule 54 row from the finite words, proves that two such rows agree outside a finite interval (`queue_agrees`) and transfers the detector to the thirteen intrinsic simulations, finite strips and paired rules. [Direct54.lean](Direct54.lean) converts the 82 periodic and 35 window codes to [Staggered](Staggered.lean) tables. The same one-tick proof now handles all 263 such codes. The 33 two-tick proofs use [PairTile](PairTile.lean) or [StaggeredPairs](StaggeredPairs.lean). `Universal.exchange` complements the finite table and the test for every family.
5. [CatalogueSize.lean](CatalogueSize.lean) counts 2,080 classes in the 4,096 rules. [LowerBound.lean](LowerBound.lean) proves distinctness and universality for each numbered rule, checking that the exchange numbers decode to the actual complemented rules. [UniversalCount.lean](UniversalCount.lean) proves `separation` for the four freezing hosts and their exchanges, and adds the strip with an explicit Cook hypothesis.

### The 26 circuits

[Circuits/towers.json](Circuits/towers.json) covers 25 hosts with fifteen distinct pairs of block and cap pictures. Some hosts use the same pair. The [generator](Circuits/generate.py) expands the rows, applies the changes for the one cap and calls [films.cpp](Circuits/films.cpp) for candidate boundary histories. To regenerate the modules independently, run `python3 -B lean/Rule54/Circuits/generate.py OUT` from the repository root. This writes 25 Lean modules in OUT and prints eight columns for these hosts. The combined checker runs this step in its own build directory, including when reusing the kernel cache. Each generated theorem specifies the width, height, period, drift, read delay, offset and polarity. No search or simulation program is in the trusted base.

[Climb54.lean](Climb54.lean) uses the shared [tower construction](../Universal/Climb.lean) to pass from checks on eight triples and the two caps to the whole plane at all times.

The remaining class uses [Péter Naszvadi’s Rule 110 stripe](https://conwaylife.com/forums/viewtopic.php?p=128058#p128058) in rule 131. The binary Rule 54 layout adds three live cells (30,22), (49,20) and (40,32) in each 128 × 64 component, counting from (0,0) at the upper left with x rightwards and y downwards. The launch markers and sampling times `516k + 4` stay the same. [Stripe81.lean](../Universal/Stripe81.lean) proves both simulations for 131 and 1775 using a [separate assembly proof](../Universal/Stripe81/Assemble.lean). The [eight-lane example](../../data/stripe81-54.rle) and [replay script](../../data/stripe81.py) illustrate the [first seven readings](../../data/README.md#rule-131-on-a-cylinder) on a cylinder. The proof covers arbitrary rows and all generations.

The [smaller layout](../Universal/Stripe81/Two.lean) omits (40,32) and uses the same markers, clock and sampling point. [TwoFinite](../Universal/Stripe81/TwoFinite.lean) tracks a third symbol for a pulse four ticks late. It still reads zero. The 17 allowed triples preserve the adjacency restriction, and the framed picture at tick 534 equals that at tick 528. This gives a second witness for the same class. Use `python3 -B data/stripe81.py --export-two /tmp/stripe81-54-two.rle` to generate a finite example.

[TowerTransfer.lean](TowerTransfer.lean) places the three probes on the drifted observation row. In [LowerBound.lean](LowerBound.lean), `CA.Weak.circuits` indexes the resulting simulations by the original list `rulesD`, and `all_towers54` applies the transfer.

**Unrestricted pattern transfer.** For any starting row the [circuit note](../../data/search/unrestricted-circuits.md) proves an equivalence for every finite query containing both colours. The kernel checks [whole-row recovery](CircuitOccurrence.lean), [dependence of the read block on one bit](CircuitPictures.lean) and [filled rectangles and squares](CircuitRectangles.lean). The [catalogue theorem](CircuitCatalogue.lean) supplies one encoding for all queries per host in both colour orientations. Use the joint checker with `--occurrence` to verify all 26 instances.

## Main theorems

| Name in `Detector` | Conclusion |
|---|---|
| `rule54_fixed_grid` | Fixed-pattern halting on the original Rule 54 input row. |
| `nine_fixed_grid` | The same halting equivalence for every strip. |
| `nine_weak` | Both the periodic starting geometry and the fixed-grid test for each of the nine rules. |
| `exchanged` | The corresponding result with a live exterior and three live target cells. |
| `grid_affine` | The horizontal grid stride has the magnitude of the left background period. |
| `Periodic.additional` | Periodic starts and the halting equivalence for the 82 one-bit columns. |
| `Window.sample` | The same readout at multiples of four for each local window. |
| `Pairs.orbit` | Every source row and generation is reproduced at double the width and time. |
| `Pairs.additional` | Periodic starts and the halting equivalence for the twelve two-column rules. |
| `Counts.catalogue` | The 335 unconditional classes include 65 outer-totalistic classes, four totalistic classes and 30 blinking classes. |
| `Counts.confined` | A finite disturbance stays within the original square enlarged by one under the `bounded` test. |
| [`Counts.Diamond.decisions`](GridDecision.lean) | The combined criterion gives a correct affine-grid decision algorithm for 804 classes and 1,576 rules, on either initial uniform colour. |
| [`Counts.Diamond.not_strong`](GridDecision.lean) | Conditional exclusion of strong universality, assuming source undecidability and effective composition with the grid checker. |
| `Counts.box` | Counts of the classes and rule numbers passing that test. |
| `Counts.fixed_counts` | The 50 classes from intrinsic simulations, circuits and finite-height strips. |
| `Counts.band_count` | All 82 finite-change classes, exchanges and intersection with confinement. |

The staggered results are in `CA.Weak.Staggered`. Both `valid` and `Double.valid` check finite local witnesses. The corresponding `universal` theorems construct the finite stamp and test, and prove the equivalence to source halting. In [Direct54](Direct54.lean), `full_read` proves that every source bit is recoverable at both encoding phases, in every direct class and its exchange. The older lists in `Detector.Periodic`, `Detector.Window` and `Detector.Pairs` give intermediate counts. Use `CA.Weak.allRules` for the complete union.

Andrej Vukovic’s manuscript is [*Weak Turing universality of elementary cellular automaton Rule 54*](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/Rule_54_Weak_Universality_Paper.pdf). The construction uses [the Rule 54 formalisation at revision 2be37e7](https://github.com/SpectralOP/rule54/tree/2be37e794e10230edf76c3546af7b595976b7c4c). Its [readout discussion](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/manuscript/readout.tex) explains the difficulty of identifying a halt without reconstructing the synchronization schedule. The new proof uses a packet in flight as the signal. It excludes false detections throughout the orbit, including during collisions. [Geometry.md](Geometry.md) explains the argument.

## Pattern and grid

Let P be the station spacing in four-cell digits, C the number of stations in the fixed program, and D the number of stations before phase 98. All phases are numbered from zero. For every integer z and every natural t, put

    P = 16,777,216       C = 56,897,671       D = 20,829,431
    a = 4 P (−D − z C) + 3

At time 4t inspect row zero at columns **a**, **a + 644,346** and **a + 684,330**. All three cells must be dead simultaneously. The theorem uses the exact symbolic lengths C and D. The kernel checks both displayed values in [Offsets.lean](Offsets.lean). The [phase.py](phase.py) calculation is an independent replay.

`rule54_grid_range` permits any gap g between 161,087 and P − 200,000 grouped digits, giving elementary offsets 0, 4g − 2 and 4g + 39,982. We use the lower endpoint. The spacing between stations is unchanged.

[Normaliser](Normaliser.lean) and [ProbeFacts](ProbeFacts.lean) verify ingredients for an experimental one-site observer. The [local computations](../../data/search/one_probe.py) include a false positive for an encounter excluded by the slot invariant. The propagation of those interior observations to all times is still unproved. The fixed-grid reduction on the original Rule 54 row uses the three-site result.

For the nine one-bit strips use a dead exterior and the following column codes, in order of increasing row index from zero.

| Rules | Source 0 | Source 1 |
|---|---|---|
| 2288, 2296, 2544, 2552, 2290, 2298, 2546, 2554 | 010 | 111 |
| 3274 | 0111 | 1011 |

The input program computes a finite queue from the source transition table and input tape. The starting plane consists of two periodic half-strips, a finite intervening rectangle and a constant exterior. The code overwrites the same rows at each generation. The simulated machine still consumes fresh stations along the strip. The result concerns weak computational universality. Intrinsic universality remains open for these rules.

### Vertically periodic columns

For the 64 constant-column rules, copy every bit down its column. The vertical neighbours agree with the centre. A dead centre sees only B0, B1 and B2o, which must be 0, 1 and 1. A live centre sees only S2o, S3 and S4, which must be 1, 0 and 0. These are exactly the six constraints needed to compute `middle XOR (left OR right)`. The remaining six entries are free. The rule numbers satisfy `(n & 3117) == 44`.

Two dead rows separate copies of each one-bit strip. The resulting periods are `01000 / 11100` and `011100 / 101100`. The other nine codes below repeat vertically. Each pair gives the column for 0 followed by the column for 1, starting at row zero. The left column of the table identifies the planar rules. For alternating codes the even phase is used for initialization and sampling.

| Rules | Even phase | Odd phase |
|---|---|---|
| 2289, 2545, 2291, 2547 | 010010 / 111010 | 010010 / 111010 |
| 217, 473, 219, 475 | 0100 / 1110 | 0001 / 1011 |
| 821 | 011100 / 101100 | 100011 / 010011 |

For 217, 473, 219 and 475 the odd phase shifts the period by two rows. For 821 it complements the 3274 pattern. In fact `CA.even_931` proves equality of their even iterates on every plane. The finite strip of 3274 thus also works for 821 with alternating background.

### Local windows

Write l, a, b for three successive source bits centred at the column. B means the complement of b and p means `!a && (l || b)`. [Window.lean](Window.lean) checks the six words `ab`, `aabb`, `a0ab0b`, `a1aB0B`, `a1aB0B` with odd-time complementation and `ap110`. The six groups contribute 12, 12, 6, 1, 3 and 1 distinct additional classes. [Strip54.lean](Strip54.lean) also checks `ap11` between dead half-planes for 3266. [QueueTransfer.lean](QueueTransfer.lean) gives separate reduction proofs for the one-bit strips, 821 and 3266.

### Two columns and two ticks

Each entry below gives the left and right columns of one block in increasing row order. Repeat the displayed rows vertically. The same code is restored after every two ticks.

| Rules | Source 0 | Source 1 |
|---|---|---|
| 604, 860, 606, 862 | 101010 / 101010 | 001000 / 001000 |
| 564, 692, 820, 948 | 11101 / 00000 | 00101 / 00000 |
| 628, 884, 630, 886 | 111111 / 000000 | 000011 / 000000 |

The left column at row zero is the complement of the source bit. At time **8t**, test for three **live** cells at twice the three horizontal coordinates above. In both periodic constructions the two tails give periodic half-planes. The finite middle word gives a finite number of vertically periodic, unbounded rectangles. These satisfy the starting condition of Definition 2.

### Staggered columns

A source bit at index i occupies w physical columns. A stamp may also depend on i modulo a fixed positive period p. This lets consecutive columns follow different encoding tables without giving the encoder access to the halting answer. For a tail of period L, a translation by `w × lcm(p, L)` physical columns preserves both the source window and the table index away from the cut. Moving each cut one source bit into the corresponding tail suffices. The intervening region still has finite width, and each column there repeats vertically. All earlier stamps use p = 1.

[The CSV](../../data/staggered.csv) gives one host per class, its exchange and each code. Its `class` field is the smaller **Lean identifier** in the exchange pair. Conversion can reverse the order. The test and encoding refer to the `host` field. For the exchanged host complement every pixel and every test colour. [StaggeredCodes.lean](StaggeredCodes.lean) records the same data as finite tables.

**Codes 1–17, one tick per generation.** Here w = 1, p is 2 or 4, and the vertical period is 2, 4, 6, 7 or 12. Read the space-separated words of each even- or odd-time table in order of increasing horizontal residue, with row zero first in every word. The letters a and b denote the current and next source bits. Upper case denotes complementation. For example, the first code uses `0a a0` at even times and `a0 0a` at odd times. It contributes 55 exchange classes. The 14 tables with p = 2 contribute 140 classes together. The three remaining tables contribute six.

The first probe has source coordinate 3 modulo 4 and the other two probes have residue 1. At time 4t the first always reads a. At the other two probes, rules 909 and 3186 read the complement of a and require the pattern `011`. The other staggered one-tick codes require `000`.

**Codes 18–21, two ticks per generation.** Now w = p = 2. At physical time 2t, column 2i uses the word for the parity of i + t and the source bit, and column 2i + 1 uses the spacer. One update makes the data column depend just on its own source bit and the spacer depend on both neighbours. The next update restores the spacer and writes the new data in the opposite phase. Checking all eight source triples at both parities suffices.

| CSV code | Hosts | Height | Row sampled | Target at physical time 8t |
|---|---|---:|---:|---|
| 18 | 737 + 256a + 2b + 16c + 2048d, a,b,c,d in {0,1} | 6 | 1 | `000` |
| 19 | 1670, 3718 | 8 | 0 | `111` |
| 20 | 1308 | 12 | 0 | `000` |
| 21 | 1489, 1491 | 10 | 0 | `000` |

Double all three horizontal coordinates of the original test. The source coordinates are all odd, and 4t is even, so only the odd words need to be readable at the specified row. In the CSV the `x_period` field counts physical columns, hence 4 for all these codes.

## Reproduce from the repository root

Install the two toolchains in elan if needed. The default check requires Python 3.10 or later, a C++17 compiler, elan and Lake. Allow a few gigabytes of temporary disk space. The check was run on Apple silicon with macOS. Use `--jobs 1` to limit peak memory.

```sh
elan toolchain install leanprover/lean4:v4.23.0
elan toolchain install leanprover/lean4:v4.37.1
python3 lean/Rule54/check.py --jobs 2
```

[check.py](check.py) pins the Git commit `2be37e794e10230edf76c3546af7b595976b7c4c` in `REV`. It downloads the GitHub source tarball for that exact commit. A second pin, `DIGEST`, is the SHA-256 digest of the sorted relative filenames and file contents, each followed by a zero byte. Repacking the tarball does not change this digest. Upstream branch changes have no effect. Updating the dependency requires reviewing the new revision, updating both pins and rerunning the full check.

To run offline, pass a local copy of that tarball or the upstream `lean/` directory as the positional argument. The checker verifies the digest of the 104 selected source, build, script and witness files before running any upstream code. It builds 92 upstream modules from source in a temporary directory, generates and checks 56 batches of proofs, checks the upstream theorem declarations and compiles our detector and embeddings. The witness database supplies hints for proof construction. The checker does not regenerate it.

The [main Lake project](../lakefile.toml) uses [Lean 4.37.1](../lean-toolchain). The checker first verifies [Strip54.lean](Strip54.lean) in that environment. It then rebuilds the intrinsic hosts (including 474, 595 and 603), the stripe for 131 and the shared tower and freezing lemmas from source in a temporary Lake project under Lean 4.23.0. The main project checks all 26 layouts of Theorem 1 of the Rule 110 note under 4.37.1. Only the stripe for 131 is also checked under 4.23.0. It adds an import of [Legacy.lean](Legacy.lean) to the copies of Street and Blocks for three renamed library lemmas. No declaration is cut from a source file. For the combined result it uses the upstream project’s Lean 4.23.0. Both builds compile [Basic.lean](../Universal/Basic.lean), [Catalogue.lean](../Universal/Catalogue.lean), [Rules.lean](../Universal/Rules.lean) and [Bend.lean](../Universal/Bend.lean) unchanged. This keeps the planar dynamics and the underlying rule lists identical. Both use the [composition proofs](../Universal/Composition.lean). The extra build takes time comparable to a fresh check of the main certificates, even if the newer toolchain has cached them.

### Retaining a joint build

The default run uses a temporary directory. Choose a **new** directory on the first command. The second command is for subsequent edits.

```sh
D="$HOME/ca-kernel-423"
python3 lean/Rule54/check.py --keep "$D" --jobs 3
python3 lean/Rule54/check.py --reuse "$D"
```

Reuse trusts the retained compiled files. Use only your own successful kernel build. The checker rechecks the pinned upstream digest and the seven replay sources, refreshes the main project through Lake, rebuilds all local detector and counting modules and repeats the joint axiom audit. It does not replay the collisions. Make a new build for changes to replay code or the pin. Native builds cannot supply this cache.

For a separate lemma importing `UniversalCount`, use the joint environment in a subshell.

```sh
(
  export ELAN_TOOLCHAIN=leanprover/lean4:v4.23.0
  export LEAN_PATH="$D/main/.lake/build/lib/lean:$D/proofs:$D/proofs/replay:$D/upstream/.verify"
  lean -j2 -s 262144 MyLemma.lean
)
```

### Checking census Theorem 7.2

Prepare [Mathlib for Lean 4.23.0](../Computability/README.md#run-the-checks) and set `MATHLIB` to its path. With `D` pointing to the default joint build above and both output directories unused, run

```sh
python3 -B lean/Rule54/check.py --reuse "$D" --occurrence
python3 -B lean/Rule54/variants.py planar --reuse "$D" --keep "$D/planar"
python3 -B lean/Rule54/printed.py --joint "$D" --mathlib "$MATHLIB" --keep "$D/printed"
```

The [planar replay](variants/PlanarAudit.lean) checks the packet for each fixed machine and initial state. The [final driver](printed.py) adds the literal printers and the [fixed interpreter](../Computability/Interpreter.lean) for arbitrary serialized inputs. It prints the `LEAN_PATH` for importing `Computability.TheoremL` with `ELAN_TOOLCHAIN=leanprover/lean4:v4.23.0`. The [full instructions](Logspace.md#checking-census-theorem-72) include the Mathlib pin, cache requirements and audit scope.

### Repository footprint

No upstream source, witness file or generated proof batch needs to be committed here. The pinned input includes two witness files in the upstream `lean/BulkData/` directory totalling 36,773,144 bytes. The generated jump proof modules occupy about 1.2 GiB during the run. The temporary directory is discarded at the end.

### Trust boundary

The default build substitutes a kernel-checked proof of `Manifest.TransportValid ∧ Manifest.WritersValid` at the original `Rule54Native` import. It retains the name `NativeReplay.all_collisions` for source compatibility. The native plugin and the two upstream `native_decide` proofs are excluded. [Audit.lean](kernel/Audit.lean) traverses the dependencies of the final theorems and rejects every axiom outside the standard three. See [kernel/README.md](kernel/README.md) for the construction and audit scope.

For comparison, `python3 lean/Rule54/check.py --native` selects the original [upstream verifier](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Native.lean). This path requires a working Lean native compiler and its final results also depend on `Lean.ofReduceBool` and `Lean.trustCompiler`.

## Proof map

| File | Role |
|---|---|
| [Strip54](Strip54.lean) | Exact orbit embedding at every time, readout, exchanges and count of distinct classes. The scope of the still-wire theorem and its application to 474, the nine one-bit strips and 3266. |
| [TagDetector](TagDetector.lean) | Distinguish a selected coloured halt marker from one discarded as a second letter. |
| [QueueDetector](QueueDetector.lean) | Cover every bit deletion, including padding and discarded frames. |
| [Halting](Halting.lean) | Equivalence of source halting and reading a one at phase 98. |
| [Probe](Probe.lean) | Exclude collision interiors and other packets. Identify the exact alignment of a maximal train. |
| [Orbit](Orbit.lean) | Recover the active station and program phase from the probes. |
| [Program](Program.lean) | Count the upstream station batches without constructing the full program. |
| [Result](Result.lean) | Convert grouped coordinates to elementary bits and transfer the result to planar strips. |
| [Transit](Transit.lean) | Describe every tick of travel between arbitrary successive stations. |
| [RouteAudit](RouteAudit.lean) | Combine complete flight intervals with collision intervals along a route. |
| [Amplitudes](Amplitudes.lean) | Bound the incoming packet at every event after the first subtraction. |
| [ReadPhase](ReadPhase.lean) | Relate the program cursor to the upstream clock and classify the remaining flights. |
| [Physical](Physical.lean) | Prove both geometric obligations by induction over all pop prefixes, including startup. |
| [Complete](Complete.lean) | Close the proof with the collision certificate and prove periodic starts and the affine grid. |
| [Periodic](Periodic.lean) | One-column codes with vertical periods and optional alternating phases. |
| [Window](Window.lean) | Three-bit window inputs and two phases. |
| [Cone](Cone.lean) | Necessary four-tick label condition and finite regression check. |
| [Pairs](Pairs.lean) | Two-tick block dynamics, scaled readout and combined count. |
| [Staggered](Staggered.lean) | Readout on odd columns and the finite reduction for alternating horizontal tables. |
| [StaggeredPairs](StaggeredPairs.lean) | Two-tick transfer through one data column and one spacer per source bit. |
| [StaggeredCodes](StaggeredCodes.lean) | The 21 staggered tables and the local validity checks. |
| [Direct54](Direct54.lean) | Single-step updates for each phase and all-column decoders in the 296 direct classes. |
| [PlanarLogspace](PlanarLogspace.lean) | Fixed-machine packets and three tests on the same decoded plane. |
| [PrintedPlane](PrintedPlane.lean) | The literal output formats, costs and observer requirements. |
| [DistinctObservers](DistinctObservers.lean) | Distinct sparse coordinates, including disjoint circuit guards and data, preserved under exchange. |
| [PlanarPrinter](PlanarPrinter.lean) | Tiled starts for all three families and change bitmaps in the fixed-exterior cases. |
| [TheoremL](../Computability/TheoremL.lean) | One transducer per host for arbitrary binary instances, both counts and the final axiom audit. |
| [Counts](Counts.lean) | Outer-totalistic, totalistic and blinking classes. The rule tables for 474, 3474 and 766 and the comparison with Banks. |

## Discovery checks

[aliases.csv](aliases.csv) lists the 336 exchange classes, both Lean identifiers, the birth/survival and Golly MAP names, the construction and the status of the finite-start question here. Run `python3 -B lean/Rule54/aliases.py` to check the file or add `--write` to regenerate it. The `weak_proof` column records the construction. Code `A` denotes the thirteen intrinsic classes (Theorem 2 of the intrinsic paper), `F` and `G` denote the direct codes and circuits of census Theorems 3.3 and 4.7, and `Cook` identifies the extra conditional class. In `strong_status`, `H` denotes the finite-start result, `excluded` denotes confinement and `unresolved` means neither argument decides the question. The index records no priority claims.

Run [`python3 -B lean/Rule54/strip_minimum.py`](strip_minimum.py) to reproduce the minimum height of 21 for the Rule 110 strip in 1283. It requires two fixed width-two pictures, two ticks, no drift, exact restoration and arbitrary initial exterior. This is a separate exhaustive calculation. Lean checks the positive witness.

The main checker runs [check_codes.py](check_codes.py) and [staggered.py](staggered.py) before checking the alias index. They independently test the direct codes on finite neighbourhoods. The second script compares both the CSV and the Lean data with its generated copies. To regenerate those two files deliberately, run `python3 -B lean/Rule54/staggered.py --write`. Lean checks the witnesses without invoking either generator.

From the repository root, run [`python3 lean/Rule54/search.py`](search.py) for the finite graph search and [`python3 lean/Rule54/phase.py`](phase.py) for the numerical checks. Neither script is used to prove the Lean results.

The search takes the 128 rules with B0, B1 and S2a off and B2a and B3 on. Each vertex stores two successive rows of the two column codes and one bit indicating whether the columns have differed. Each edge checks all eight source triples in the middle row. A path from two exterior rows back to two exterior rows with distinct codes gives exactly an embedding of the chosen form. At most 32 vertices suffice for arbitrary finite heights. The negative results apply only to this single-column, synchronous, dead-exterior encoding of Rule 54.

[BlockSearch.md](BlockSearch.md) gives the bounds, algorithms and reproduction commands for the elementary and planar experiments. The search programs are independent of the Lean proof. Lean verifies the positive constructions and their distinctness. The numerical exclusions are computational. Lean also proves the necessity of the four-tick test for one-bit columns.
