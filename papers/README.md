# Four papers on cellular automata

Each of the four articles opens with a linked contents page and introduces its own
notation and examples. Each paper numbers its theorems locally.
The [proof index](proofs.md) links each result to its PDF page, Lean
declarations and audit. The [type export](declarations.json) records the
statements Lean printed in each build of edition 3d2decc.

| Paper | Main question and starting point | Sources |
|---|---|---|
| [Finite-Start Halting Detection in Two-State Cellular Automata with the von Neumann Neighbourhood](finite-start/finite-start.pdf) | Will the origin ever be live? Theorem 1.2 encodes halting for rules 595 and 603 with one memory diagonal. [Theorem 10.5](finite-start/finite-start.pdf#page=29) makes the first hit polynomial in the running time. | [TeX](finite-start/finite-start.tex) · [Source map](finite-start/builds.md) · [Literature](finite-start/strong-literature.md) · [Lean](../lean/Strong/README.md) |
| [The Cost of Intrinsic Simulation in Two-Dimensional Cellular Automata](intrinsic/intrinsic.pdf) | How hard is it to simulate a single update? Theorems 3.1 and 3.2 give optimal worst-case costs for one block per symbol and show that almost all labelled tables force them. Theorems 3.13 and 3.14 give the costs when a block encodes a group of cells, which are optimal for suitable rules. Theorem 6.1 gives thirteen universal classes. | [TeX](intrinsic/intrinsic.tex) · [Patterns](../data/README.md) · [Lean](../lean/Universal/README.md) · [Clock construction](../lean/Universal/Clock/README.md) |
| [A Halting Word for Elementary Cellular Automaton Rule 54](rule54/rule54.pdf) | Can a word signal halting anywhere and at any time? Theorem 22 gives a word of 304 cells and fixes both periodic tails for all machines. Theorem 54 supplies the marked row for the planar paper. | [TeX](rule54/rule54.tex) · [Lean](../lean/Rule54/README.md) · [Loader](../lean/Rule54/Logspace.md) |
| [Preserving Pattern Occurrence in Planar Cellular Automata](census/census.pdf) | Which simulations preserve a pattern search between simulated steps? For arbitrary Rule 54 rows, mixed patterns transfer in 236 direct and 26 circuit classes. In every intrinsically universal automaton [each pattern has an encoding that transfers it](census/census.pdf#page=19), while [another encoding](census/census.pdf#page=20) of Rule 54 transfers 0101 to no set of patterns. Each pattern of a planar automaton also [has an encoding](census/census.pdf#page=24) that turns it into a filled rectangle. For automata and initial rows made for this purpose an encoding can [hide halting](census/census.pdf#page=21). [Theorem 7.2](census/census.pdf#page=25) puts grid, sparse and fully specified square tests on one logspace start in 335 classes. | [TeX](census/census.tex) · [Searches](../data/search/README.md) · [Lean](../lean/Rule54/README.md) · [Occurrence](../lean/Rule54/Unrestricted.md) · [Logspace](../lean/Rule54/Logspace.md) |

## Supplements

**Finite-start computation.** [Routing, Encoding and Memory Bounds for Finite-Start Halting Detection](finite-start/supplement.pdf) gives the routing and clearance checks, nine-diagonal design, compiler with a one-state example, bounds for the number of moves, the write rate, the field spacing and the radius, and the tables of both controllers. See its [TeX source](finite-start/supplement.tex) and [proof index](proofs.md#finite-start-supplement).

**Intrinsic universality.** [The Cost of Intrinsic Simulation in Two-Dimensional Cellular Automata: Supplement](intrinsic/optimisations.pdf)
constructs a 37-state simulator for each binary rule of Manhattan radius at most three. Its final transition depends on the target (Proposition A.1). Section B reduces the tile checks to 64 or 40
runs and gives universal cross rules with four or six states (Proposition B.7).
Appendix C proves Theorem C.4 on still wires and Appendix D gives the
physical signal calculations. Appendix E treats occurrence with drifting rectangles and proves that
no computable function bounds the constant of the upper bound.
Appendix F proves the invariant of the balanced layout and draws it for two states, and Appendix G gives the sorting automaton
for groups of cells. Appendix H lists the formal statements and the programs and prints the 52 squares of Lemma 6.5.
See its [TeX source](intrinsic/optimisations.tex), [proof index](proofs.md#intrinsic-supplement)
and [Lean guide](../lean/Universal/README.md#smaller-alphabets-and-tile-sets).

**Elementary Rule 54.** [Collision Tables and Loading Time for the Halting Word of Rule 54](rule54/supplement.pdf)
gives collision clearances, loader productions, the one-state example, the cost
of release, and shows that the word of 304 cells occurs in one collision only. See its [TeX source](rule54/supplement.tex)
and [proof index](proofs.md#rule-54-supplement).

**Planar occurrence.** [Constructions and Witnesses for the Planar Pattern-Occurrence Census](census/supplement.pdf)
opens with a linked directory of all 335 classes. [Appendix A](census/supplement.pdf#page=1)
counts the 162 classes covered by three row layouts and defines the circuit readout.
[Appendix B](census/supplement.pdf#page=3) identifies the code, cut and probes
or circuit for a given host. Appendices C–F give the layouts, guards, cuts and
a worked example. Appendix G describes the printer and Appendix H covers
the affine rules, short orbits and the spread of equal pairs.
See its [TeX source](census/supplement.tex) and [proof index](proofs.md#census-supplement).

## Related notes

- [Rule 110 Circuits, Pattern Occurrence and Point Prediction in Planar Cellular Automata](census/rule110.pdf)
  gives the two-cell modification in rule 131, the 26 Rule 110 circuits,
  two encodings in rule 1283 and the point-prediction reductions.
  See the [TeX source](census/rule110.tex) and [proof index](proofs.md#rule-110-and-prediction).
- [A Separate Clock for the Rule 54 Halt Word](census/clock.pdf) gives a
  nineteen-site alternative to the eight probes of the Rule 54 paper.
  See the [TeX source](census/clock.tex) and [proof index](proofs.md#separate-clock-for-rule-54).

Earlier labels in the Lean files and data tables correspond to the following results
in the [proof index](proofs.md).

| Earlier label | Current location |
|---|---|
| E, I, J | Rule 54 Theorems 44, 49, 22 |
| G, F | Census Theorems 4.7, 3.3 |
| L, including the sparse test K | Census Theorem 7.2 |
| D | Theorem 1 of the Rule 110 note |

The [marked-row statement](shared/marked-row.tex) appears in both papers.
The Rule 54 article proves it. The planar article states it as an input to the census.

## Following a proof

- **Finite-start computation** — Follow [one move to the right](finite-start/finite-start.pdf#page=12). The [common sweep](finite-start/finite-start.pdf#page=11) drives both layouts. The [single-diagonal schedule](finite-start/finite-start.pdf#page=11) separates old echoes from new writes. The [controller](finite-start/finite-start.pdf#page=12) is defined on one page, and its [netlist](finite-start/supplement.pdf#page=15) is printed in the supplement. The [second controller](finite-start/finite-start.pdf#page=25) repeats the sweep at a fixed delay, which makes the first hit polynomial. Its [table and netlist](finite-start/supplement.pdf#page=16) are printed as well. Trace a bit from [the read at slot 1133](finite-start/finite-start.pdf#page=16) to [the write at slot 1139](finite-start/finite-start.pdf#page=16). The [clearance tests](finite-start/finite-start.pdf#page=16) explain why the packets can share the layout. The [circulating pulse](finite-start/finite-start.pdf#page=16) supplies the constant one. In the one-state example, find [the first packet that distinguishes two inputs](finite-start/supplement.pdf#page=11). [Corollary 8.3](finite-start/finite-start.pdf#page=22) covers all three origin schedules and the four-site test under logspace reductions. [Replay the routes](finite-start/finite-start.pdf#page=37) and [check the two serial table hashes](finite-start/supplement.pdf#page=6) without a retained build. The supplement gives the [bends, corners and delays](finite-start/supplement.pdf#page=2), [detailed route trace](finite-start/supplement.pdf#page=7), [device replays](finite-start/supplement.pdf#page=8) and a summary of the [parallel design](finite-start/supplement.pdf#page=8).
- **Intrinsic simulation** — Start with [Theorem 3.1](intrinsic/intrinsic.pdf#page=7). Section 3.2 uses two symbol blocks to [choose one hard target for all 4,096 rules](intrinsic/intrinsic.pdf#page=9), even with unrestricted delay and drift. Section 3.3 uses [five-site orbits](intrinsic/intrinsic.pdf#page=10) to prove [Theorem 3.2](intrinsic/intrinsic.pdf#page=7) for almost all tables. For groups of cells, [Section 3.4](intrinsic/intrinsic.pdf#page=12) sorts requests and table entries, with the [complete rule](intrinsic/optimisations.pdf#page=25) in the supplement. Matching lower bounds on area and delay come from the [contents of a corner](intrinsic/intrinsic.pdf#page=15) at which four blocks meet. The [balanced lookup](intrinsic/intrinsic.pdf#page=19) splits the centre between two tables, and [a drawing for two states](intrinsic/optimisations.pdf#page=24) shows every operation and pulse of one round. Follow the [two waves](intrinsic/intrinsic.pdf#page=21) through [reset](intrinsic/optimisations.pdf#page=22). In [Figure 7](intrinsic/intrinsic.pdf#page=26) two signals use the same gate eight steps apart. The [seam proof](intrinsic/intrinsic.pdf#page=27) assembles the host tiles. For binary targets the [compact layout](intrinsic/intrinsic.pdf#page=29) uses [eight operations](intrinsic/optimisations.pdf#page=6) and cuts both block side and host ticks per simulated step by 12%. The supplement gives the [binary cubic trace](intrinsic/optimisations.pdf#page=6), [wire classification](intrinsic/optimisations.pdf#page=10) and [smaller alphabets](intrinsic/optimisations.pdf).
- **Elementary Rule 54** — Start with [the layout of a row](rule54/rule54.pdf#page=6), [the word of 304 cells](rule54/rule54.pdf#page=14) and [fixed tails for all machines](rule54/rule54.pdf#page=17). See [why phase 98 means halt](rule54/rule54.pdf#page=10) and [the route of one read](rule54/rule54.pdf#page=11). See [why eight probes suffice](rule54/rule54.pdf#page=27). [Theorem 49](rule54/rule54.pdf#page=28) shows that the probes and the word have the same unique match on a compiled halting row. A [loader](rule54/rule54.pdf#page=17) shortens the middle for both words. [Proposition 34](rule54/rule54.pdf#page=21) decodes the tape at the match. [Theorem 54](rule54/rule54.pdf#page=29) locates the marked row. The supplement works through [a collision](rule54/supplement.pdf) and gives the [interpreter table](rule54/supplement.pdf#page=6), [running times](rule54/supplement.pdf#page=8), [commands of the builds](rule54/supplement.pdf#page=12) and [argument that the word of 304 cells occurs in one collision only](rule54/supplement.pdf#page=10).
  - **One stack, two encodings** — Compare [finite-start Appendix C.3](finite-start/supplement.pdf#page=10) and [Rule 54 Appendix B.2](rule54/supplement.pdf#page=7). On blank input the same one-state machine gives an 8,071-bit left stack. The finite-start loader occupies 59,066 sites, excluding the fixed hardware. The Rule 54 compiler expands the left stack in unary and needs more than $2^{8105}$ cells in the middle alone. For a fixed machine and an $n$-bit input, the Rule 54 middle has $O(n+1)$ bits. [Loading](rule54/rule54.pdf#page=20) takes exponentially many elementary Rule 54 steps.
- **Planar occurrence** — Start with the [dependency table](census/census.pdf#page=3) and [the guards for rule 594](census/supplement.pdf#page=14). See how a single alignment recovers a whole row in [the circuit proof](census/census-anywhere.tex). For direct encodings, see the [fourteen templates](census/supplement.pdf#page=3) and the [nine-site test for rule 231](census/census.pdf#page=28). Compare [rule 2142](census/census.pdf#page=10) with [the cut table](census/supplement.pdf#page=13), which is followed by an example showing why rule 628 needs different probes when the band repeats. Then follow [three tests on one plane](census/census.pdf#page=25) and [the effect of changing the exterior](census/census.pdf#page=30) in 42 classes. For the thirteen alarm classes, [can three sites suffice?](census/census.pdf#page=31)
  - **Four sites** — The [column alarm](census/census.pdf#page=22) gives an unrestricted test for every square, zero-drift intrinsically universal host. The aligned test needs only one pixel. A [worked example in 3506](census/supplement.pdf#page=16) traces the four samples to a pixel in the alarm block.
  - **Prediction** — [Proposition 3 of the Rule 110 note](census/rule110.pdf#page=7) proves P-completeness directly for all 13 intrinsic classes (26 rules). Section 4 separates the published NC reductions for two freezing classes from the conditional transfer to 27 classes under logspace reductions.

## Reading a rule number

The articles and visualization use [Wolfram’s numbering for symmetric
five-neighbour rules](https://wolframscience.com/nks/notes-5-2--symmetric-5-neighbor-2d-cellular-automaton-rules/).
Each [case](shared/figures/fig-neighbourhoods.pdf) contributes its weight
if it makes the centre live. With two live neighbours, 2a means adjacent
and 2o opposite. [Banks’ rule 3506](https://moea.github.io/universal-automata/#atlas?wolfram=3506) has S2o.
Removing it gives 3506 − 32 = [3474](https://moea.github.io/universal-automata/#atlas?wolfram=3474).

| Live neighbours | 0 | 1 | 2a | 2o | 3 | 4 |
|---|---:|---:|---:|---:|---:|---:|
| Birth | 1 | 4 | 64 | 8 | 128 | 256 |
| Survival | 2 | 16 | 512 | 32 | 1024 | 2048 |

The [Lean definitions](../lean/Universal/Rules.lean), file names, command
arguments and stored data use the original identifiers, with the six birth
bits first. Use [wolfram.py](wolfram.py) from the repository root to
translate in either direction.

```sh
python3 -B papers/wolfram.py 3506 3474 595 603       # 3824 3312 453 461
python3 -B papers/wolfram.py --from-lean 81 452 990  # 131 594 766
```

Elementary Rule 54 and Rule 110 keep their usual one-dimensional numbers.

## Which results depend on one another?

The finite-start and intrinsic constructions are independent. The former
uses the [U15 compiler](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/U15Universal.lean#L118-L125)
without passing through the new Rule 54 detector.
The pattern occurrence article preserves every mixed query on arbitrary Rule 54 rows in at least
262 classes (236 direct and 26 circuit classes). For the fixed unrestricted tests the
proof also covers 60 more direct classes. A halt produces an aligned word that gives a
planar match. Any such match recovers the eight marked bits together in one Rule 54
generation, which implies a halt. These 322 classes (624 rules) join the 13 classes
from [intrinsic Theorem 6.1](intrinsic/intrinsic.pdf#page=24), where a spreading alarm
uses the same machine compiler and bypasses Rule 54.
The separate proofs for grid and unrestricted occurrence can use different encodings.
Census Theorem 7.2 puts both tests and a fully specified square pattern
on one plane. Their successful observations may occur at different
locations and times. Malformed source strings yield valid planes on
which all three tests fail. The [target languages](census/census.pdf#page=6)
reject malformed descriptions of starts.

| Initial plane | Observation | Conclusion |
|---|---|---|
| Initially uniform with finite changes | Fixed origin, even ticks or all ticks | For each of 595 and 603 the background alternates. On encoded lists every first hit is even. Complement both the start and test for the exchange. |
| Either uniform plane with finite changes | [Four horizontal sites anywhere](finite-start/finite-start.pdf#page=20) | Complete for 595 and 603 with **1001**, and for 1087 and 1055 with **0110**, at every sufficiently large odd spacing. |
| Uniform with finite changes | Pattern on an affine grid, including unrestricted search | Decidable in at least 809 classes (1,584 rules), including 11 of the 13 intrinsic classes. |
| Piecewise periodic | Pattern on an affine grid, including unrestricted search | Decidable in at least **26 classes (46 rules)** by the five procedures in [planar Appendix H](census/supplement.pdf#page=19). |
| Fixed doubly periodic exterior with finite changes | Fixed square anywhere or at the origin, or four vertical probes anywhere | Every intrinsically universal host under [Definition 2.1](intrinsic/intrinsic.pdf#page=4) admits these [tests on the same start](intrinsic/intrinsic.pdf#page=30). |
| Piecewise periodic | At most three sites on a grid. Anywhere, up to twelve sites or a fully specified square pattern. | In **335 classes (650 rules)** all three tests share a tiled start. A logspace printer describes it in $O(n+1)$ bits on an $n$-bit input. |
| A chosen piecewise-periodic exterior per rule with finite changes | All three tests on the same changes | In **82 classes (152 rules)** a bounded-height bitmap of $O(n+1)$ cells specifies the changes for an $n$-bit input. |

A fixed exterior can have infinite seams. In [rule 594](census/supplement.pdf#page=14)
the input strip separates the repeating circuit above from a blank half-plane
below. In the thirteen intrinsic classes, finite changes to a doubly periodic
tiling of the blank block suffice.

**Why the counts overlap.** The [one-step](../lean/Rule54/Counts.lean)
and [two-step](../lean/Rule54/Diamond.lean) tests confine 784 and 20 additional
classes. Three [affine classes](../lean/Rule54/AffineDecision.lean) bring the
decidable uniform count to 807. The two OR classes raise the checked bound
to 809. The [short orbits](../lean/Rule54/ShortRules.lean) and
[equal pairs](../lean/Rule54/FrozenRules.lean) add eighteen classes to the tiled
bound, all already confined on uniform exteriors. The confinement tests account for **49 of the 335** classes
(90 rules) and **42 of the 82** with fixed exteriors (80 rules). Among
the 82, two classes have positive finite-start constructions. That leaves
38 classes (68 rules) unresolved here on uniform backgrounds.

**How many cells must the observer read?** These are cumulative counts
from the [certified witnesses](../lean/Rule54/ObserverCounts.lean) for
unrestricted occurrence. Each is a lower bound on the number of classes
that admit such a test.

| Maximum specified cells | 4 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|
| Classes covered | 13 | 256 | 279 | 334 | 334 | 335 |
| Numbered rules | 26 | 507 | 543 | 648 | 648 | 650 |

[Ten sites suffice](../lean/Computability/TheoremL.lean) on the common
printed start in 334 classes. Only the witnesses for 131 and its exchange
1775 use twelve. The counts give no lower bounds on individual test sizes.

For arbitrary Rule 54 rows, [one probe per site](../lean/Rule54/MixedDirect.lean)
transfers every mixed query in 236 direct classes (470 rules). In 88 of them
(176 rules) it also transfers monochromatic queries. These vertically repeated
encodings give no additional bitmap witnesses.

The 335 use Rule 54 or intrinsic simulation. For unrestricted rectangle
occurrence, Cook’s Rule 110 compiler would add 1283 and 1785 (336 classes,
652 rules) with a larger pattern. The prediction transfer to 27 further classes assumes a separate
hardness result for Rule 110.

## Build

From the repository root, with latexmk and pdfLaTeX on PATH, run
`make -C papers` to build all ten PDFs.

| Article | Build all associated documents | Build only the supplement |
|---|---|---|
| Finite-start computation | `make -C papers finite-start` | `make -C papers finite-start-supplement` |
| Intrinsic universality | `make -C papers intrinsic` | `make -C papers optimisations` |
| Elementary Rule 54 | `make -C papers rule54` | `make -C papers rule54-supplement` |
| Planar occurrence | `make -C papers census` | `make -C papers supplement` |

Build the two notes individually with `make -C papers rule110` and `make -C papers clock`.

To package one article, keep its folder alongside
[shared](shared), which holds the common preamble, author information,
acknowledgment, references, rule numbering, marked-row statement and neighbourhood diagram. The article’s bibliography includes
only cited items.

Run `make -C papers index` with Python 3 to rebuild the articles and
regenerate [proofs.md](proofs.md). This checks labels, page numbers and
links to declarations in the audit lists. It checks each bibliography against
the citations in that article. For intrinsic universality it compares the printed
Rule 3474 lookup matrix, rule names, tile groups, exchanges and both sets of costs with the
Lean literals. For pattern occurrence it checks the site counts in the direct
directory and summary against `Sparse.histogram`, the five shorter tests
against `ObserverCounts.shortened` and all four cumulative rows against
`ObserverCounts.cumulative`.
It also compares the 335 entries in the supplement’s directory
with the catalogue and the cut tables, and matches the 26 Rule 110
layouts, exchanges, delays and other readout parameters against
[`CA.certifiedD`](../lean/TheoremD.lean). To run the proof checks themselves
use the [verification instructions](../README.md#checking-the-proofs).

| Audit | Command from the repository root |
|---|---|
| Main · Lean 4.37.1 | `(cd lean && lake build Audit)` |
| Joint · Lean 4.23.0 | `python3 -B lean/Rule54/check.py --jobs 3` |
| Serial · one line in both hosts, Lean 4.23.0 | `python3 -B lean/Strong/check.py --serial --jobs 4` |
| Finite-start supplement, Appendix B · nine lines in 595 and 603, Lean 4.23.0 | `python3 -B lean/Strong/check.py --jobs 4` |

For a single proof client, [`import Strong`](../lean/Strong/README.md#one-import-for-both-layouts)
provides the two layouts on both hosts, including the colour exchanges.
The [Mathlib supplement](../lean/Computability/README.md) proves
completeness of the four finite-start tests, primitive recursiveness of
the serialized encoder and membership for finite changes to a periodic plane.

Both finite-start commands run the [**Bounds** audit](../lean/Strong/Common/OptimalAudit.lean).
Each also checks the concrete support bounds for the corresponding memory design.
To refresh the [finite-start source map](finite-start/builds.md), add
`--keep "$NINE"` and `--keep "$SERIAL"` respectively, specifying two new
directories. After building the papers, run
`python3 -B papers/proofs.py --strong-sources "$NINE" "$SERIAL"`.
This checks each selected file against its recorded hash, including
the generated Lean sources.
The **Joint** build checks the [finite-cone search and affine-grid
decision procedure](../lean/Strong/README.md#searching-arbitrary-finite-lists).

For the **Occurrence**, **Planar**, **Loader**, **Loader2**, **Early**, **Combined** and **Combined2** entries, run the following from
the repository root. Choose a new directory for the first build.

```sh
BUILD="$(mktemp -d)/joint"
python3 -B lean/Rule54/check.py --occurrence --jobs 2 --keep "$BUILD"
python3 -B lean/Rule54/variants.py planar --reuse "$BUILD" --keep "$BUILD/planar"
python3 -B lean/Rule54/variants.py loader --reuse "$BUILD" --keep "$BUILD/loader" --compare "$BUILD/proofs"
python3 -B lean/Rule54/variants.py loader2 --reuse "$BUILD" --keep "$BUILD/loader2" --compare "$BUILD/proofs"
python3 -B lean/Rule54/interior/replay.py --reuse "$BUILD" --out "$BUILD/interior" --jobs 4
python3 -B lean/Rule54/variants.py early --reuse "$BUILD" --interior "$BUILD/interior" --keep "$BUILD/early"
python3 -B lean/Rule54/variants.py combined --reuse "$BUILD" --interior "$BUILD/interior" --keep "$BUILD/combined" --compare "$BUILD/early"
python3 -B lean/Rule54/variants.py combined2 --reuse "$BUILD" --interior "$BUILD/interior" --keep "$BUILD/combined2"
```

The first command after setting the directory includes the Joint audit
and adds the 25 wire certificates for the unrestricted tests in §9. For a trusted retained
kernel build, set `BUILD` to that directory and replace `--keep "$BUILD"`
with `--reuse "$BUILD"` in the first Python command. Choose unused output
directories for the replays. **Planar** checks a fixed decoder and, for each fixed machine
and initial state, a packet of $O(n+1)$ bits on $n$ input bits. It imports
the census and the compact loader into one environment.
**Occurrence** checks the [binary codec](../lean/Rule54/InstanceBinary.lean)
and the [five-rectangle printer](../lean/Rule54/AlarmRectanglePrinter.lean)
on the thirteen intrinsic classes.
The commands `loader` and `loader2` check the long word on the two compact
starts (Rule 54 Corollary 51). The command [`interior/replay.py`](../lean/Rule54/interior/README.md)
excludes the word of 304 cells from the rows inside the collisions, and the
last three commands prove that it detects halting, for the original seed and
for Theorem 22 and Proposition 29, in separate environments.
The `--compare` checks require identical upstream revisions and hashes
and compare the literal target sources recorded in `sources.json`.
Loader and Loader2 share `LiteralWord` with the original program. Combined shares
`ShortLiteral` and its dependency `LiteralWord` with Early. Each
[proof](../lean/Rule54/CommonWord.lean) establishes equality throughout
the word. The [shared bank model](../lean/Rule54/BankModel.lean) separates
the seed choice from the marker. The [planar audit](../lean/Rule54/variants/PlanarAudit.lean)
compares the original and compact words with two extra bits on the left
and one on the right. The second bit on the left is needed for reflection.
The [display lemma](../lean/Rule54/LoaderAlignment.lean) places the entire
padded word on the compact row at a single time and alignment. The [verification guide](../lean/Rule54/Unrestricted.md#reproduction)
explains how to inspect the generated sources. The proof index links
the scripts that extend the corresponding audit lists.

**Printed** checks [census Theorem 7.2](../lean/Computability/TheoremL.lean)
on every binary string, with a variable machine and input. The exact
[probe counts](../lean/Rule54/ObserverCounts.lean) refer to distinct coordinates
of these specific tests in both colour conventions. The build verifies
the fixed interpreter and literal tile printers for all 335 classes
and the bitmap printers for the 82 fixed exteriors in [planar Appendix G](census/supplement.pdf#page=17).
Use the retained build above and set `MATHLIB` to the
[prepared Mathlib checkout](../lean/Computability/README.md#run-the-checks).

```sh
python3 -B lean/Rule54/printed.py --joint "$BUILD" --mathlib "$MATHLIB" --keep "$BUILD/printed"
```

## Matching the papers to the proofs

The [shared preamble](shared/article-preamble.tex) pins proof and data links to
[source revision d12b3bc](https://github.com/moea/universal-automata/tree/d12b3bcc2381fef60b3618d6c6080688a21e9ba2).
Companion links inside the PDFs open the [tagged edition](https://github.com/moea/universal-automata/tree/papers-d12b3bc/papers).
The [proof index](proofs.md) links the typeset results to their Lean declarations.
The [snapshot manifest](manifest.json) and the [type export](declarations.json) were written for
edition 3d2decc and have not been regenerated for later ones.
For [Theorem 3.2](intrinsic/intrinsic.pdf#page=7), see the [binary count](../lean/Universal/TypicalLower.lean)
and [transfer](../lean/BalancedHosts.lean). The Rule 54
[observer replay](../lean/Rule54/observer.py) checks the full station words.
For each edition, tag the commit containing
the rebuilt PDFs as `papers-<short source revision>`.

After the builds above, keep the five replays and `printed` under `$BUILD` as
shown and the finite-start builds in `$NINE` and `$SERIAL`. Build the
combined library in a fresh directory, or set `LIB` to a previously
built library and skip the first two commands. Set `MATHLIB` to the
[prepared Mathlib checkout](../lean/Computability/README.md#run-the-checks).
You can also set `EFFECTIVE` to a retained Mathlib supplement and skip its build.
From the repository root run

```sh
LIB="$PWD/lean/Strong/.lake/build/lib/lean"
python3 -B lean/Strong/library.py --keep "$LIB" --reuse "$BUILD" --nine "$NINE" --serial "$SERIAL"
EFFECTIVE="$PWD/lean/Computability/.lake/build/lib/lean"
python3 -B lean/Computability/check.py --mathlib "$MATHLIB" --strong "$LIB" --keep "$EFFECTIVE"
make -C papers index
python3 -B papers/proofs.py --strong-sources "$NINE" "$SERIAL"
python3 -B papers/release.py bundle --joint "$BUILD" --nine "$NINE" --serial "$SERIAL" --library "$LIB" --mathlib "$MATHLIB" --effective "$EFFECTIVE"
```

The last command imports each of thirteen Lean environments separately. It
checks the names and defining modules in the index, then exports the
pretty-printed types to [declarations.json](declarations.json). Run
[declarations.py](declarations.py) with the same six directory arguments
to refresh the types alone. Both commands accept `--main DIR` for a retained
Main library containing `Audit.olean`. As with any cached build, the
imported objects must correspond to the sources used to produce them.

The command also writes a versioned ZIP under `papers/dist/`. It contains
the four papers, their four supplements, both notes, proof sources, data, twelve build manifests and four
generated patches. The manifest records the upstream pin, toolchains,
hashes of generated sources including the collision batches, and a
SHA-256 digest covering the metadata and all file hashes. Run
`python3 -B papers/release.py verify PATH_TO_ZIP` to check its contents
against the manifest. Replaying Lean requires the pinned upstream sources
and the toolchains listed above.
