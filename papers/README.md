# Three papers on the same square grid

Each of the three articles opens with a linked contents page and introduces its own
notation and examples. Theorem letters are shared across papers.
The [proof index](proofs.md) links each result to its PDF page, Lean
declarations and audit. The [type export](declarations.json) records the
statements Lean prints in each build. Other numbering is local.

| Paper | Main question and starting point | Sources |
|---|---|---|
| [Finite-Start Computation in Two-State Isotropic Cellular Automata on the Square Grid](finite-start/finite-start.pdf) | Will the origin ever be live? Theorem H′ encodes halting for rules 453 and 461 with one memory diagonal. | [TeX](finite-start/finite-start.tex) · [Source map](finite-start/builds.md) · [Literature](finite-start/strong-literature.md) · [Lean](../lean/Strong/README.md) |
| [Intrinsic Universality in Thirteen Two-State Isotropic Cellular Automata](intrinsic/intrinsic.pdf) | Can a rule reproduce every planar cellular automaton by exact block replacement? Theorems A–C cover universality, optimal simulation costs, the geometry of filled components and the intermediate street automaton. | [TeX](intrinsic/intrinsic.tex) · [Patterns](../data/README.md) · [Lean](../lean/Universal/README.md) · [Clock construction](../lean/Universal/Clock/README.md) |
| [Halting by Pattern Occurrence in Elementary Rule 54 and 335 Classes of Planar Cellular Automata](census/census.pdf) | Can a pattern detect halting anywhere at any time? Start with rule 990. Theorems D–G give the simulations and grid test. Theorems I–K give the word, logspace compiler and unrestricted planar count. [Theorem L and its corollary](census/census.pdf#page=5) put grid, sparse and filled-square tests on one logspace start. | [TeX](census/census.tex) · [Searches](../data/search/README.md) · [Lean](../lean/Rule54/README.md) · [Occurrence](../lean/Rule54/Unrestricted.md) · [Logspace](../lean/Rule54/Logspace.md) |

## Supplements

**Intrinsic universality.** [Smaller Alphabets and Tile Sets for Intrinsic Simulation](intrinsic/optimisations.pdf)
gives a three-step simulation of binary rules of Manhattan radius three with
37 states (Proposition 3). Section B reduces the tile checks to 64 or 40
runs and gives universal cross rules with four or six states (Proposition 4).
See its [TeX source](intrinsic/optimisations.tex), [proof index](proofs.md#intrinsic-supplement)
and [Lean guide](../lean/Universal/README.md#smaller-alphabets-and-tile-sets).

**Pattern occurrence.** [Alternative Circuit Constructions and Rule 110 Simulations](census/supplement.pdf)
contains the full proof of Theorem D, the two-addition variant for rule 81,
the protected strip in rule 1121 and the conditional halting tests on a grid.
[Appendix A](census/supplement.pdf#page=5) proves the nineteen-site Rule 54 test with a separate clock.
See its [TeX source](census/supplement.tex) and [proof index](proofs.md#circuit-supplement).

The title-page footnotes link to the copies at the cited repository revision. For the current drafts, open the PDFs above directly.

## Following a proof

- **Finite-start computation** — Follow [one move to the right](finite-start/finite-start.pdf#page=9), then trace [a probe and its reply](finite-start/finite-start.pdf#page=15) to see how the circuit reads a bit. The [installation checks](finite-start/finite-start.pdf#page=14) and [13-site terminal](finite-start/finite-start.pdf#page=16) lead to the first-hit proof. [Appendix A](finite-start/finite-start.pdf#page=26) gives the routing arithmetic and a [complete device replay](finite-start/finite-start.pdf#page=28). [Appendix B](finite-start/finite-start.pdf#page=29) compares the parallel design.
- **Intrinsic universality** — [Theorem A′](intrinsic/intrinsic.pdf#page=5) gives matching bounds for all 26 hosts. Follow the [two-block count](intrinsic/intrinsic.pdf#page=5) to the [corollary](intrinsic/intrinsic.pdf#page=6) giving a common sequence of hard targets for every universal host of Definition 1. For the upper bound, start with the [two-wave lemma](intrinsic/intrinsic.pdf#page=9), [one update of 3312](intrinsic/intrinsic.pdf#page=12) and the [balanced tables](intrinsic/intrinsic.pdf#page=14). Check [tile seams](intrinsic/intrinsic.pdf#page=17) against the [device diagrams](intrinsic/intrinsic.pdf#page=18). The [wire proofs](intrinsic/intrinsic.pdf#page=21) and [alphabet bounds](intrinsic/optimisations.pdf) can be read separately.
- **Pattern occurrence** — Start with the [three tests on one plane](census/census.pdf#page=5) and the [worked example for 452](census/census.pdf#page=35). The [near miss](census/census.pdf#page=9) motivates the [eight-bit test](census/census.pdf#page=12). [Appendix E](census/census.pdf#page=41) shows how to check an encounter.
  - **Census** — For [Theorem K](census/census.pdf#page=21), check [false alignments](census/census.pdf#page=22) and [overlapping triples](census/census.pdf#page=23), then try [rule 2254](census/census.pdf#page=25) against the [cut table](census/census.pdf#page=26).
  - **Four sites** — [Proposition 3](census/census.pdf#page=24) gives an unrestricted test for every square, zero-drift intrinsically universal host. The construction needs only one pixel at aligned positions and times.
  - **Printer** — Go straight to [Theorem J](census/census.pdf#page=27) and the [shorter marker](census/census.pdf#page=31). Both proofs are independent of the [Rule 110 circuits](census/supplement.pdf#page=3).
  - **Prediction** — [Proposition 6](census/census.pdf#page=38) proves P-completeness directly for all 13 intrinsic classes (26 rules). Appendix C also covers the published NC reductions for two freezing classes. The uniform argument for a further 27 classes uses an explicit hypothesis on Rule 110 prediction.

## Reading a rule number

Each main article uses the same [numbering](shared/rule-numbering.tex) and
[diagram](shared/figures/fig-neighbourhoods.pdf), following the
[Lean definitions](../lean/Universal/Rules.lean).

## Which results depend on one another?

The finite-start and intrinsic universality constructions are independent.
The pattern occurrence article combines 296 direct classes and 26 circuit classes (624 rules) with
the 13 classes of [Theorem A](intrinsic/intrinsic.pdf#page=4). Theorems G and K allow different
encoders for the two tests. Theorem L and its corollary give a single encoder for these tests and a filled square.

| Initial plane | Observation | Conclusion |
|---|---|---|
| Uniform with finite changes | Fixed origin, even ticks or all ticks | For each of 453 and 461 and each layout, one list works for both schedules. Complement the start and test for the exchange. |
| Either uniform plane with finite changes | [Four horizontal sites anywhere](finite-start/finite-start.pdf#page=18) | Complete for 453 and 461 with **1001**, and for 1739 and 1227 with **0110**, at every sufficiently large odd spacing. |
| Uniform with finite changes | Pattern on an affine grid, including unrestricted search | Decidable in at least 807 classes (1,580 rules), including 11 of the 13 intrinsic classes. |
| Piecewise periodic | Pattern on an affine grid, including unrestricted search | Decidable in the [three affine classes](census/census.pdf#page=36) (four rules) that raise the uniform count from 804 to 807. |
| Fixed doubly periodic exterior with finite changes | Fixed square anywhere or at the origin | Every intrinsically universal host under [Definition 1](intrinsic/intrinsic.pdf#page=4) admits such a halting test. |
| Piecewise periodic | Three sites on a grid. Anywhere, up to twelve sites or one filled square. | One logspace start supports all three tests in **335 classes (650 rules)**. |
| Fixed piecewise-periodic exterior with finite changes | All three tests on the same changes | **82 classes (152 rules)** with linear-area changes. |

A fixed exterior can have infinite seams. In [rule 452](census/census.pdf#page=35)
the input strip separates the repeating circuit above from a blank half-plane
below. In the thirteen intrinsic classes, finite changes to a doubly periodic
tiling of the blank block suffice.

Of the 82 classes, confinement rules out a uniform exterior for 42
(80 rules). The uniform case remains open here for 38 classes (68 rules)
for both fixed grids and unrestricted search. Cook’s Rule 110 compiler
would add 1121 and 1949 to the census (336 classes, 652 rules) with
a larger unrestricted pattern.

## Build

From the repository root, with latexmk and pdfLaTeX on PATH, run
`make -C papers` to build all five PDFs.

| Article | Build the article and its supplement, if any | Build only the supplement |
|---|---|---|
| Finite-start computation | `make -C papers finite-start` | — |
| Intrinsic universality | `make -C papers intrinsic` | `make -C papers optimisations` |
| Pattern occurrence | `make -C papers census` | `make -C papers supplement` |

To package one article, keep its folder alongside
[shared](shared), which holds the common preamble, author information,
acknowledgment, references, rule numbering and neighbourhood diagram. The article’s bibliography includes
only cited items.

Run `make -C papers index` with Python 3 to rebuild the articles and
regenerate [proofs.md](proofs.md). This checks labels, page numbers and
links to declarations in the audit lists. It checks each bibliography against
the citations in that article. For intrinsic universality it compares the printed
Rule 3312 lookup matrix, rule names, tile groups, exchanges and costs with the
Lean literals. For pattern occurrence it checks the direct witness counts against
`Sparse.histogram`. For the circuit supplement it matches the 26 Rule 110
layouts, exchanges, delays and other readout parameters against
[`CA.certifiedD`](../lean/TheoremD.lean). To run the proof checks themselves
use the [verification instructions](../README.md#checking-the-proofs).

| Audit | Command from the repository root |
|---|---|
| Main · Lean 4.37.1 | `(cd lean && lake build Audit)` |
| Joint · Lean 4.23.0 | `python3 -B lean/Rule54/check.py --jobs 3` |
| Serial · one line in both hosts, Lean 4.23.0 | `python3 -B lean/Strong/check.py --serial --jobs 4` |
| Appendix B · nine lines in 453 and 461, Lean 4.23.0 | `python3 -B lean/Strong/check.py --jobs 4` |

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

For the **Occurrence**, **Planar**, **Loader**, **Early** and **Combined** entries, run the following from
the repository root. Choose a new directory for the first build.

```sh
BUILD="$(mktemp -d)/joint"
python3 -B lean/Rule54/check.py --occurrence --jobs 2 --keep "$BUILD"
python3 -B lean/Rule54/variants.py planar --reuse "$BUILD" --keep "$BUILD/planar"
python3 -B lean/Rule54/variants.py loader --reuse "$BUILD" --keep "$BUILD/loader" --compare "$BUILD/proofs"
python3 -B lean/Rule54/variants.py early --reuse "$BUILD" --keep "$BUILD/early"
python3 -B lean/Rule54/variants.py combined --reuse "$BUILD" --keep "$BUILD/combined" --compare "$BUILD/early"
```

The first command after setting the directory includes the Joint audit
and adds the 25 wire certificates for Theorem K. For a trusted retained
kernel build, set `BUILD` to that directory and replace `--keep "$BUILD"`
with `--reuse "$BUILD"` in the first Python command. Choose unused output
directories for the four replays. **Planar** checks a linear-size packet
and a fixed decoder for each fixed machine and initial state. It imports
the census and the compact loader into one environment.
**Occurrence** checks the [binary codec](../lean/Rule54/InstanceBinary.lean)
and the [five-rectangle printer](../lean/Rule54/AlarmRectanglePrinter.lean)
on the thirteen intrinsic classes.
The last three commands check Theorem J,
the shorter marker and their combination in separate environments.
The `--compare` checks require identical upstream revisions and hashes
and compare the literal target sources recorded in `sources.json`.
Loader shares `LiteralWord` with the original program. Combined shares
`ShortLiteral` and its dependency `LiteralWord` with Early. Each
[proof](../lean/Rule54/CommonWord.lean) establishes equality on the
entire interval. The [shared bank model](../lean/Rule54/BankModel.lean) separates
the seed choice from the marker. The [planar audit](../lean/Rule54/variants/PlanarAudit.lean)
also compares the original and compact banks directly. The [verification guide](../lean/Rule54/Unrestricted.md#reproduction)
explains how to inspect the generated sources. The proof index links
the scripts that extend the corresponding audit lists.

**Printed** checks [Theorem L and the square corollary](../lean/Computability/TheoremL.lean)
on every binary string, with a variable machine and input. The exact
[probe counts](../lean/Rule54/ObserverCounts.lean) refer to distinct coordinates
of these specific tests in both colour conventions. The build verifies
the fixed interpreter and literal tile printers for all 335 classes
and the bitmap printers for the 82 fixed exteriors in [Appendix D](census/census.pdf#page=40).
Use the retained build above and set `MATHLIB` to the
[prepared Mathlib checkout](../lean/Computability/README.md#run-the-checks).

```sh
python3 -B lean/Rule54/printed.py --joint "$BUILD" --mathlib "$MATHLIB" --keep "$BUILD/printed"
```

## Matching the papers to the proofs

Links between papers, supplements and proof sources use absolute GitHub URLs at the [base revision
1b110ce](https://github.com/moea/universal-automata/tree/1b110ce28e477cc2be7dc9d5ec0298c45c2ffab9).
At that revision the intrinsic supplement is in Appendices A and B of the
main article, pp. 27–30. The [shared preamble](shared/article-preamble.tex)
selects those pages for that pin and the separate PDF for the next one.
The [snapshot manifest](manifest.json) identifies the sources for this
draft, including changes since that revision.

After the builds above, keep the four replays and `printed` under `$BUILD` as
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
the three papers, both PDF supplements, proof sources, data, twelve build manifests and four
generated patches. The manifest records the upstream pin, toolchains,
hashes of generated sources including the collision batches, and a
SHA-256 digest covering the metadata and all file hashes. Run
`python3 -B papers/release.py verify PATH_TO_ZIP` to check its contents
against the manifest. Replaying Lean requires the pinned upstream sources
and the toolchains listed above.

## Temporary comparison copy

The repository retains the previous combined draft under `papers/integrated/`
for comparison during the split. Its timings and some subsidiary counts predate
the revisions. It is outside the default build and proof index. All three
papers build without it.
