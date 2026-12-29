# Three papers on the same square grid

Each PDF opens with a linked table of contents. Each paper introduces
its own definitions and examples. The separate [proof index](proofs.md)
gives Lean declarations and source links by theorem letter, result number
and PDF page. Section, lemma and proposition numbers are local.
The abstracts spell out the mathematics in plain text. The only markup
inside them is `\emph` and `\textbf` for emphasis in the PDFs.

| Paper | Main question and starting point | Sources |
|---|---|---|
| I · [Finite-Start Computation in Two-State Isotropic Cellular Automata on the Square Grid](finite-start/finite-start.pdf) | Can a machine run from a finite list of live sites? For each of 453 and 461, Theorems H and H′ use the same list for observation at even times or at any time. | [TeX](finite-start/finite-start.tex) · [Source map](finite-start/builds.md) · [Literature](finite-start/strong-literature.md) · [Lean](../lean/Strong/README.md) |
| II · [Intrinsic Universality in Thirteen Two-State Isotropic Cellular Automata](intrinsic/intrinsic.pdf) | Can a rule reproduce every planar cellular automaton by exact block replacement? Theorems A–C give the construction, the geometry of filled components and the intermediate street automaton. | [TeX](intrinsic/intrinsic.tex) · [Patterns](../data/README.md) · [Lean](../lean/Universal/README.md) · [Clock construction](../lean/Universal/Clock/README.md) |
| III · [Halting by Pattern Occurrence in Elementary Rule 54 and 335 Classes of Planar Cellular Automata](census/census.pdf) | Can a pattern detect halting anywhere at any time? Start with rule 990. Theorems D–G give the simulations and grid test. Theorems I–K give the word, logspace compiler and unrestricted planar count. | [TeX](census/census.tex) · [Searches](../data/search/README.md) · [Lean](../lean/Rule54/README.md) · [Occurrence](../lean/Rule54/Unrestricted.md) · [Logspace](../lean/Rule54/Logspace.md) |

## Following a proof

- **I** — Follow [one move to the right](finite-start/finite-start.pdf#page=11) through the [routing certificate](finite-start/finite-start.pdf#page=13). Trace [a request and reply](finite-start/finite-start.pdf#page=16) through two crossings. The [one-line controller](finite-start/finite-start.pdf#page=20) shares a diagonal between the clock and tape.
- **II** — Start with the [street construction](intrinsic/intrinsic.pdf#page=7) and [two-wave lemma](intrinsic/intrinsic.pdf#page=9). Trace [one update of 3312](intrinsic/intrinsic.pdf#page=11), then check [how adjacent tiles agree on their common edge](intrinsic/intrinsic.pdf#page=15). See the [device diagrams](intrinsic/intrinsic.pdf#page=16) and [lower bounds for disjoint alphabets](intrinsic/intrinsic.pdf#page=25).
- **III** — Follow the [shaded path](census/census.pdf#page=2) from the [near miss](census/census.pdf#page=10) to the [eight-bit test](census/census.pdf#page=12). For [Theorem K](census/census.pdf#page=5), work through the [false alignments](census/census.pdf#page=23) and [overlapping triples](census/census.pdf#page=24), then try [rule 2254](census/census.pdf#page=27) against the [cut table](census/census.pdf#page=28). [Theorem J](census/census.pdf#page=29) and its [shorter-span corollary](census/census.pdf#page=33) give a separate route from the eight-bit test to a logspace printer. The [Rule 110 circuits](census/census.pdf#page=37) are in Appendix C.

## Reading a rule number

Each PDF prints the same [numbering section](shared/rule-numbering.tex)
and [diagram](shared/figures/fig-neighbourhoods.pdf) near the beginning.
They follow [the Lean definitions](../lean/Universal/Rules.lean).
The worked examples in each paper then use its own rules.

## Which results depend on one another?

- Paper I proves its finite-start result independently. Paper II proves its block simulations independently. Their comparison uses both results and a confinement test.
- Paper III gives 296 direct classes and 26 circuit classes, or **322 classes and 624 numbered rules**. The thirteen hosts of Theorem A give **335 and 650** for both observation problems. They use a pixel of an encoded row for the grid test and four collinear alarm pixels for unrestricted occurrence. The direct witnesses use at most eleven specified cells. Only the stripe for rule 81 and its exchange uses twelve. Cook’s Rule 110 compiler is an explicit hypothesis for the extra class 1121/1949, bringing the totals to **336 and 652**. The all-row simulations themselves require no compiler.
- With unrestricted observation and the same twelve-cell bound, finite changes to a fixed patterned plane are possible in **82 classes and 152 rules**. Confinement rules out a uniform background in 42 of those classes. For the separate question of a fixed observation grid on a uniform start, Theorems H and H′ give two positive cases. These arguments leave 38 undecided.

## Build

From the repository root, with latexmk and pdfLaTeX on PATH, run
`make -C papers`. Individual targets are `make -C papers finite-start`,
`make -C papers intrinsic` and `make -C papers census`. To package one
article, keep its folder alongside
[shared](shared), which holds the common preamble, author information,
acknowledgment, references, rule numbering and neighbourhood diagram. The article’s bibliography includes
only cited items.

Run `make -C papers index` with Python 3 to rebuild the articles and
regenerate [proofs.md](proofs.md). This checks labels, page numbers and
links to declarations in the audit lists. It checks each bibliography against
the citations in that article. It also compares Paper II’s printed
Rule 3312 lookup matrix, rule names, tile groups, exchanges and costs with the
Lean literals and Paper III’s direct witness counts with
`Sparse.histogram`. To run the proof checks themselves
use the [verification instructions](../README.md#checking-the-proofs).

| Audit | Command from the repository root |
|---|---|
| Main · Lean 4.37.1 | `(cd lean && lake build Audit)` |
| Joint · Lean 4.23.0 | `python3 -B lean/Rule54/check.py --jobs 3` |
| 453 and 461 · nine lines, Lean 4.23.0 | `python3 -B lean/Strong/check.py --jobs 4` |
| Serial · one line in both hosts, Lean 4.23.0 | `python3 -B lean/Strong/check.py --serial --jobs 4` |

Both finite-start commands run the [**Bounds** audit](../lean/Strong/Common/OptimalAudit.lean).
Each also checks the concrete support bounds for the corresponding memory design.
To refresh the [Paper I source map](finite-start/builds.md), add
`--keep "$NINE"` and `--keep "$SERIAL"` respectively, specifying two new
directories. After building the papers, run
`python3 -B papers/proofs.py --strong-sources "$NINE" "$SERIAL"`.
This checks each selected file against its recorded hash, including
the generated Lean sources.
The **Joint** build checks Paper I's [finite-cone search and affine-grid
decision procedure](../lean/Strong/README.md#searching-arbitrary-finite-lists).

For the **Occurrence**, **Loader**, **Early** and **Combined** entries, run the following from
the repository root. Choose a new directory for the first build.

```sh
BUILD="$(mktemp -d)/joint"
python3 -B lean/Rule54/check.py --occurrence --jobs 2 --keep "$BUILD"
python3 -B lean/Rule54/variants.py loader --reuse "$BUILD" --keep "$BUILD/loader" --compare "$BUILD/proofs"
python3 -B lean/Rule54/variants.py early --reuse "$BUILD" --keep "$BUILD/early"
python3 -B lean/Rule54/variants.py combined --reuse "$BUILD" --keep "$BUILD/combined" --compare "$BUILD/early"
```

The first command after setting the directory includes the Joint audit
and adds the 25 wire certificates for Theorem K. For a trusted retained
kernel build, set `BUILD` to that directory and replace `--keep "$BUILD"`
with `--reuse "$BUILD"` in the first Python command. Choose unused output
directories for the three variants. The next three commands check Theorem J,
the shorter marker and their combination in separate environments.
The `--compare` checks require identical upstream revisions and hashes
and compare the literal target sources recorded in `sources.json`.
Loader shares `LiteralWord` with the original program. Combined shares
`ShortLiteral` and its dependency `LiteralWord` with Early. Each
[proof](../lean/Rule54/CommonWord.lean) establishes equality on the
entire interval. The [verification guide](../lean/Rule54/Unrestricted.md#reproduction)
explains how to inspect the generated sources. The proof index links
the scripts that extend the corresponding audit lists.

Use the accompanying source tree for the exact proofs and data in this
draft. PDF links follow the repository’s `main` branch. To pin a release,
set `\reporev` in the [shared preamble](shared/article-preamble.tex) to
the commit containing all three papers, the proofs and the data. That
single value controls both the byline and the links.

## Temporary comparison copy

[integrated/](integrated/) holds the previous combined draft just for
comparison during the split. Its timings and some subsidiary counts predate
the revisions. It is outside the default build and proof index. All three
papers build without it.
