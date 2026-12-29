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

- **I** — Follow [one move to the right](finite-start/finite-start.pdf#page=11) through the [routing certificate](finite-start/finite-start.pdf#page=13). Trace [a request and reply](finite-start/finite-start.pdf#page=15) through two crossings. The [one-line controller](finite-start/finite-start.pdf#page=19) shares a diagonal between the clock and tape.
- **II** — Start with the [street construction](intrinsic/intrinsic.pdf#page=7) and [two-wave lemma](intrinsic/intrinsic.pdf#page=9). Trace [one update of 3312](intrinsic/intrinsic.pdf#page=11), then check [how adjacent tiles agree on their common edge](intrinsic/intrinsic.pdf#page=14). See the [device diagrams](intrinsic/intrinsic.pdf#page=16) and [lower bounds for disjoint alphabets](intrinsic/intrinsic.pdf#page=25).
- **III** — The [dependency chart](census/census.pdf#page=3) separates the two observers. Read [Theorem K](census/census.pdf#page=6), then compare [the crossing with a near miss](census/census.pdf#page=11). [Theorem J](census/census.pdf#page=15) preserves both unrestricted tests on a logspace-printed row. The [shorter-span corollary](census/census.pdf#page=19) changes one production. For fixed exteriors, see [rule 2254](census/census.pdf#page=34) and the [table of cuts](census/census.pdf#page=35). The [Rule 110 circuits](census/census.pdf#page=40) have a separate proof in Appendix B.

## Reading a rule number

Each PDF prints the same [numbering section](shared/rule-numbering.tex)
and [diagram](shared/figures/fig-neighbourhoods.pdf) near the beginning.
They follow [the Lean definitions](../lean/Universal/Rules.lean).
The worked examples in each paper then use its own rules.

## Which results depend on one another?

- Paper I proves its finite-start result independently. Paper II proves its block simulations independently. Their comparison uses both results and a confinement test.
- Paper III gives 296 direct classes and 26 circuit classes, or **322 classes and 624 numbered rules**. The thirteen hosts of Theorem A give **335 and 650** for both observation problems. They use a pixel of an encoded row for the grid test and four collinear alarm pixels for unrestricted occurrence. At most twelve specified cells suffice in every one of the 335 classes. Cook’s Rule 110 compiler is an explicit hypothesis for the extra class 1121/1949, bringing the totals to **336 and 652**. The all-row simulations themselves require no compiler.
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
Lean literals. To run the proof checks themselves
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
python3 -B lean/Rule54/variants.py loader --reuse "$BUILD" --keep "$BUILD/loader"
python3 -B lean/Rule54/variants.py early --reuse "$BUILD" --keep "$BUILD/early"
python3 -B lean/Rule54/variants.py combined --reuse "$BUILD" --keep "$BUILD/combined"
```

The first command after setting the directory includes the Joint audit
and adds the 25 wire certificates for Theorem K. For a trusted retained
build, replace `--keep` with `--reuse`. The next three commands check the
logspace loader of Theorem J, the shorter marker of the corollary in Section 5 and their
combination in separate environments. Each variant needs a fresh output directory.
Compare the `LiteralWord` entries in `$BUILD/proofs/sources.json` and
`$BUILD/loader/sources.json` for the original target. Compare `ShortLiteral`
in the early and combined manifests for the shorter target. Each
[proof](../lean/Rule54/CommonWord.lean) establishes equality on the
entire interval. The [verification guide](../lean/Rule54/Unrestricted.md#reproduction)
explains how to inspect the generated sources. The proof index links
the scripts that extend the corresponding audit lists.

All three papers cite [proof revision 2520539](https://github.com/moea/universal-automata/tree/2520539b22abf062965d63e2f1069735991ab561).
The [shared preamble](shared/article-preamble.tex) uses the full commit hash
for links to proofs, data and companion PDFs. The [byline](shared/byline.tex)
identifies this baseline. Use the accompanying source tree to reproduce
the revised proofs, including the shared first-hit argument, the explicit
alarm costs and the combined Rule 54 program.

## Temporary comparison copy

[integrated/](integrated/) holds the previous combined draft just for
comparison during the split. Its timings and some subsidiary counts predate
the revisions. It is outside the default build and proof index. All three
papers build without it.
