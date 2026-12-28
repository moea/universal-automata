# Three papers on the same square grid

Each paper introduces its own definitions and examples. Theorem letters
match the [Lean index](proofs.md) across the series. Section, lemma and
proposition numbers are local.

| Paper | Main question and starting point | Sources |
|---|---|---|
| I · [Finite-Start Computation in Two-State Isotropic Cellular Automata on the Square Grid](finite-start/finite-start.pdf) | Can a machine run from a finite list of live sites? Theorem H gives the list for 453 and 461. Observe the origin at even times. | [TeX](finite-start/finite-start.tex) · [Literature](finite-start/strong-literature.md) · [Lean](../lean/Strong/README.md) |
| II · [Intrinsic Universality in Thirteen Two-State Isotropic Cellular Automata](intrinsic/intrinsic.pdf) | Can a rule reproduce every planar cellular automaton by exact block replacement? Theorems A–C give the construction, a geometric obstruction and the intermediate street automaton. | [TeX](intrinsic/intrinsic.tex) · [Patterns](../data/README.md) · [Lean](../lean/TheoremA.lean) |
| III · [Fixed-Grid Halting in Elementary Rule 54 and 335 Classes of Planar Cellular Automata](census/census.pdf) | How much can a fixed observer detect? Start with the five-cell count in 990. Theorems D–G treat Rule 110 circuits, the Rule 54 detector, direct codes and Rule 54 circuits. | [TeX](census/census.tex) · [Searches](../data/search/census.md) · [Lean](../lean/Rule54/README.md) |

## Reading a rule number

Each PDF prints the same [numbering section](shared/rule-numbering.tex)
and [diagram](shared/figures/fig-neighbourhoods.pdf) near the beginning.
They follow [the Lean definitions](../lean/Universal/Rules.lean).
The worked examples in each paper then use its own rules.

## Which results depend on one another?

- Paper I proves its finite-start result independently. Paper II proves its block simulations independently. Their comparison uses both results and a confinement test.
- Paper III gives 296 direct classes and 26 circuit classes, or **322 classes and 624 numbered rules**. Applying its detector to Theorem A gives **335 and 650**. Cook’s Rule 110 compiler is an explicit hypothesis for the extra class 1121/1949, bringing the totals to **336 and 652**. The all-row simulations themselves require no compiler.
- Finite changes to a fixed patterned plane are possible in **82 classes and 152 rules**. Of those 82, confinement rules out a uniform background in 42 and Theorem H supplies one in two. Paper III explains why these arguments leave 38 undecided.

## Build

From the repository root, with latexmk and pdfLaTeX on PATH, run
`make -C papers`. Individual targets are `make -C papers finite-start`,
`make -C papers intrinsic` and `make -C papers census`. Alternatively run
`latexmk -pdf census.tex` from the census directory, and analogously for
the other two. To package one article, keep its folder alongside
[shared](shared), which holds the common preamble, author information,
references, rule numbering and neighbourhood diagram. The article’s bibliography includes
only cited items.

Run `make -C papers index` with Python 3 to rebuild the articles and
regenerate [proofs.md](proofs.md). This checks labels, page numbers and
links to declarations in the audit lists. It also compares Paper II’s printed
Rule 3312 lookup matrix, rule numbers, exchanges and tile costs with the
Lean literals. To run the proof checks themselves
use the [verification instructions](../README.md#checking-the-proofs).

| Audit | Command from the repository root |
|---|---|
| Main · Lean 4.37.1 | `(cd lean && lake build Audit)` |
| Joint · Lean 4.23.0 | `python3 -B lean/Rule54/check.py --jobs 3` |
| 453 and 461 · Lean 4.23.0, separate import paths | `python3 -B lean/Strong/check.py --jobs 4` |

In working drafts, file links are relative to the PDF in this source tree.
The [shared preamble](shared/article-preamble.tex) also accepts a Git commit
via `\reporev`. For a release, define that macro before loading the preamble
to point the file links and the [byline](shared/byline.tex) to that revision.

## Temporary comparison copy

[integrated/](integrated/) holds the previous combined draft just for
comparison during the split. Its timings and some subsidiary counts predate
the revisions. It is outside the default build and proof index. All three
papers build without it.
