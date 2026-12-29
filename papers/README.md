# Three papers on the same square grid

Each PDF opens with a linked table of contents. Each paper introduces
its own definitions and examples. The separate [proof index](proofs.md)
gives Lean declarations and source links by theorem letter, result number
and PDF page. Section, lemma and proposition numbers are local.
The abstracts spell out the mathematics in plain text. The only markup
inside them is `\emph` and `\textbf` for emphasis in the PDFs.

| Paper | Main question and starting point | Sources |
|---|---|---|
| I · [Finite-Start Computation in Two-State Isotropic Cellular Automata on the Square Grid](finite-start/finite-start.pdf) | Can a machine run from a finite list of live sites? Theorems H and H′ give separate lists for 453 and 461. Observe the origin at even times or at any time. | [TeX](finite-start/finite-start.tex) · [Literature](finite-start/strong-literature.md) · [Lean](../lean/Strong/README.md) |
| II · [Intrinsic Universality in Thirteen Two-State Isotropic Cellular Automata](intrinsic/intrinsic.pdf) | Can a rule reproduce every planar cellular automaton by exact block replacement? Theorems A–C give the construction, a geometric obstruction and the intermediate street automaton. | [TeX](intrinsic/intrinsic.tex) · [Patterns](../data/README.md) · [Lean](../lean/TheoremA.lean) · [Clock supplement](../lean/Universal/Clock/README.md) |
| III · [Halting by Pattern Occurrence in Elementary Rule 54 and 335 Classes of Planar Cellular Automata](census/census.pdf) | Can a pattern detect halting anywhere at any time? Start with rule 990. Theorems D–G give the simulations and grid test. Theorems I–K give the word, logspace compiler and unrestricted planar count. | [TeX](census/census.tex) · [Searches](../data/search/census.md) · [Lean](../lean/Rule54/README.md) · [Occurrence](../lean/Rule54/Unrestricted.md) · [Logspace](../lean/Rule54/Logspace.md) |

## Reading a rule number

Each PDF prints the same [numbering section](shared/rule-numbering.tex)
and [diagram](shared/figures/fig-neighbourhoods.pdf) near the beginning.
They follow [the Lean definitions](../lean/Universal/Rules.lean).
The worked examples in each paper then use its own rules.

## Which results depend on one another?

- Paper I proves its finite-start result independently. Paper II proves its block simulations independently. Their comparison uses both results and a confinement test.
- Paper III gives 296 direct classes and 26 circuit classes, or **322 classes and 624 numbered rules**. The thirteen hosts of Theorem A give **335 and 650** for both observation problems. They use a pixel of an encoded row for the grid test and the alternating alarm of Paper II for unrestricted occurrence. Cook’s Rule 110 compiler is an explicit hypothesis for the extra class 1121/1949, bringing the totals to **336 and 652**. The all-row simulations themselves require no compiler.
- With the grid test, finite changes to a fixed patterned plane are possible in **82 classes and 152 rules**. Of those 82, confinement rules out a uniform background in 42 and Theorems H and H′ supply one in two. Paper III explains why these arguments leave 38 undecided.

## Build

From the repository root, with latexmk and pdfLaTeX on PATH, run
`make -C papers`. Individual targets are `make -C papers finite-start`,
`make -C papers intrinsic` and `make -C papers census`. Alternatively run
`latexmk -pdf census.tex` from the census directory, and analogously for
the other two. To package one article, keep its folder alongside
[shared](shared), which holds the common preamble, author information,
acknowledgment, references, rule numbering and neighbourhood diagram. The article’s bibliography includes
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
| 453 and 461 · nine lines, Lean 4.23.0 | `python3 -B lean/Strong/check.py --jobs 4` |
| Serial · one line in both hosts, Lean 4.23.0 | `python3 -B lean/Strong/check.py --serial --jobs 4` |

Both finite-start commands run the [**Bounds** audit](../lean/Strong/Common/OptimalAudit.lean).
Each also checks the concrete support bounds for the corresponding memory design.

For the **Occurrence** and **Loader** entries, run the following from
the repository root. Choose a new directory for the first build.

```sh
BUILD="$(mktemp -d)/joint"
python3 -B lean/Rule54/check.py --occurrence --jobs 2 --keep "$BUILD"
python3 -B lean/Rule54/variants.py loader --reuse "$BUILD"
python3 -B lean/Rule54/variants.py early --reuse "$BUILD"
```

The first command after setting the directory includes the Joint audit
and adds the 25 wire certificates for Theorem K. For a trusted retained
build, replace `--keep` with `--reuse`. The next two commands check the
logspace loader of Theorem J and the shorter marker of Section 4 in
separate environments. The [verification guide](../lean/Rule54/Unrestricted.md#reproduction)
explains how to inspect the generated sources. The proof index links
the scripts that extend the corresponding audit lists.

All three papers cite [proof revision b5d0e0d](https://github.com/moea/universal-automata/tree/b5d0e0dad4aed949672744010f287ff0088a116d).
The [shared preamble](shared/article-preamble.tex) uses the full commit hash
for links to data and companion PDFs. The [byline](shared/byline.tex)
prints its short form.

## Temporary comparison copy

[integrated/](integrated/) holds the previous combined draft just for
comparison during the split. Its timings and some subsidiary counts predate
the revisions. It is outside the default build and proof index. All three
papers build without it.
