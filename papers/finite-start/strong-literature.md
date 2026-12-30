# Finite starts in two-state cellular automata

Literature notes for [Theorems H and H′](finite-start.pdf), 29 December 2026

## What the search found

The closest constructions make different choices about the available hardware. In the sources examined I found no earlier example with **all** of the following properties.

- Every site on the square lattice uses one synchronous, isotropic binary rule on the centre and its four edge neighbours.
- The input is a finite disturbance of a spatially uniform plane. The uniform orbit may alternate.
- One effective construction applies to arbitrary finite binary Turing machines and inputs.
- Halting is equivalent to seeing one specified colour at one fixed site on an input-independent schedule.

Theorems H and H′ supply two exchange classes with this combination. The same finite list works at even ticks (H) and at all ticks (H′) because the first hit, if any, is even. The search supports a qualified novelty claim. It does not establish historical priority. In particular, other authors use *strong universality* with additional requirements. Both of our rules lack a quiescent state. Sampling their two-step maps gives a quiescent background at the cost of allowing radius two.

## The closest comparisons

| Source | What matters for comparison |
|---|---|
| E. F. Codd, [*Cellular Automata*](https://openlibrary.org/books/OL5615248M/Cellular_automata), 1968, pp. 11–12 and Proposition 6 on p. 27 | A designated cell signals completion. Computation must also give the requested output on a tape. The definition requires passive tapes and a quiescent blank. Codd explicitly allows the machine to remain active. His binary impossibility result uses those tape requirements. |
| E. R. Banks, [Universality in cellular automata](https://doi.org/10.1109/SWAT.1970.27), 1970, p. 200 | Banks proposes watching the first change of a designated cell. In 453 and 461 the uniform plane already changes on every tick. The 13-site terminal in Theorems H and H′ keeps the observed site dark throughout the idle cycle. |
| E. R. Banks, [*Information Processing and Transmission in Cellular Automata*](https://www.bitsavers.org/pdf/mit/lcs/tr/MIT-LCS-TR-0081.pdf#page=27), 1971, Chapters V–VII | The five-site binary example uses an infinite installation. The finite five-site register machine uses three states. Its wires grow and reflect a signal. Banks's minimum-state discussion on p. 27 assumes growth cannot continue without bound after computation. His finite binary construction uses a larger neighbourhood. |
| M. Sipper, [Quasi-uniform computation-universal cellular automata](https://doi.org/10.1007/3-540-59496-5_324), 1995, and [*Evolution of Parallel Cellular Machines*](https://www.moshesipper.com/pubs/epcm_book.pdf#page=33), 1997, §§2.4–2.5 | A binary finite starting pattern on the same neighbourhood operates two registers. Their two semi-infinite columns have a different local rule from the surrounding cells. Section 2.5 reduces the number of distinct rules to two. The [claim about uniform memory on p. 27](https://www.moshesipper.com/pubs/epcm_book.pdf#page=37) relies on the preceding discussion of Codd. A single rule suffices for a halt-bit test with an alternating exterior and active memory. The stronger passive tape specification remains distinct. |
| K. Imai, H. Ishizaka and V. Poupet, [5-State Rotation-Symmetric Number-Conserving Cellular Automata are not Strongly Universal](https://arxiv.org/pdf/1610.00333), Definitions 1, 2 and 6 | The quiescent symbol is part of their automaton and defines which configurations are finite. Their definition asks to simulate Turing machines. Their impossibility theorem concerns a number-conserving family. |
| M. Margenstern, [About Strongly Universal Cellular Automata](https://arxiv.org/pdf/1304.6316#page=1), §1 | This definition requires a quiescent background and two identical consecutive configurations at halting. The uniform exterior in our two hosts changes forever, even when the observed site signals a halt. |
| I. Baburin et al., [Universality Frontier for Asynchronous Cellular Automata](https://arxiv.org/pdf/2502.05989), Appendix A | The [historical paragraph before Definition 30](https://arxiv.org/pdf/2502.05989#page=19) invokes Codd and describes q-finite starts as having a specified state outside finitely many sites. Our starts satisfy this input condition. Definition 30 permits a fixed ultimately periodic background and calls for output decoding. Theorem H asks only for the halt bit. |
| G. Richard, [Rule 110, universality and catenations](https://richardg.users.greyc.fr/publis/Richard_2008a.pdf#page=3), Definition 1.1 | A logspace input map for each machine produces a configuration with ultimately periodic tails. Occurrence of a word is the test. Section 7.3 gives a logspace implementation of our uniform list map for an explicit table and tape, with a fixed single-site observer. |
| E. Goles, D. Maldonado, P. Montealegre and N. Ollinger, [On the complexity of the stability problem of binary freezing totalistic cellular automata](https://arxiv.org/pdf/1912.02953#page=6), §2 | The complement of stability asks whether an initially inactive cell ever becomes active. Translating that site to the origin gives the observer of H′. Their input repeats an $n \times n$ tile. At most $n^2$ sites in that tile can activate before the orbit stabilizes. In H′ the disturbance has finite support and can keep spreading. |
| D. Eppstein, [Growth and decay in Life-like cellular automata](https://arxiv.org/pdf/0911.2890#page=7), §4 | Escape from finite boxes and eventual periodicity are complementary for individual finite patterns. That treatment sets aside birth on zero neighbours. In §9 we follow differences from the moving uniform plane, allow a two-tick return to the box and decide grid queries even outside it. |
| G. Theyssier, [The mirage of universality in cellular automata](https://arxiv.org/pdf/2112.01090#page=9), pp. 9–10 of the preprint | The distinction between transient and repeatable gate simulation explains the need to verify the entire feedback trajectory. Theorem H also needs finite initialization, storage, and a detector protected against other traffic. |

## Which ingredients are older?

[Rendell, *Turing Machine Universality of the Game of Life*](https://link.springer.com/book/10.1007/978-3-319-19842-2), Chapters 8–9, gives growing stacks and a stack constructor in the eight-neighbour Game of Life. The [thesis](https://uwe-repository.worktribe.com/output/822575/turing-machine-universality-of-the-game-of-life) describes how new stack cells are built at the ends. A disturbance on the homogeneous diagonal here propagates without any prior construction of successive cells.

[Eppstein, §6](https://arxiv.org/pdf/0911.2890#page=14) discusses capped rows of HighLife replicators and long periods. [Mazoyer and Terrier](https://doi.org/10.1016/S0304-3975(98)00150-9) study signal generation in one-dimensional cellular automata, including words produced at one cell. Our use of echoes needs a physical port at which successive data bits can be written independently and sampled without destroying subsequent returns. The one-line construction shares that port with the clock.

The additive dynamics of Rule 90 are classical. [Martin, Odlyzko and Wolfram](https://www-users.cse.umn.edu/~odlyzko/doc/arch/cellular.automata.pdf) give the algebraic framework. [Gravner, Gliner and Pelfrey](https://www.math.ucdavis.edu/~gravner/replication/rep2.pdf#page=3) discuss dyadic replication in one-dimensional additive systems. The construction in the paper embeds this evolution on a diagonal, writes and probes it with particles and schedules successive words so earlier writes do not spoil the readout.

The digitwise finite automata used in §9 have a precedent in [Boudet and Comon](https://doi.org/10.1007/3-540-61064-2_27). Here a bounded carry tests linear constraints on spacetime grid indices. Combining that test with a repeated finite orbit decides the entire infinite grid query.

The fixed interpreter is the machine of [Neary and Woods, Table 16](https://dna.hamilton.ie/assets/dw/NearyWoods-FI09.pdf#page=17). The [pinned Lean compiler proof](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/U15Universal.lean) provides the source reduction through bi-tag systems. The [formal table and halting lemma](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/SourceMachine.lean#L98) agree with Table 16 on p. 121. The unique missing transition is u₁₀ reading b, or index 9 reading true. The [worked explanation on p. 123](https://dna.hamilton.ie/assets/dw/NearyWoods-FI09.pdf#page=19) instead names c. The strong proof uses that machine result independently of the elementary Rule 54 simulation.

For a formalisation comparison, [Myreen and Carneiro](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2025.25) verify Life in Life by circuits in HOL4. That is a self-simulation in the eight-neighbour model. Theorem H proves a different statement, from the finite machine and tape to the behaviour of one physical cell. The [Lean proof map](../../lean/Strong/README.md) gives the exact dependencies.

## The input convention and the radius bound

[Ollinger, Theorem 9](https://arxiv.org/pdf/0906.3213#page=5) and [Ollinger and Richard, Theorem 11](https://richardg.users.greyc.fr/publis/Ollinger-Richard_2011.pdf#page=12) pose their pattern problems using a finite configuration. [Ollinger's talk, slide on deciding the pattern problem](https://www.univ-orleans.fr/lifo/membres/Nicolas.Ollinger/talks/2008/12/tiuca.pdf#page=25) allows ultimately periodic inputs. This distinction affects eleven of the thirteen classes in [Intrinsic Universality](../intrinsic/intrinsic.pdf). Block substitution can encode a uniform blank by a nonuniform periodic plane. The decision procedure in [Finite-Start Computation](finite-start.pdf) applies to finite changes of a uniform colour, even with the pattern supplied as input. Each of those eleven representatives has a quiescent zero. On the reading that permits only finite changes to a quiescent blank, each contradicts the implication from intrinsic universality to undecidability of pattern occurrence. This comparison does not assume an intended reading. The [census](../census/census.pdf) gives a fixed four-cell pattern with undecidable occurrence on finite changes to a suitable fixed doubly periodic exterior in each of the same rules.

[Bienvenu, Desfontaines and Shen, Lemma 2.14](https://lmcs.episciences.org/1633/pdf#page=8) force an injective reduction by making the source computation test whether an earlier input gives the same image. In §11.3 a fixed universal source runs a program chosen after the encoder. Searching earlier indices in one finite family suffices to force distinct pictures. The sizes of a diamond and its intersections with diagonals then bound the space needed at tick zero.

## Search scope and limits

I searched indexed papers and preprints, followed references on small universal machines, and checked indexed community discussions of rules on this neighbourhood. Terms included “two-state five-neighbor”, “binary von Neumann”, “four-neighbour”, “finite configuration”, “strong universality”, “q-finite”, “alternating background”, “echo wire”, “quiescent” and “non-uniform”. Searches included both the original rules and their colour exchanges. The following aliases were computed from the 32 entries in each truth table using [Golly's MAP convention](https://golly.sourceforge.io/Help/Algorithms/QuickLife.html).

| Rule | MAP | Exchange | MAP |
|---|---|---|---|
| 453 | `MAPn0wqiA` | 1739 | `MAP7qvNBg` |
| 461 | `MAPn2xqiA` | 1227 | `MAP7qnJBg` |

Rule numbers are not portable between catalogues. Exact-string searches miss unpublished constructions, unindexed patterns, alternative encodings and papers that describe a rule without naming it. Demonstrations of gliders, gates or large finite computations alone do not settle the all-input, unbounded-time question.
