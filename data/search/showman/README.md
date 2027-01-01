# Halting under two encodings

This directory goes with Theorem S16 of [the supplement](../../../papers/census/supplement.pdf#page=23)
to the article on pattern occurrence. For every Turing machine $\mathsf M$ the theorem gives a
one-dimensional automaton and an initial row $r_x$ for each input $x$, such that one state occurs in the
orbit of $r_x$ exactly if $\mathsf M$ halts on $x$. In every intrinsically universal planar automaton one
encoding of these rows has a halting test on four cells. Under another encoding every finite set of
patterns occurs for all but finitely many inputs or for only finitely many.

The reason is a second track. Besides the run on $x$ each row shows finite runs on many other inputs,
each between two walls (the *rooms*, which form the *gallery*). The simulated automaton exchanges the
tracks in every step, so that every finite part of the run on $x$ is also shown by a room. The theorem
depends on these rows as well as on the encoding. It says nothing about rows without a gallery, about
Rule 54 or about the encodings of Sections 3 and 4 of the article.

[Corollary 6.8](../../../papers/census/census.pdf#page=21) of the article needs one room only. It uses
two rows for each input, and no set of patterns, finite or infinite, serves both. It is
`CA.Showman.halting_hidden` in [ShowmanRoom.lean](../../../lean/Universal/ShowmanRoom.lean).

## What is formal

The main statement is `CA.Showman.halting_depends_on_encoding` in
[ShowmanPatterns.lean](../../../lean/Universal/ShowmanPatterns.lean), for every size $n$ of the gallery
and every set of lines on which the row is repeated; the supplement puts it on one line.
[ShowmanWide.lean](../../../lean/Universal/ShowmanWide.lean) proves the same for simulations with
rectangular blocks and a translation in each generation
(`CA.Showman.halting_depends_on_encoding_wide`).
[ShowmanHosts.lean](../../../lean/Universal/ShowmanHosts.lean) applies the theorem to the thirteen
classes of $\mathsf{Uni}$ and their complements.

| Supplement | Lean | File |
|---|---|---|
| $\mathrm{st}$, $f'$, $f$; $f'\circ f'=f$ | `Machine.st`, `Machine.turn`, `Machine.both`; `two_turns` | [Showman.lean](../../../lean/Universal/Showman.lean) |
| the list $x_0,x_1,\dots$ and its two properties | `listed`, `listed_lists` | Showman.lean |
| $A_x$, $Z_u$, $B_n$, $r_{x,n}$, $r_x$ | `own`, `room`, `gallery`, `opening`, `row` | Showman.lean; `row` in ShowmanPatterns.lean |
| (a), (b), (c) | `own_west`, `room_still`; `gallery_room`, `gallery_gap`; `own_room` | Showman.lean |
| the state $\mathsf e$ detects halting | `sign_iff` | Showman.lean |
| (d), (e), Lemma S15 | `window_in_room`, `room_in_opening`, `words_all_or_nothing` | Showman.lean |
| part (i) | `RowEncodingDetects` | ShowmanPatterns.lean |
| patterns of $F$ as words of $f'$, equation (2) | `patterns_as_words` | ShowmanPatterns.lean |
| parts (ii) and (iii) | `all_or_nothing`, `SimulationHides` | ShowmanPatterns.lean |
| finite support of $r_{x,n}$ and of $E'(\hat r_{x,n})$ | `opening_finite`, `single_finite` | Showman.lean, ShowmanPatterns.lean |
| a machine that halts on infinitely many inputs and fails to halt on infinitely many | `seeker_mixed` | ShowmanPatterns.lean |

`all_or_nothing` does not pass through Lemma S15 and equation (2). It combines (d) and (e) with the
lemma `window_decides`, which also gives `patterns_as_words`.

Only written: that $r_x$ is computed in logarithmic space, $\Sigma^0_1$-completeness for a suitable
machine, and the remarks on other rows and on tests at prescribed places. The halting set of the
machine in `seeker_mixed` is decidable, so part (ii) does not rest on undecidability.

```
cd lean && lake build Universal Audit
```

## Program

`python3 -B gallery.py` runs $f'$ on $r_{x,n}$ for two machines and six inputs each, and collects all
windows of 1 to 4 sites that are ever shown. For the second machine only words of ones are listed in the
gallery. The program shares no code with the Lean proof. It uses two processes and takes about a
minute; the optional argument is the number of processes.

| | halts on ones of length | not on | inputs agree from $n$, for widths 1, 2, 3, 4 |
|---|---|---|---|
| parity | 2, 4, 8 | 1, 3, 7 | 8, 16, 64, 128 |
| powers of two; otherwise it sweeps back and forth for ever | 1, 2, 4 | 3, 5, 6 | 96, 96, 96, 96 |

These $n$ are the least among the sizes tried. In all runs the windows for $n$ are among those for
larger $n$, as the theorem requires. Controls: without the gallery, and with it but at even steps
only, which is the orbit of $f$, some windows occur for all inputs on which the machine halts and for
no other; and applying the local rule of $f'$ to every cell gives the same rows. Each run has finitely
many steps (500 and 4,000); no window was new after step 128.

## Literature

Searches by topic found no result that says that the detection of halting by a fixed pattern depends
on the encoding of a simulation. The nearest are these; the article cites all of them.

* Guillon, Meunier and Theyssier, *Clandestine simulations in cellular automata* (JAC 2010), embed
  every one-dimensional automaton in one with simple column factors, and in one with a simple limit
  language. Theyssier, *The mirage of universality in cellular automata* (2021), Section 5, calls this
  hidden universality. There the simulator is made for the purpose and all initial configurations are
  considered together.
* Delvenne, Kůrka and Blondel, *Decidability and universality in symbolic dynamical systems* (2006),
  Section 9, discuss why the initial points and the observed properties have to be restricted in a
  definition of universality.
* Ollinger, *Intrinsically universal cellular automata* (2008), Theorem 9, states that it is undecidable
  for every intrinsically universal automaton whether a given pattern occurs in the orbit of a given
  configuration. This agrees with Theorem S16, which is about the configurations of one encoding.
