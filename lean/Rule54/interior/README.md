# The rows inside the collisions

The [kernel replay](../kernel/README.md) proves the first and the last row of
each of the 28,314 collisions of Vukovic's layout. The halting word of 304
cells needs more. It must not occur in any row in between, at any elementary
step. This directory proves that.

[TerminalWord.lean](../TerminalWord.lean) defines the word. It is the terminal
for a one with parameter 18, followed by two background digits and five
particles of a train.

```text
c 7^27 c7e1f70e1  dd  11d11ddd 11d11ddd 11d11ddd 11d11ddd 11d11
```

Ten of its cells, all within the first 128, already fail to occur in every
collision except the two that start with this terminal.

## What is proved

| File | Content |
|---|---|
| [InteriorClaims](InteriorClaims.lean) | `Core` is the pattern of ten cells. `Free r lo hi n` says that no translate of it lies in the cells that the interval `[lo,hi)` of `r` determines during the first `n` steps. `pair` and `seam` reduce pairs and triples of blocks to triples of half the size. `leaf` evaluates a triple of 32-digit blocks for 64 steps on one number. |
| [InteriorFixtures](InteriorFixtures.lean) | `Absent f` says that the ten cells occur at no step before the last row of the collision `f`. `finish` obtains it from a triple of blocks. |
| [InteriorBuilder](InteriorBuilder.lean) | Constructs the proof terms from upstream's witness files. It is not trusted. The kernel checks each term. |
| [replay.py](replay.py) | Runs the 28,312 cases in batches and states the result in the generated module `InteriorRuns`. |

A record of upstream's database describes two adjacent blocks of `2^(k+1)`
digits and the block in the middle after `2^k` ticks. A pair of larger blocks
is covered by two triples of smaller ones for the first half of its time and by
the triple of their outcomes for the second half. A triple is covered by its
two pairs, except near the seam at late times, where the triple of outcomes
covers it. All cases together use 7,279 different smallest triples.

The remaining steps are in the parent directory.

| File | Content |
|---|---|
| [Terminal](../Terminal.lean), [TerminalFlight](../TerminalFlight.lean) | The first 285 cells of the word do not occur while a word is in flight. Five cells refute every position of the boundary between rest and motion except one. |
| [TerminalMeeting](../TerminalMeeting.lean) | The rows of a collision in a row with other stations agree with those of the isolated collision near its station and are at rest elsewhere. |
| [TerminalCode](../TerminalCode.lean), [TerminalCollisions](../TerminalCollisions.lean) | The two exceptional collisions. At a read of zero the word is absent (`low_none`). At a read of one it occurs once, after 1,252 steps, at the first cell of the terminal (`high_once`, `high_occurs`). Subtractions are evaluated up to 40 particles and extended to 1,250 (`subtract_word`). |
| [TerminalRoute](../TerminalRoute.lean), [TerminalReads](../TerminalReads.lean), [TerminalOrbit](../TerminalOrbit.lean) | Every tick of one read, then of the whole orbit. The exceptional collision takes place exactly at a signal. |
| [SingleSignal](../SingleSignal.lean), [SingleCompact](../SingleCompact.lean), [SingleDirect](../SingleDirect.lean) | There is at most one signal. |
| [TerminalHalting](../TerminalHalting.lean) | `marked` checks the 396 phases of a program and `decides` gives the equivalence with halting and the uniqueness of the match, for every prefix of 285 to 304 cells. |

## What is inherited and what is new

The upstream development is used at its pinned revision and none of its files
is changed. The rule, the layout, the compiler, the collisions, the clearances
and the induction over reads come from there. New are the absence of the word
from the rows in between, the argument on flights, the uniqueness of the
signal and the change of one production, from 98 → [99] to 98 → [4].

**The change is necessary for this word.** The theorems concern the rows of the
changed programs. On the unchanged rows the word is not a test for halting,
because the terminal with parameter 18 for a one is not in their programs. More
generally [terminal.py](../terminal.py) shows that each bit which the unchanged
program processes at phase 98 also occurs at phase 0, 92 or above 150, so no
single collision there is specific to halting. The
[long word](../Unrestricted.md) covers the unchanged rows.

## Run the checks

Let `BUILD` be a build retained with [`check.py --keep`](../README.md#retaining-a-joint-build).

```sh
python3 -B lean/Rule54/interior/replay.py --reuse "$BUILD" --out "$BUILD/interior" --jobs 4
python3 -B lean/Rule54/variants.py early --reuse "$BUILD" --interior "$BUILD/interior" --keep "$BUILD/early"
python3 -B lean/Rule54/variants.py combined --reuse "$BUILD" --interior "$BUILD/interior" --keep "$BUILD/combined"
python3 -B lean/Rule54/variants.py combined2 --reuse "$BUILD" --interior "$BUILD/interior" --keep "$BUILD/combined2"
python3 -B lean/Rule54/terminal.py
```

The first command takes about four minutes with four jobs on an Apple laptop
(14 minutes of processor time) and writes 2.6 GB. Each replay takes three to
five minutes. Each ends with an audit that rejects every axiom except
`propext`, `Classical.choice` and `Quot.sound`, and prints

```text
Verified the halting word of 304 cells for the program combined.
```

| Program | Production at 98 | Theorem |
|---|---|---|
| `early` | 4 | [`Detector.Early.word`](../variants/TerminalEarly.lean), on the seed of the original compiler |
| `combined` | 4 | [`Detector.Combined.tape_word`](../variants/TerminalCombined.lean), with one unary counter loaded from binary digits |
| `combined2` | 4 | [`Detector.Combined.tape_word`](../variants/TerminalCombined2.lean), with both counters loaded |

In both versions of `tape_word` the two outer words are quantified before the
machine. For each machine and state one logspace transducer prints them with a
middle word of linear length. The word of 304 cells occurs in the orbit of the
resulting row, at any position and elementary time, if and only if the machine
halts. It then occurs at exactly one position and time.

To see that the certificate can fail, give `makeRun` in
[InteriorBuilder](InteriorBuilder.lean) the family 18 with argument 12, which is
the excluded terminal. The kernel rejects the term. With argument 11 it accepts
it.
