# Finding the layouts for Paper III

The [fixed-grid paper](../../papers/census/census.pdf) uses explicit witnesses.
The route by which they were found is relevant to the limits of the search.
The numbers in the first table are historical observations.

## From a signal to a complete circuit

The initial search used still wires. We counted each rule and its exchange
once and left out the 528 classes whose uniform planes alternate.

| Stage | Classes | Criterion |
|---|---:|---|
| B0 off | 1,552 | At least one representative, out of 2,048 numbered rules with B0 off |
| Travelling signal | 613 | Wire width and spatial period each at most four |
| Turns, splitter and gate | 45 | Reusable in 3824 and 3832, single-use in 43 |
| Complete single-use Rule 110 layout | 25 | A subset of the 43, now in [rule110.json](../rule110.json) |

Both component searches can miss working parts. Later searches gave reusable
tiles for three of the remaining 18 (3312, 3792 and 3728), leaving
[fifteen candidates](../README.md#candidates-for-computational-universality).
They also supplied reusable tiles for 3760, 3768, 3800, 3736 and 3320,
where the first search had missed at least one part.

For Rule 54 we kept the signal types and searched ordered lists of wires.
A veto needs its blocking pulse first. A merge must deliver the same timing
from either input. The [ordered circuits](../README.md#ordered-circuits)
use duplication, veto and disjoint merge, with a shorter variant using XOR
in eight hosts. The [actual blocks and caps](../../lean/Rule54/Circuits/towers.json)
include the wire lengths and turns. A correct output bit alone does not
certify the histories at the edges.

The [stripe for 81](../README.md#rule-81-on-a-cylinder) came separately
from [Péter Naszvadi’s cylinder](https://conwaylife.com/forums/viewtopic.php?p=128058#p128058).
Both Rule 54 layouts add (30,22) and (49,20) to each 128 × 64
component. The binary version adds (40,32) as well. Without that site
a late pulse at tick 521 violates the binary seam. Decode the late
pulse as zero and keep it as a separate symbol in later generations.
The [three-symbol check](two81.py) verifies the 17 compatible triples
and all seams. [Lean](../../lean/Universal/Stripe81/Two.lean) proves the
readout for arbitrary rows at all times.

With the input markers, host, sampling point and clock fixed, the
[single-edit search](one_edit.py) toggles a site repeated at the same
offset in each component. Try columns 0–127 (then superpose the marker)
or 4–131 (keeping the cap intact). Include deletions of live sites.
Count positions before superposing the marker, which can mask a
change in the cap. Of 8,448 placements, 284 pass ticks 4 and 520 on 001
in lane order. None also works for 011. The [C++17 test](one_edit.cpp)
shrinks the simulated horizontal interval on both sides at each step,
preserving the full cone for the samples. Periodic vertical boundaries
realise the specified bi-infinite inputs. This rules out one toggle in
these alignments. Different markers, sample locations, clocks or a
redesigned component could change the answer.

## Vertical periods and cuts

The [window checks](../../lean/Rule54/check_codes.py) cover all 4,096 numbers.
Eight of the first 129 classes have alternating uniform planes. The staggered
codes add nineteen such classes, and 81, 453 and 461 bring the total to 30.

For pairs of columns, each row has four bits, two per source symbol.
Retain four successive rows. A fifth suffices to compute the middle row
after two steps for all eight triples. If it passes, draw an edge to the
last four rows. A cycle through a readable row gives a periodic code.
This gave twelve paired Rule 54 classes. For Rule 110 in 1121, imposing
an additional constraint on the two edge rows gave a strip that works
with any exterior.

The [staggered searches](README.md#periodic-rule-54-columns) record
all horizontal residues and both phases in a row label. For one tick,
the vertices are pairs of rows. Appending a third tests the middle row.
The two-residue search contributed 140 classes. A restricted family of
four-residue labels contributed six more. Another 21 came from including
intermediate truth tables in the spacer search.
[The independent replay](../../lean/Rule54/staggered.py) checks the selected
witnesses and removes overlaps up to exchange.

The [band test](../../lean/Rule54/finite_changes.py) replays 32 selected
cuts, including the intermediate ticks. For 2442 use the same height-four
columns as for 2474. The earlier checkerboard witness does not supply the cut.
The [combined test](band_cuts.py) includes eleven strip cases with the
same splice proof. For 3156 it tests the five-bit source windows needed
to restore the neighbour-dependent row.

## What negative results mean

| Check | Scope of the computation |
|---|---|
| [Ordered wires](../circuit.py) | No solution through twelve operations with the given ports and primitives. Parity excludes thirteen. No geometric bound follows. |
| [Rule 54 ordered wires](ordered54.py) | For masks 5, 6, 9 and 10, no path through depth 16 without XOR or depth 8 with XOR. With parity and the [positive paths](../circuit54.py), the minima are 18 and 10. |
| [Rule 81, one toggle](one_edit.py) | No one-site edit repeated in every block with the two alignments, markers and readout above. |
| [Shield](../../lean/Rule54/strip_minimum.py) | Minimum height 21 for two distinct fixed pictures of width two, two ticks, restoration without a shift and arbitrary exterior in 1121. |
| [Four-tick test](../../lean/Rule54/cones.py) | 82 classes survive in the one-bit, one-tick model with no drift, labels independent of the horizontal position and a distinguishing row at tick four. |
| [Intermediate elementary rules](../../lean/Rule54/BlockSearch.md#elementary-hosts) | Only Rule 54 and 147 in the specified width, time and drift ranges. |

These exclusions concern the stated models. The Lean proofs of the
positive layouts do not depend on exhaustion of any search.


## Replaying the new checks

From the repository root, with assertions enabled, run

```sh
python3 -B data/circuit54.py
python3 -B data/search/ordered54.py
python3 -B data/search/two81.py
python3 -B data/search/one_edit.py
python3 -B data/search/band_cuts.py
python3 -B data/search/one_probe.py
```

The final test concerns a possible simplification of Theorem E. At time
4t inspect elementary cell 4kP−6 for k = −D−413−jC. The
[collision tests](one_probe.py) find a hit in the accepted return,
none in either initial encounter, the rejected return or 11,240 positive-slot
transport cases. A deliberately misplaced normalisation produces a
false positive. [Normaliser](../../lean/Rule54/Normaliser.lean) excludes
that kind of encounter from slots greater than one, and
[ProbeFacts](../../lean/Rule54/ProbeFacts.lean) checks the inputs for the
phase-98 candidate and the bit indexing. A complete proof must still
carry the slot identity throughout the orbit argument and certify the
interior times of the relevant collisions. The census uses the proved
three-probe theorem throughout.
