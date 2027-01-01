# How candidates were found

Rule numbers in the text follow [Wolfram](../../papers/README.md#reading-a-rule-number). Search scripts, file names and command examples use the Lean encoding. Convert a paper number with `python3 -B papers/wolfram.py N` from the repository root.

These optional searches reproduce the main steps behind the particle, circuit and
column constructions. The proof builds use the checked pictures and lookup
tables directly. Run the commands in this directory with a C++17 compiler
and Python 3.10 or later with assertions enabled. Each minimum below
applies only to the specified search model.

## Rule 474

The [layout](rule252/layout.py) specifies the two-input timing stations,
the paths connecting them and the three folded returns in each clock.
The gate uses the arrival times of two pulses to compute a veto and to
copy the result. [Intrinsic Universality](../../papers/intrinsic/intrinsic.pdf) gives its timing table.
The [generator](rule252/generate.py) replays the eleven station cases,
reconstructs the final witnesses
and checks the two Lean data files and the [tile patterns](../tiles/252.json).

```sh
python3 -B rule252/generate.py --check
```

## Rule 603

The first program mutates period-four oscillators and tests each oscillator
with particles on a range of tracks. The veto is a seven-cell oscillator.
The second search rewards two separating, translating components after a
single arrival. Its main loop shares the simulator in the first source.
Replay the selected candidates on the full plane before using them. Both
fitness functions are heuristics. Exact random search histories can depend
on the C++ implementation.

```sh
out=$(mktemp -d)
c++ -std=c++17 -O3 evolve.cpp -o "$out/gates"
"$out/gates" 900 > "$out/gates.log"
python3 -B gates.py "$out/gates.log"
sed '/^struct Member/,$d' evolve.cpp | cat - fanout.inc | c++ -x c++ -O3 -std=c++17 -o "$out/fork" -
"$out/fork" 540 > "$out/fork.log"
python3 -B fanout.py "$out/fork.log"
```

Omit the log argument to test just the specified devices. In the first
unsteered fork one output can hit the next input. The ten-cell oscillators
in the final fork redirect both outputs and restore a common particle
shape. The parity adapter absorbs one of those outputs. The other changes
both coordinates of the anchor modulo two relative to a free flight.

To check the entire routed layout, use [the independent plane
checker](../replay461.cpp), [the 128 local runs](../replay_tiles.py), or
the [Lean proof](../../lean/Theorem461.lean). The [browser replay](../461.html)
uses the same final pictures.

## Rule 595

The local change from 603 to 595 turns off B2o. The seven-cell H
particle and three steering devices still work. The veto and the
splitter used in 603 leave debris. Some new splitters produced two H
particles but left a different oscillator after the first hit.

We widened the search to five incoming shapes. Deleting (2,3) and
(3,4) from H gives the five-cell particle K. A 40-cell oscillator turns
one K into two H particles. One exit runs back alongside the approach.
Its offset and reflection let it pass the preceding H-to-K converter.
The [layout program](layout453.py) gives the exact pictures and port
coordinates for the selected devices.

| Resting sites | Operation | Ticks in isolation |
|---:|---|---:|
| 21 | Two H inputs, output H for A AND NOT B | 48 |
| 73 | H to K | 60 |
| 10 | K to H | 60 |
| 73 | H to K | 60 |
| 40 | K to two H | 80 |

The 73-cell converter changes both anchor coordinates modulo two
relative to free flight. The other devices preserve both parities.
Using that converter twice restores the original parities. Neighbouring
tests share 14, 22, 18 and 22 diagonal steps of free flight, each taking
two ticks. This reduces the total delay from 308 to 156 ticks. Joining
the outgoing routes twelve diagonal steps earlier gives the 132-tick
gate in the layout. The program checks this cut for all four inputs
and adds the timed bends. The C++ replay tests all the pieces together.

Run from this directory. The first command recovers the exact file
used for the [Lean proof](../../lean/Theorem453.lean).

```sh
python3 -B layout453.py | cmp - ../tiles/453.txt
out=$(mktemp -d)
c++ -std=c++17 -O3 ../replay461.cpp -o "$out/replay"
"$out/replay" 453 < ../tiles/453.txt
```

## From a signal to a circuit

Counting each rule with its live/dead exchange, the first still-wire
search considered the 1,552 classes with a representative having B0 off.
It left out the 528 classes whose uniform planes alternate. Wires of
width and spatial period at most four yielded travelling signals in 613
classes. We found turns, a splitter and a gate in 45 of these. Two sets
of parts were reusable (3506 and 3514). Of the other 43, 25 gave
[complete single-use Rule 110 circuits](../rule110.json).

Later searches found reusable tiles for three of the remaining 18
(3474, 3250 and 3248), leaving [fifteen candidates](../README.md#candidates-for-computational-universality).
They also found reusable tiles in 3504, 3512, 3258, 3256 and 3482,
where the first search had missed at least one part.

## Ordered circuit minima

For an elementary rule $F$ choose any Boolean function $A$ of two bits.
Require the ordered list of wires to change as follows.

$$
(r,m,A(m,\ell))\longrightarrow(r,A(r,m),F(\ell,m,r)).
$$

One move duplicates a wire in place or replaces two adjacent wires
by a veto ($x\land\neg y$ in either order) or a disjoint merge
($x\lor y$ when the inputs are never both one). The last variant
also allows adjacent XOR. There are no free inputs, permutations or
deletions. Every solution has even length since each move changes the
wire count by one.

Store each wire as an eight-bit truth table on the input triple.
Breadth-first search merges identical ordered lists since they admit
the same continuations. Skip a split if even merging at every remaining
step would leave more than three wires.

| Rule | Adjacent XOR | Last depth excluded | Minimum |
|---|---|---:|---:|
| 110 | No | 12 | 14 |
| 54 | No | 16 | 18 |
| 54 | Yes | 8 | 10 |

* At $r=m=1$ Rule 110 gives $\neg\ell$. This leaves eight choices of
  $A$ distinguishing the two values of $\ell$ at $m=1$.
* At $r=0$ Rule 54 gives $m\oplus\ell$. Both values of $m$ must
  allow that distinction. With bit index $2m+\ell$, the surviving
  masks are 5, 6, 9 and 10. Each yields 1,422,634 distinct states
  without XOR and 20,385 with XOR at the respective depth limits.

The first program checks the Rule 110 witness and lower bound. The
next two check the Rule 54 witnesses and lower bounds respectively.
[Physical layouts](../README.md#ordered-circuits) impose further
constraints. A veto needs its blocking pulse first and a merge must
deliver the same timing from either input.

```sh
python3 -B ../circuit.py
python3 -B ../circuit54.py
python3 -B ordered54.py
```

## One edit in rule 131

Fix [Péter Naszvadi's component and launch markers](../README.md#rule-131-on-a-cylinder)
and the sampling point and clock. Toggle one site, repeated every
128 columns in every lane. Try columns 0–127 before overlaying the
markers, or 4–131 to preserve the cap. Count the overlap once and
include deletions and edits masked by the markers.

Of $132\times64=8{,}448$ placements, 284 pass the reads at ticks 4
and 520 on the periodic input `001` in lane order. None also passes
`011`. The [simulator](one_edit.cpp) uses vertical periodicity and
shrinks the horizontal interval from both ends each tick, retaining
the full past of the samples. This excludes a single toggle only
for those two alignments with the stated hardware and readout.

The two-addition layout keeps a late pulse as a separate symbol
decoding to zero. The second command checks all 17 compatible triples
and their seams.

```sh
python3 -B one_edit.py
python3 -B two81.py
```

## Periodic Rule 54 columns

A directed cycle of compatible rows supplies a vertical period. Each word
is read from top to bottom. Lowercase letters denote a source bit or its
right neighbour, and capitals their complements. The [paired search](../../lean/Rule54/BlockSearch.md#planar-hosts)
uses four rows per vertex and tests the middle row on appending a
fifth. It yielded twelve classes.

For staggered codes a row label records all horizontal residues and
both phases. With one tick per step, two rows suffice per vertex and
a third tests the middle row. Position and time modulo two contributed
140 classes, and a restricted mask of period four contributed six.
Including intermediate truth tables in the two-tick spacer search
added 21. The spacer is restored at even physical times.

These searches fix a family of rows. For one column per source site, one
tick per step and dependence on position and time modulo two,
[column_codes.cpp](column_codes.cpp) admits every
function of the source triple and every vertical period, and finds exactly
258 classes. [check_column_search.py](check_column_search.py)
runs it together with the searches above and compares the union with the
296 classes of the census (about a minute).

```sh
out=$(mktemp -d)
c++ -std=c++17 -O3 period2.cpp -o "$out/period2"
"$out/period2" > "$out/period2.txt"
python3 -B period4.py
c++ -std=c++17 -O3 two_ticks.cpp -o "$out/two_ticks"
"$out/two_ticks" > "$out/spacers.txt"
python3 -B ../../lean/Rule54/check_codes.py
python3 -B ../../lean/Rule54/staggered.py
python3 -B band_cuts.py
```

The [window tests](../../lean/Rule54/check_codes.py) cover all 4,096 rules.
The [independent replay](../../lean/Rule54/staggered.py) removes overlaps
up to exchange and compares the [CSV](../staggered.csv) and Lean data
with the regenerated witnesses. Of the 129 column classes before this
search, eight have alternating uniform planes. Staggered codes add
nineteen such classes. Rules 131, 595 and 603 bring the total to 30.

The [cut test](band_cuts.py) checks that the two rows bordering
a cut are independent of the input, including at intermediate ticks.
It combines [32 band witnesses](../../lean/Rule54/finite_changes.py)
with eleven strip cases. For 2588 use the height-four columns of 2844,
since the checkerboard lacks the required cut. For 3266 five source
bits suffice to restore the neighbour-dependent row.

## Protected strips in 1283

Require two distinct pictures of width two to encode one step of
Rule 110 in two ticks, with zero drift and full restoration for every
initial exterior. Each row of the two pictures together takes four
bits. Put two exterior markers at each end. In each five-row window
test both middle outputs on every source triple and every assignment
of exterior bits in the two-step cone.

Breadth-first search retains the last four rows and whether the
pictures have differed so far. These determine all legal continuations.
After the first trailing marker only another marker is allowed.
The minimum height is **21**. The nine-row periodic code relies on a
prescribed continuation outside those rows.

```sh
python3 -B ../../lean/Rule54/strip_minimum.py
```

## One-bit columns

At time $t$ require colour $f_{t,y}((R^t u)(x))$ at $(x,y)$ for every
Rule 54 input row $u$. The function may vary with height and time.
Allow one tick per generation, zero drift and require a readable row
at tick four. The [four-tick cone test](../../lean/Rule54/BlockSearch.md#four-ticks)
leaves 2,080, 862, 111, 83 and 82 exchange classes at successive
depths. Only 1226 drops on the last step. Evaluating the weaker
[overlap condition](../../lean/Rule54/Cone.lean) in Lean gives the
same final list. All 82 survivors admit
[positive codes](../../lean/Rule54/Periodic.lean). Rule 766 belongs
to this list. Whether it also admits a finite-change construction
remains open, so the 82 known finite-change classes form a different list.
Larger windows, staggered columns, slower simulations or drift escape
the hypotheses.

```sh
python3 -B ../../lean/Rule54/cones.py
```

## Intermediate elementary rules

Among all 256 elementary hosts, only 54 and its exchange 147 admit
the fixed two-word codes in the [block search](../../lean/Rule54/BlockSearch.md#elementary-hosts).
For width $w$ and time $t$, changing one bit on a zero row forces
the extreme differences to move by $d-w$ and $d+w$. Hence the search
tests every displacement $|d|\le t-w$. For widths 1–10, 11–14 and
15–18 it tests every time from $w$ through $4w$, $2w$ and $w$
respectively. The case $t=w$ and $d=0$ is the supercell model of
[Hudcová and Mikolov](https://arxiv.org/abs/2108.00415).
See the [C++ replay commands](../../lean/Rule54/BlockSearch.md#reproduce)
for this search and the variant with changing codes.

## A separate clock

For the nineteen-site observer on the original Rule 54 orbit,
[the subset search](../../lean/Rule54/observer.py) minimises four
tests independently.

| Test | Window | Requirement | Minimum sites |
|---|---|---|---:|
| Front | First 18 bits | Exclude background, isolate the first subtractor among stationary words and exclude all after the two-step correction | 6 |
| Leading end | −3 to 1 | Force zero in both alignments and exclude background | 5 |
| Trailing end | −3 to 1 | Force zero in both alignments | 4 |
| Clock | One background period | Leave only time and position residues (0,0) and (2,2) modulo four | 3 |

Adding correct bits preserves each property, so it suffices to exclude
all subsets one smaller than the witness. A program bit brings the
total to 19. The [eight-site observer](../../lean/Rule54/ShortDetector.lean)
can use fewer sites because it tests the front and train ends jointly.

```sh
python3 -B ../../lean/Rule54/observer.py
```

## A candidate single probe

The grid census uses three probes. A possible reduction to one remains
**unproved**. For the original program, at time $4t$ inspect cell
$4kP-6$ with

$$
k=-D-413-jC,\quad P=2^{24},\quad D=20{,}829{,}431,\quad C=56{,}897{,}671.
$$

This is the twos bit of digit $kP-2$, clear in every free-flight digit.

* For $j\ge0$ the target is the first candidate of phase 98 after
  413 subtractors. The [local collision tests](one_probe.py) give a
  first hit at grouped tick 271 of the accepted return. Neither
  initial encounter nor the rejected return gives a hit.
* For $j<0$ the sampled slots are positive and may hold input records
  or receivers. All 11,240 transport cases pass without hits.
  Deliberately misplacing a failed-write normalisation gives a false
  positive. [Normaliser](../../lean/Rule54/Normaliser.lean) excludes
  that encounter above slot one.

[ProbeFacts](../../lean/Rule54/ProbeFacts.lean) checks the phase-98
candidate inputs and bit indexing. A proof still needs to track slot
identities through the orbit induction and certify the interiors of all
relevant collisions.

```sh
python3 -B one_probe.py
```
