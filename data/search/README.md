# How candidates were found

These optional searches reproduce the main steps behind the particle and
column constructions. The proof builds use the checked pictures and lookup
tables directly. Run the commands in this directory with a C++17 compiler
and Python 3.10 or later.

## Rule 252

The [layout](rule252/layout.py) specifies the two-input timing stations,
the paths connecting them and the three folded returns in each clock.
The gate uses the arrival times of two pulses to compute a veto and to
copy the result. [Paper II](../../papers/intrinsic/intrinsic.pdf) gives its timing table.
The [generator](rule252/generate.py) replays the eleven station cases,
reconstructs the final witnesses
and checks the two Lean data files and the [tile patterns](../tiles/252.json).

```sh
python3 -B rule252/generate.py --check
```

## Rule 461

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

## Rule 453

The local change from 461 to 453 turns off B2o. The seven-cell H
particle and three steering devices still work. The veto and the
splitter used in 461 leave debris. Some new splitters produced two H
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

## Periodic Rule 54 columns

See also the [census search notes](census.md) for the scope of the searches and the checks of the accepted witnesses.

```sh
out=$(mktemp -d)
c++ -std=c++17 -O3 period2.cpp -o "$out/period2"
"$out/period2" > "$out/period2.txt"
python3 -B period4.py
c++ -std=c++17 -O3 two_ticks.cpp -o "$out/two_ticks"
"$out/two_ticks" > "$out/spacers.txt"
python3 -B ../../lean/Rule54/staggered.py
```

A directed cycle of compatible rows supplies a vertical period. Each word
is read from top to bottom. Lowercase letters denote a source bit or its
right neighbour, and capitals their complements. The first search varies
position and time modulo two. The second allows a mask of period four.
For the paired search, the spacer is restored at even physical times.

The search results include exchanges and hosts already accounted for by
simpler codes. The [independent checker](../../lean/Rule54/staggered.py)
verifies the selected words and the choice of representatives in the
[CSV](../staggered.csv). It also regenerates the Lean data.
