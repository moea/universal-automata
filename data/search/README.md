# How candidates were found

These optional searches reproduce the main steps behind the particle and
column constructions. The proof builds use the checked pictures and lookup
tables directly. Run the commands in this directory with a C++17 compiler
and Python 3.10 or later.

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

## Periodic Rule 54 columns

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
