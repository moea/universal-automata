# The patterns

The [unrestricted circuit observers](search/unrestricted-circuits.md) use the same 26 initial layouts as the fixed-grid census. [The replay script](check_circuit_occurrence.py) checks alignments and generates the wire proofs.

The [intrinsic paper](../papers/intrinsic/intrinsic.pdf) uses the tiles below. The [fixed-grid paper](../papers/census/census.pdf) uses column codes, circuits and the stripe for 81. The [search notes](search/census.md) give the models and bounds. The Lean proofs contain their own copies of the patterns they use. In all grids `#` is a live cell and `.` a dead one. The first row is the top one.

| file | used in the paper for |
|---|---|
| [`tiles/252.json`](tiles/252.json) | Paper II, Section 7, Rule 252 on the four-phase background. [Device coordinates and clock routes](search/rule252/layout.py) · [Certificate generator](search/rule252/generate.py) |
| [`tiles/453.txt`](tiles/453.txt) | Paper II, Section 7, Rule 453 on the alternating plane. [Device coordinates and routes](search/layout453.py) · [Interactive local replay](461.html#453) |
| [`tiles/461.txt`](tiles/461.txt) | Paper II, Section 7, Rule 461 on the alternating plane. [Interactive local replay](461.html) |
| [`staggered.csv`](staggered.csv) | Theorem F, 146 alternating column witnesses and 21 paired witnesses |
| [`tiles/tiles_3824.json`](tiles/tiles_3824.json) | Paper II, Section 7, rules 3824, 3832, 3760 and 3768 |
| [`tiles/tiles_3792.json`](tiles/tiles_3792.json) | Paper II, Section 7, rule 3792 |
| [`tiles/tiles_3800.json`](tiles/tiles_3800.json) | Paper II, Section 7, rule 3800 |
| [`tiles/tiles_3736.json`](tiles/tiles_3736.json) | Paper II, Section 7, rule 3736 |
| [`tiles/tiles_3728.json`](tiles/tiles_3728.json) | Paper II, Section 7, rule 3728 |
| [`tiles/tiles_3312.json`](tiles/tiles_3312.json) | Paper II, Section 7, rules 3312 and 3320 |
| [`rule110.json`](rule110.json) | Theorem D, the original 25 Rule 110 towers |
| [`towers.json`](../lean/Rule54/Circuits/towers.json) | Theorem G, the Rule 54 blocks and caps for the same 25 hosts |
| [`stripe81.py`](stripe81.py) | The 26th host in D and G, with separate Rule 110 and Rule 54 stripes |
| [`stripe81-54.rle`](stripe81-54.rle) | [Eight-lane Rule 54 example in rule 81 for Golly](#rule-81-on-a-cylinder) |
| [`not-proved/`](not-proved/) | Experimental examples that no theorem depends on |

**Timed particles in Rule 252.** Each tile has side 640 and takes 1,860 ticks. One cell of the street automaton consists of four such tiles. In [252.json](tiles/252.json), `tiles` is keyed by column and row parity, so `"10"` means odd column and even row. Each orientation gives both `gate` and `pass` with their output bits set to zero. The two outgoing particles are present even for zero. Changing a bit moves the corresponding particle.

The phase-zero background has live cells exactly where both coordinates are even. The four entries of `background` give the repeating 2 × 2 squares at successive phases, with bit index `x % 2 + 2*(y % 2)`. The lists in `rest`, `h` and `v` give sites to toggle using the zero-based index `640*y + x`, starting at the top left. The three `mark` pairs give the (x, y) coordinates where the horizontal bit, vertical bit and gate flag can be read. This example recovers the even-even gate with output bits 10.

```python
import json
from pathlib import Path

tile = json.loads(Path("data/tiles/252.json").read_text())["tiles"]["00"]
changes = set(tile["rest"]["gate"]) ^ set(tile["h"])

def live(x, y):
    return (x % 2 == y % 2 == 0) ^ (640*y + x in changes)

assert [live(x, y) for x, y in tile["mark"]] == [True, False, True]
```

Use `tile["v"]` in the same way for a vertical one. To reproduce the data, run the [generator](search/rule252/generate.py) with Python 3.10 or newer from the repository root. It tests both outputs on all eleven pairs of arrival times in Paper II, checks the stations with absorbers, constructs the clocks, bends and stations, runs the four incoming pairs for each kind in the even-even orientation and derives the other orientations by rotation. It compares all three files byte for byte, including [the seam histories](../lean/Theorem252/Data.lean) and [the 32 intermediate pictures at tick 176](../lean/Theorem252/Cuts.lean).

```sh
python3 -B data/search/rule252/generate.py --check
```

To write copies to a separate directory, replace `--check` with `--output-dir DIR`.

**Particles in Rules 453 and 461.** These rules alternate between the empty and full backgrounds. Their files start with the half-width and duration. Two lists follow, gate then pass. Each starts with a count of occupied sites at rest, followed by that many signed x,y pairs. The origin (0,0) is the centre of rotation. Coordinates increase to the right and downwards.

| Rule | Side | Coordinates on each axis | Ticks | Gate sites | Pass sites | Lean data |
|---|---:|---|---:|---:|---:|---|
| 453 | 280 | −140 through 139 | 1,128 | 479 | 135 | [T453.lean](../lean/Universal/Tiles/T453.lean) |
| 461 | 176 | −88 through 87 | 868 | 440 | 132 | [T461.lean](../lean/Universal/Tiles/T461.lean) |

[rule461.py](rule461.py) supplies the signals, marked readout coordinates and time-varying seam histories. It writes the Lean data to standard output. Use `--rule 453` or `--rule 461`. With no arguments it still generates Rule 461. The [Rule 453 layout](search/layout453.py) rebuilds the two lists from the individual devices and their timed connections. Use [draw461.py](draw461.py) to rebuild the Rule 461 figure.

**Interactive replay.** Open [461.html](461.html) locally in a browser. The file works offline and starts on Rule 461. Use the rule buttons to switch, or append `#453` to the local URL to open [Rule 453](461.html#453) directly. Choose a tile and the west and north inputs. Play a round or drag the slider to inspect any tick. Switching rules keeps the chosen tile and inputs and resets the clock and zoom.

The [independent plane checker](replay461.cpp) assigns incoming particles to the receiving tile even while they are in a neighbouring square. It verifies that the radius-one update regions of different receivers are disjoint at each time, and checks the connectors, all eight pictures and all output cases. Run these checks from the repository root.

```sh
python3 -B data/search/layout453.py | cmp - data/tiles/453.txt
c++ -std=c++17 -O3 data/replay461.cpp -o /tmp/replay461
/tmp/replay461 453 < data/tiles/453.txt
/tmp/replay461 461 < data/tiles/461.txt
python3 -B lean/Rule54/staggered.py
```

The last command independently checks the [staggered witnesses](staggered.csv) and their Lean data. See [the search programs](search/README.md) for the procedures that produced the candidates.

**Wire tiles in `tiles_*.json`.** `W` is the side of a tile in cells and `G` the number of steps. `tiles` has four entries, one for each orientation; the key `"10"` means odd column, even row. In each, `rest` gives the pattern of each of the two kinds (`pass`, `gate`) with both bits 0. `h` and `v` list the cells (row, column) that change when the bit shown along the row, or along the column, is 1.

Use each orientation as supplied. Some are independent drawings. For example, in rule 3792 the clockwise rotation of the even-even pass differs from its next orientation at 234 cells. There are still only two logical kinds.

Paper III gives the Rule 54 column codes directly. See [the proof notes](../lean/Rule54/README.md#pattern-and-grid) for the same codes as text and their reading coordinates.

## Checking the patterns

Run `python3 -B data/check_patterns.py` from the repository root. The [checker](check_patterns.py) uses only the Python standard library and reads the Lean sources directly. It checks the ten wire rules and the 26 Rule 110 hosts against the [shared lists](../lean/Universal/Catalogue.lean) and regenerates the two alternating-background particle certificates. It also compares both layouts embedded in the browser replay with their text files. For the [twelve tile simulators](../lean/Universal/Tiles/) and [Rule 252](../lean/Theorem252/) it checks the side, time, both resting pictures and both output masks in every orientation. For the [25 Rule 110 towers](../lean/Universal/D/) it checks the dimensions, steps, shift, repeating block and both caps after the coordinate conversion below. For rule 81 it compares the component and both sets of extra sites with [Finite.lean](../lean/Universal/Stripe81/Finite.lean) and [TwoFinite.lean](../lean/Universal/Stripe81/TwoFinite.lean) and decodes the supplied Rule 54 RLE. The checker also runs the [Rule 252 generator](search/rule252/generate.py) above.

Lean numbers the least significant bit zero. In a block of width `W` the cell at row `y`, column `x` has index `(y+1)*(W+2)+x+1`, leaving a one-cell border. The checker reports the first differing coordinate in the Lean layout. The Lean proofs separately check the dynamics and seam histories.

Run [`python3 data/replay_tiles.py`](replay_tiles.py) from the repository root with Python 3.10 or newer. It reads the [crossing witnesses](../lean/Universal/CrossingData.lean), [physical tile literals](../lean/Universal/Tiles/) and [Rule 252 data](../lean/Theorem252/Data.lean) and independently evolves the even-even crossing with old outputs and inputs both 11. The numbers of horizontal and vertical bits differing from rest at steps 0, 1, 20 and 21 are (1, 2), (10, 12), (10, 12) and (1, 2). It checks every exit and the final picture. It also replays 128 runs per rule, checks seam histories and reset, counts unused rule entries for both sets of starts, and prints the changes along the 3824 vertical seam. The seam coordinates are (row including frame, column within seam).

Run [the scalar street checker](replay_rotations.py) with `python3 -B data/replay_rotations.py`. It checks all 832 runs for the 52 supplied triples, then repeats with four rotations of each of the 13 even-even triples. Lean uses the supplied triples. For the shorter argument in Lemma 2, run `python3 -B data/replay_rotations.py --generators-only`. This replays the 208 even-even cases, uses rotation for the other orientations and checks the north exit of the rotated storage fork. The other 39 supplied triples can be omitted in this mode.

To regenerate the two selective veto witnesses with the bundled CaDiCaL, run these commands from the repository root.

```sh
(cd lean && python3 -B ../data/synthesize.py vetoA)
(cd lean && python3 -B ../data/synthesize.py vetoB)
```

[The binary reconstruction test](binary_radius.py) checks the restricted lower bound in Paper II, Appendix A. [The finite examples](last_examples.py) check one simulated generation each on a 20-cell Rule 110 ring and a 4 × 4 Life torus. Run each with Python 3.10 or newer, without `-O`. These checks concern the listed examples only.

These programs reproduce the certificates from the supplied witnesses. The search history and seeds that produced the witnesses are not required for replay.

## Rule 81 on a cylinder

[Download the Rule 54 example](stripe81-54.rle) and open it in Golly with [QuickLife](https://golly.sourceforge.io/Help/Algorithms/QuickLife.html). Keep the rule string `B03/S0V:T0,512`. This is planar rule 81 on a [cylinder](https://golly.sourceforge.io/Help/bounded.html) of height 512, unbounded horizontally. Each of the eight lanes is 64 cells high. The input `00010111` contains every three-bit neighbourhood once when read cyclically.

The original Rule 110 component and launch pattern are due to [Péter Naszvadi, 11 April 2021](https://conwaylife.com/forums/viewtopic.php?p=128058#p128058). The downloadable Rule 54 example adds three live cells at (30,22), (49,20) and (40,32) inside every 128 × 64 component. The smaller Rule 54 layout omits (40,32). All three layouts use the same input convention. At the left end of lane `i`, put a 2 × 3 rectangle at columns 0 and 1, rows `64i+2` through `64i+4`. Add the cell at `(2,64i+3)` for a one.

Measure from the top left of the initial bounding box, with X increasing rightwards and Y downwards. At tick `516k+4` read column `128k+4` at rows `64i+3`, in order from top to bottom. Lane `i` represents elementary cell `−i`. For the downloadable pattern the first seven readings are

| Generation k | Tick | X | Rule 54 bits |
|---:|---:|---:|---|
| 0 | 4 | 4 | `00010111` |
| 1 | 520 | 132 | `10111000` |
| 2 | 1,036 | 260 | `11000101` |
| 3 | 1,552 | 388 | `00101110` |
| 4 | 2,068 | 516 | `01110001` |
| 5 | 2,584 | 644 | `10001011` |
| 6 | 3,100 | 772 | `01011100` |

The example repeats the component 31 times to the right. Its first omitted column is at X = 3,968. The last reading can depend only on columns through 772 + 3,100 = 3,872. The [Lean construction](../lean/Universal/Stripe81/) repeats the hardware indefinitely and handles arbitrary starting rows.

Run these commands from the repository root to replay all three layouts and export either Rule 54 example. Both use the same Golly settings.

```sh
python3 -B data/stripe81.py --export-two /tmp/stripe81-54-two.rle
python3 -B data/stripe81.py --export /tmp/stripe81-54.rle --check-only
cmp data/stripe81-54.rle /tmp/stripe81-54.rle
```

At tick 521 the smaller layout has a dead cell at (131,451) where the binary seam requires a live cell. A pulse arrives four ticks late and still represents zero. The [local certificate](../lean/Universal/Stripe81/TwoFinite.lean) tracks prompt, late and absent pulses. The [assembly proof](../lean/Universal/Stripe81/Two.lean) establishes the same readout for all rows and times. The [finite checks](search/census.md) include a restricted lower bound on the number of edits.

The script also reconstructs the original six-lane Rule 110 cylinder. Pass Naszvadi's RLE file as a positional argument to compare it cell by cell. The first even-time signal at X = 128 arrives at tick 512. The next two arrive at ticks 1,028 and 1,544. Successive generations take **516 ticks**. At tick 1,024 both X = 256 and X = 258 still give `000000`, while generation two requires `111000`.

**Counting the hosts.** Rule 81 and its exchange 1887 give one additional class alongside the 25 JSON towers. The Rule 54 total is 13 intrinsic classes + 296 direct codes + 26 circuit classes = **335 classes (650 numbered rules)**. With Cook's theorem, 1121 and 1949 give **336 classes (652 rules)**.

## Reading Rule 110 in `rule110.json`

Each of the 25 entries gives a repeating `block` and the end cap (`foot`) below the lowest block. For a 1 in the starting row, apply the triples (row, column, value) in `signal`, counting from the top left of the lowest block. Coordinates start at zero. Each generation takes `steps` ticks and moves `shift` blocks horizontally. If `probe` is `[r0, r1, c0, c1]`, the readout region covers rows `r0 ≤ r < r1` and columns `c0 ≤ c < c1`.

### Coordinates for Theorem D

The JSON block starts 5 rows below the cut used in Lean and the paper, or 10 rows below for rule 3208. To use the readout formula with the JSON origin, leave `x` and the time unchanged and subtract that offset from `y`.

| Rule | Readout row for generation `k` in the JSON layout |
|---|---|
| 3208 | `H - 1 - H*k - 10` |
| All others | `H - 1 - H*k - 5` |

For example, in rule 3744 the paper reads cell 0 at `(x, y) = (8, 791)` at step 199 and `(-172, -1)` at step 1,501. In the JSON layout these positions are `(8, 786)` and `(-172, -6)`.

To recover the Lean blocks instead, move the last 5 rows of `block` (10 for 3208) to the top of the repeating block. Prepend a copy of those rows to `foot` as well. With this cut, use the paper's coordinates directly.

### Seam histories for rule 452

The JSON specifies a start. A Lean certificate also records what crosses each block boundary over time. Here is how to reconstruct those data for [rule 452](../lean/Universal/D/R452.lean) from the pictures. Use the Lean cut described above. Each block is 190 cells wide and 874 high.

1. Arrange copies above the caps and run rule 452. Record the middle block for each of the eight choices of input bits at block offsets 0, 1 and 2. For trial runs, repeat each triple horizontally and extend the blocks upwards far enough to cover the light cone of the observations. The local checks below establish independence from the rest of the row.
2. At each tick record both columns straddling the left edge of the block (`V`) and of the cap (`C`). At local row `y`, pack those two bits at indices `192*(y+1)` and `192*(y+1)+1`, left first. Record the last row of the block and first row of the cap as `D`, at indices `x+1` and `192+x+1` for each column `x`. Leave unused bits zero. In [Blocks.lean](../lean/Universal/Blocks.lean), `Shape.seamsOk` compares this packing with both sides of each edge.
3. Keep one copy of each distinct history. A constant value is `Film.still`. Split at each change using `Film.cut t before after`, whose second branch starts at tick `t`. For 452 the cap always gives `c0`. The lower seam is `d0` or `d1` according to bit 0. The left seam is `v0` if bit 0 is zero, otherwise `v1` or `v2` according to bit 1. These are the three decision trees in `tower`.
4. Record the upper seam starting at tick 1,474, the start of the next generation. Match this history to a lower seam of the next block to obtain its symbol `N`. Here the shift is −1, so evaluate Rule 110 on bits 2, 1 and 0 in that order. The result selects `d0` or `d1`. If two signals representing one give different histories, assign distinct nonzero symbols and repeat the comparison for the new inputs until the set closes. For example, [rule 3208](../lean/Universal/D/R3208.lean) uses 1 in the first row and 2 and 3 for the two later forms of one.
5. Check each block and cap with [Climb.lean](../lean/Universal/Climb.lean). The right seam is the next block’s left seam. The top seam uses the next generation’s lower history at time `max(0,t−1474)`. At tick 199 the lower seam must show the input in column 9. By tick 1,481 all seams must have settled, and two more steps must restore the whole picture. A mismatch rejects the proposed histories even if a particular trial run looked correct.

## Other patterns

The examples in [`not-proved/`](not-proved/) were tested in simulation and are not proved in Lean.

- [`life-block.json`](not-proved/life-block.json) gives a block for Conway's Game of Life in rules 3824, 3832, 3760 and 3768, with 384 × 384 cells and 5,472 steps per generation. `grid` is the block of a dead cell. For a live cell set the six cells in `register` to `live_cell`.
- [`ring110_20_3832.rle`](not-proved/ring110_20_3832.rle) and [`rule3832.rule`](not-proved/rule3832.rule) give the pattern and rule file for running Rule 110 on a ring of 20 cells in rule 3832 with Golly.

## Candidates for computational universality

For these fifteen rules, up to exchange, we found a working set of single-use parts in our own tests, but did not assemble a complete circuit: 1412, 1492, 1508, 1664, 1728, 1800, 1832, 1864, 1896, 1956, 2020, 2500, 3224, 3288 and 3460.

## Ordered circuits

Run `python3 -B data/circuit.py` and `python3 -B data/circuit54.py` from the repository root. The first checks a fourteen-operation path for Rule 110 and searches the ordered wire lists through depth twelve for every viable second message. Equal numbers of input and output wires force even length. The second checks two Rule 54 paths with XOR as the second message. The eighteen-operation path uses adjacent veto in either direction, disjoint OR and duplication. The ten-operation path also allows adjacent XOR. Every wire must be used. Run `python3 -B data/search/ordered54.py` for the matching lower bounds on gate count. These checks ignore delays and geometry. Of the 25 JSON towers in Theorem G, seventeen use that path. In the other eight a timed XOR junction allows a shorter circuit. The [generator](../lean/Rule54/Circuits/generate.py) expands the selected pictures and [computes seam histories](../lean/Rule54/Circuits/films.cpp). The [Lean proof](../lean/Rule54/Climb54.lean) checks the resulting physical layouts on all eight triples and assembles the full evolution. Rule 81 uses the separate stripe above.
