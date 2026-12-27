# The patterns

This directory contains the patterns from [*Lower Bounds for Universality in Two-State Isotropic Cellular Automata on the Square Grid*](../paper/paper.pdf) in formats you can read or use in other programs. The Lean proofs contain their own copies of the patterns they use. In all grids `#` is a live cell and `.` a dead one. The first row is the top one.

| file | used in the paper for |
|---|---|
| [`tiles/461.txt`](tiles/461.txt) | Section 7, Rule 461 on the alternating plane. [Interactive local replay](461.html) |
| [`staggered.csv`](staggered.csv) | Section 10, 146 alternating column witnesses and 21 paired witnesses |
| [`tiles/tiles_3824.json`](tiles/tiles_3824.json) | Section 7, rules 3824, 3832, 3760 and 3768 |
| [`tiles/tiles_3792.json`](tiles/tiles_3792.json) | Section 7, rule 3792 |
| [`tiles/tiles_3800.json`](tiles/tiles_3800.json) | Section 7, rule 3800 |
| [`tiles/tiles_3736.json`](tiles/tiles_3736.json) | Section 7, rule 3736 |
| [`tiles/tiles_3728.json`](tiles/tiles_3728.json) | Section 7, rule 3728 |
| [`tiles/tiles_3312.json`](tiles/tiles_3312.json) | Section 7, rules 3312 and 3320 |
| [`rule110.json`](rule110.json) | Section 9, the 25 rules of Theorem D |
| [`not-proved/`](not-proved/) | Section 13, examples that no theorem depends on |

**Rule 461.** The first line supplies half the tile width and the duration. Two lists follow, gate then pass. Each begins with a count of occupied sites at rest, followed by that many signed x,y pairs relative to the tile centre. The cells run from −88 through 87 on each axis. The rotation centre is the lattice point (0,0). [rule461.py](rule461.py) supplies the signals, marked readout coordinates and time-varying seam histories. Its standard output is [T461.lean](../lean/Universal/Tiles/T461.lean). The figure can be rebuilt with [draw461.py](draw461.py).

Open [461.html](461.html) locally to inspect the complete support at any tick. The replay assigns incoming particles to the receiving tile even while they are in a neighbouring square. The [independent plane checker](replay461.cpp) verifies that the radius-one update regions of different receivers are disjoint at each time, and checks the connectors, all eight pictures and all output cases. From the repository root run

```sh
c++ -std=c++17 -O3 data/replay461.cpp -o /tmp/replay461
/tmp/replay461 < data/tiles/461.txt
python3 -B lean/Rule54/staggered.py
```

The last command independently checks the [staggered witnesses](staggered.csv) and their Lean data. See [the search programs](search/README.md) for the procedures that produced the candidates.

**JSON tiles.** `W` is the side of a tile in cells and `G` the number of steps. `tiles` has four entries, one for each orientation; the key `"10"` means odd column, even row. In each, `rest` gives the pattern of each of the two kinds (`pass`, `gate`) with both bits 0. `h` and `v` list the cells (row, column) that change when the bit shown along the row, or along the column, is 1.

Use each orientation as supplied. Some are independent drawings. For example, in rule 3792 the clockwise rotation of the even-even pass differs from its next orientation at 234 cells. There are still only two logical kinds.

Section 10 gives the Rule 54 column codes directly. See [the proof notes](../lean/Rule54/README.md#pattern-and-grid) for the same codes as text and their reading coordinates.

## Checking the patterns

Run `python3 data/check_patterns.py` from the repository root. The [checker](check_patterns.py) uses only the Python standard library and reads the Lean sources directly. It checks the [shared lists](../lean/Universal/Catalogue.lean) used by Theorems A and D and the Rule 54 count. For the [eleven tile simulators](../lean/Universal/Tiles/) it checks the side, time, both resting pictures and both output masks in every orientation. For the [25 Rule 110 simulators](../lean/Universal/D/) it checks the dimensions, steps, shift, repeating block and both caps after the coordinate conversion below.

Lean numbers the least significant bit zero. In a block of width `W` the cell at row `y`, column `x` has index `(y+1)*(W+2)+x+1`, leaving a one-cell border. The checker reports the first differing coordinate in the Lean layout. The Lean proofs separately check the dynamics and seam histories.

Run [`python3 data/replay_tiles.py`](replay_tiles.py) from the repository root with Python 3.10 or newer. It reads the [crossing witnesses](../lean/Universal/CrossingData.lean) and [physical tile literals](../lean/Universal/Tiles/) and independently evolves the even-even crossing with old outputs and inputs both 11. The numbers of horizontal and vertical bits differing from rest at steps 0, 1, 20 and 21 are (1, 2), (10, 12), (10, 12) and (1, 2). It checks every exit and the final picture. It also replays 128 runs per rule, checks seam histories and reset, counts unused rule entries for both sets of starts, and prints the changes along the 3824 vertical seam. The seam coordinates are (row including frame, column within seam).

These programs reproduce the certificates from the supplied witnesses. The search history and seeds that produced the witnesses are not required for replay.

## Reading Rule 110 in `rule110.json`

Each of the 25 entries gives a repeating `block` and the end cap (`foot`) below the lowest block. For a 1 in the starting row, apply the triples (row, column, value) in `signal`, counting from the top left of the lowest block. Coordinates start at zero. Each generation takes `steps` ticks and moves `shift` blocks horizontally. If `probe` is `[r0, r1, c0, c1]`, the readout region covers rows `r0 ≤ r < r1` and columns `c0 ≤ c < c1`.

### Coordinates in Section 9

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

## More on the open questions of Section 13

**Candidates for computational universality (question 3).** For these fifteen rules, up to exchange, we found a working set of single-use parts in our own tests, but did not assemble a complete circuit: 1412, 1492, 1508, 1664, 1728, 1800, 1832, 1864, 1896, 1956, 2020, 2500, 3224, 3288 and 3460.

## Ordered circuits

Run `python3 -B data/circuit.py` and `python3 -B data/circuit54.py` from the repository root. The first checks a fourteen-operation path for Rule 110 and searches the ordered wire lists through depth twelve for every viable second message. Equal numbers of input and output wires force even length. The second checks an eighteen-operation Rule 54 path with XOR as the second message. The operations are adjacent veto in either direction, disjoint OR and duplication. Every wire must be used. These checks ignore delays and geometry. The Rule 54 path supplies no physical circuit or additional universality claim.
