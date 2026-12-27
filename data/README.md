# The patterns

This directory contains the patterns from [*Enumerating Universal Cellular Automata with Two States and Four Neighbours*](../paper/paper.pdf) in formats you can read or use in other programs. The Lean proofs contain their own copies of the patterns they use. In all grids `#` is a live cell and `.` a dead one. The first row is the top one.

| file | used in the paper for |
|---|---|
| [`tiles/tiles_3824.json`](tiles/tiles_3824.json) | Section 7, rules 3824, 3832, 3760 and 3768 |
| [`tiles/tiles_3792.json`](tiles/tiles_3792.json) | Section 7, rule 3792 |
| [`tiles/tiles_3800.json`](tiles/tiles_3800.json) | Section 7, rule 3800 |
| [`tiles/tiles_3736.json`](tiles/tiles_3736.json) | Section 7, rule 3736 |
| [`tiles/tiles_3728.json`](tiles/tiles_3728.json) | Section 7, rule 3728 |
| [`tiles/tiles_3312.json`](tiles/tiles_3312.json) | Section 7, rules 3312 and 3320 |
| [`rule110.json`](rule110.json) | Section 9, the 25 rules of Theorem D |
| [`not-proved/`](not-proved/) | Section 13, examples that no theorem depends on |

**`tiles/`.** `W` is the side of a tile in cells and `G` the number of steps. `tiles` has four entries, one for each orientation; the key `"10"` means odd column, even row. In each, `rest` gives the pattern of each of the two kinds (`pass`, `gate`) with both bits 0. `h` and `v` list the cells (row, column) that change when the bit shown along the row, or along the column, is 1.

Section 10 gives the Rule 54 column codes directly. See [the proof notes](../lean/Rule54/README.md#pattern-and-grid) for the same codes as text and their reading coordinates.

## Checking the patterns

Run `python3 data/check_patterns.py` from the repository root. The [checker](check_patterns.py) uses only the Python standard library and reads the Lean sources directly. It checks the rule lists in [Theorem A](../lean/TheoremA.lean) and [Theorem D](../lean/TheoremD.lean). For the [ten tile simulators](../lean/Universal/Tiles/) it checks the side, time, both resting pictures and both output masks in every orientation. For the [25 Rule 110 simulators](../lean/Universal/D/) it checks the dimensions, steps, shift, repeating block and both caps after the coordinate conversion below.

Lean numbers the least significant bit zero. In a block of width `W` the cell at row `y`, column `x` has index `(y+1)*(W+2)+x+1`, leaving a one-cell border. The checker reports the first differing coordinate in the Lean layout. The Lean proofs separately check the dynamics and seam histories.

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

## Other patterns

The examples in [`not-proved/`](not-proved/) were tested in simulation and are not proved in Lean.

- [`life-block.json`](not-proved/life-block.json) gives a block for Conway's Game of Life in rules 3824, 3832, 3760 and 3768, with 384 × 384 cells and 5,472 steps per generation. `grid` is the block of a dead cell. For a live cell set the six cells in `register` to `live_cell`.
- [`ring110_20_3832.rle`](not-proved/ring110_20_3832.rle) and [`rule3832.rule`](not-proved/rule3832.rule) give the pattern and rule file for running Rule 110 on a ring of 20 cells in rule 3832 with Golly.

## More on the open questions of Section 13

**Candidates for computational universality (question 3).** For these fifteen rules, up to exchange, we found a working set of single-use parts in our own tests, but did not assemble a complete circuit: 1412, 1492, 1508, 1664, 1728, 1800, 1832, 1864, 1896, 1956, 2020, 2500, 3224, 3288 and 3460.
