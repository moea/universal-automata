# The patterns

The Lean files contain all patterns they need. These files hold the same patterns in a form that is easier to read and to run in other programs. In all grids `#` is a live cell and `.` a dead one; the first row is the top one.

| file | used in the paper for |
|---|---|
| `tiles/tiles_3824.json` | Section 7: rules 3824, 3832, 3760 and 3768 |
| `tiles/tiles_3792.json`, `tiles_3800.json`, `tiles_3736.json`, `tiles_3728.json` | Section 7: the rule in the name |
| `rule110.json` | Section 9: the 25 rules of Theorem D |
| `not-proved/` | Section 12: examples that no theorem depends on |

**`tiles/`.** `W` is the side of a tile in cells and `G` the number of steps. `tiles` has four entries, one for each orientation; the key `"10"` means odd column, even row. In each, `rest` gives the pattern of each kind (`bounce`, `mainOn`, `otherOn`, `gate`) with both bits 0. `h` and `v` list the cells (row, column) that change when the bit shown along the row, or along the column, is 1.

**`rule110.json`.** One entry for each rule: `block` is the repeating block, `foot` the end cap below the lowest block, `steps` the number of steps per generation. `signal` lists the cells (row, column, value) to set for a 1 in the first generation, with rows counted from the top of the lowest block. `shift` says how far the row moves sideways in each generation, and `probe` (first and last row, first and last column, ends excluded) where a generation can be read. The Lean files cut the same pattern 5 rows higher (10 rows for rule 3208), so there the block appears moved down by that many rows, and the lowest rows come in again at the top. The coordinates of Section 9 are those of the Lean files; for this file subtract 5 (or 10) from y.

**`not-proved/`.** These were tested in simulation and are not proved in Lean.
- `life-block.json`: a block for Conway's Game of Life in rules 3824, 3832, 3760 and 3768, with 384 x 384 cells and 5,472 steps per generation. `grid` is the block of a dead cell; for a live cell set the six cells in `register` to `live_cell`.
- `ring110_20_3832.rle` with `rule3832.rule`: Rule 110 on a ring of 20 cells in rule 3832, in the format of the program Golly.

## More on the open questions of Section 12

**Candidates for computational universality (question 3).** For these sixteen rules, up to exchange, we found a working set of single-use parts in our own tests, but did not assemble a complete circuit: 1412, 1492, 1508, 1664, 1728, 1800, 1832, 1864, 1896, 1956, 2020, 2500, 3224, 3288, 3312 and 3460. For 3312 a complete Rule 110 construction has been reported by others; see Section 11 of the paper.
