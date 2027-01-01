# The patterns

Rule numbers in this guide follow [Wolfram](../papers/README.md#reading-a-rule-number). File names, table keys and command arguments use Lean identifiers. For example, rule 603 has the layout `tiles/461.txt`, and `python3 -B papers/wolfram.py 603` returns `461`.

The [unrestricted circuit observers](search/unrestricted-circuits.md) use the same 26 initial layouts as the fixed-grid census. [The replay script](check_circuit_occurrence.py) checks alignments and generates the wire proofs.

The [intrinsic paper](../papers/intrinsic/intrinsic.pdf) uses the tiles below. The [census paper](../papers/census/census.pdf) uses column codes, circuits and the stripe for 131. The [search notes](search/README.md) give the models and bounds. The Lean proofs contain their own copies of the patterns they use. In all grids `#` is a live cell and `.` a dead one. The first row is the top one.

| file | used in the paper for |
|---|---|
| [`tiles/252.json`](tiles/252.json) | Intrinsic supplement §D.3, Rule 474 on the four-phase background. [Device coordinates and clock routes](search/rule252/layout.py) · [Certificate generator](search/rule252/generate.py) |
| [`tiles/453.txt`](tiles/453.txt) | Intrinsic supplement §D.2, Rule 595 on the alternating plane. [Device coordinates and routes](search/layout453.py) · [Interactive local replay](461.html#595) |
| [`tiles/461.txt`](tiles/461.txt) | Intrinsic supplement §D.2, Rule 603 on the alternating plane. [Interactive local replay](461.html) |
| [`staggered.csv`](staggered.csv) | [Census Theorem 3.3](../papers/census/census.pdf#page=8), 146 alternating column witnesses and 21 paired witnesses |
| [`tiles/tiles_3824.json`](tiles/tiles_3824.json) | Intrinsic supplement §D.1, rules 3506, 3514, 3504 and 3512 |
| [`tiles/tiles_3792.json`](tiles/tiles_3792.json) | Intrinsic supplement §D.1, rule 3250 |
| [`tiles/tiles_3800.json`](tiles/tiles_3800.json) | Intrinsic supplement §D.1, rule 3258 |
| [`tiles/tiles_3736.json`](tiles/tiles_3736.json) | Intrinsic supplement §D.1, rule 3256 |
| [`tiles/tiles_3728.json`](tiles/tiles_3728.json) | Intrinsic supplement §D.1, rule 3248 |
| [`tiles/tiles_3312.json`](tiles/tiles_3312.json) | Intrinsic supplement §D.1, rules 3474 and 3482 |
| [`rule110.json`](rule110.json) | [Rule 110 note, Theorem 1](../papers/census/rule110.pdf#page=3), the original 25 Rule 110 towers |
| [`towers.json`](../lean/Rule54/Circuits/towers.json) | [Census Theorem 4.7](../papers/census/census.pdf#page=14), the Rule 54 blocks and caps for the same 25 hosts |
| [`stripe81.py`](stripe81.py) | The 26th host in both circuit constructions, with separate Rule 54 and Rule 110 stripes |
| [`stripe81-54.rle`](stripe81-54.rle) | [Eight-lane Rule 54 example in rule 131 for Golly](#rule-131-on-a-cylinder) |
| [`not-proved/`](not-proved/) | Experimental examples that no theorem depends on |

**Timed particles in Rule 474.** Each tile has side 640 and takes 1,860 ticks. One cell of the street automaton consists of four such tiles. In [252.json](tiles/252.json), `tiles` is keyed by column and row parity, so `"10"` means odd column and even row. Each orientation gives both `gate` and `pass` with their output bits set to zero. The two outgoing particles are present even for zero. Changing a bit moves the corresponding particle.

To reconstruct the [timing calculation](../papers/intrinsic/optimisations.pdf#page=18) in §D.3, list each path's arrival times for inputs `00, 01, 10, 11`. Subtract the first component to remove common delays. When combining two paths, restore their relative delay and check each pair against the tested station cases. For the folded returns count two ticks per diagonal unit and 24 extra per turn. The [layout](search/rule252/layout.py) lists every turn.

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

Use `tile["v"]` in the same way for a vertical one. To reproduce the data, run the [generator](search/rule252/generate.py) with Python 3.10 or newer from the repository root. It tests both outputs on all eleven pairs of arrival times in §D.3, checks the stations with absorbers, constructs the clocks, bends and stations, runs the four incoming pairs for each kind in the even-even orientation and derives the other orientations by rotation. It compares all three files byte for byte, including [the seam histories](../lean/Theorem252/Data.lean) and [the 32 intermediate pictures at tick 176](../lean/Theorem252/Cuts.lean).

```sh
python3 -B data/search/rule252/generate.py --check
```

To write copies to a separate directory, replace `--check` with `--output-dir DIR`.

**Particles in Rules 595 and 603.** These rules alternate between the empty and full backgrounds. Their files start with the half-width and duration. Two lists follow, gate then pass. Each starts with a count of occupied sites at rest, followed by that many signed x,y pairs. The origin (0,0) is the centre of rotation. Coordinates increase to the right and downwards.

| Rule | Side | Coordinates on each axis | Ticks | Gate sites | Pass sites | Lean data |
|---|---:|---|---:|---:|---:|---|
| 595 | 280 | −140 through 139 | 1,128 | 479 | 135 | [T453.lean](../lean/Universal/Tiles/T453.lean) |
| 603 | 176 | −88 through 87 | 868 | 440 | 132 | [T461.lean](../lean/Universal/Tiles/T461.lean) |

On the even-even tile let `p = 72` for 603 and `p = 124` for 595. Add `E` to the resting sites for an east output of one and `S` for a south output of one.

```python
p = 72  # Rule 603. Set p = 124 for Rule 595.
H = {(0,1), (1,0), (1,2), (2,1), (2,3), (3,2), (3,4)}
E = {(p+x, 16-y) for x, y in H}
S = {(-16+x, p+y) for x, y in H}
```

For column and row parities `00, 01, 11, 10` rotate the signals and resting sites by 0, 1, 2, 3 clockwise quarter turns respectively about (0,0). Each turn sends `(x,y)` to `(-y,x)` and swaps horizontal and vertical roles.

[rule461.py](rule461.py) supplies the signals, marked readout coordinates and time-varying seam histories. It writes the Lean data to standard output. Use `--rule 453` for rule 595 or `--rule 461` for rule 603. The default is rule 603. The [Rule 595 layout](search/layout453.py) rebuilds the two lists from the individual devices and their timed connections. Use [draw461.py](draw461.py) to rebuild the Rule 603 figure.

**Interactive replay.** Open [461.html](461.html) locally in a browser. The file works offline and starts on Rule 603. Use the rule buttons to switch, or append `#595` to the local URL to open [Rule 595](461.html#595) directly. Choose a tile and the west and north inputs. Play a round or drag the slider to inspect any tick. Switching rules keeps the chosen tile and inputs and resets the clock and zoom.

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

**Seam histories in `seams.json`.** The file is keyed by rule number, in Wolfram's numbering as in the paper, and gives `W`, `G` and the identifier used in Lean. `vertical` and `horizontal` have one entry for each pair of parities. The vertical seam `"10"` lies at the left edge of a tile in an odd column and an even row, and the horizontal seam `"10"` at its top edge. A seam consists of two lines of `W+2` cells. A cell is written as `[position, side]`. The side is 0 for the line outside the tile and 1 for its first line, and position 1 is the first cell of the tile. Each entry has a list `pictures` of the cells that are live at rest and a list of changes for each bit, `"0"` and `"1"`. At step `t` the seam is `pictures[t % len(pictures)]` with the cells listed under `t` changed. Steps without changes are omitted. The bit is the one that crosses the seam in this round.

[export_seams.py](export_seams.py) writes this file from the Lean data, and `python3 -B data/export_seams.py --check` compares the two. [replay_plain.py](replay_plain.py) checks all 1,280 runs of the ten rules with wires from `tiles_*.json` and `seams.json` alone. It needs NumPy and takes a few seconds.

Use each orientation as supplied. Some are independent drawings. For example, in rule 3250 the clockwise rotation of the even-even pass differs from its next orientation at 234 cells. There are still only two logical kinds.

In 3250 and 3258 the gates agree but the passes differ at 55 cells and use opposite settings of B2o. Both depend on S0 in the turns, splitters and gates. In 3256 there are no isolated cells at rest, but B2o supplies births as a signal passes. A random search for 3248 found two signals that destroy one another in a turn. SAT supplied the second approach.

**Rule 3474 and earlier circuitry.** The [96 × 96 tile pictures](tiles/tiles_3312.json) were found by SAT, as recorded in [the generated certificate](../lean/Universal/Tiles/T3312.lean#L2). The earlier B34/S0134V devices are relevant precedents. The following source notes preserve the attributions visible in the forum index on 30 December 2026.

- [Layz Boi, 11 February 2025, 11:32 pm](https://conwaylife.com/forums/viewtopic.php?t=2597&start=125#:~:text=Wire%20pieces%20for%20B34%2FS0134V) lists “ANOT gate rt:27” and wire delays. [Naszvadi’s post of 27 December 2025](https://conwaylife.com/forums/viewtopic.php?t=2597&start=125#p223249) concerns a Rule 110 unit cell.
- [Naszvadi, 25 January 2026, 12:09 pm](https://conwaylife.com/forums/viewtopic.php?t=3180&start=450#:~:text=I%20just%20constructed%20a%20P32n%20crossover) credits Layz Boi with components including splitters and describes his P32n crossover. Naszvadi confirmed in personal communication that the December 2025 unit cell for 3474 already included this crossover. The replay below checks our tile masks.

The census gives the Rule 54 column codes directly. See [the proof notes](../lean/Rule54/README.md#pattern-and-grid) for the same codes as text and their reading coordinates.

## Checking the patterns

Run `python3 -B data/check_patterns.py` from the repository root. The [checker](check_patterns.py) uses only the Python standard library and reads the Lean sources directly. It checks the ten wire rules and the 26 Rule 110 hosts against the [shared lists](../lean/Universal/Catalogue.lean) and regenerates the two alternating-background particle certificates. It also compares both layouts embedded in the browser replay with their text files. For the [twelve tile simulators](../lean/Universal/Tiles/) and [Rule 474](../lean/Theorem252/) it checks the side, time, both resting pictures and both output masks in every orientation. For the [25 Rule 110 towers](../lean/Universal/D/) it checks the dimensions, steps, shift, repeating block and both caps after the coordinate conversion below. For rule 131 it compares the component and both sets of extra sites with [Finite.lean](../lean/Universal/Stripe81/Finite.lean) and [TwoFinite.lean](../lean/Universal/Stripe81/TwoFinite.lean) and decodes the supplied Rule 54 RLE. The checker also runs the [Rule 474 generator](search/rule252/generate.py) above.

Lean numbers the least significant bit zero. In a block of width `W` the cell at row `y`, column `x` has index `(y+1)*(W+2)+x+1`, leaving a one-cell border. The checker reports the first differing coordinate in the Lean layout. The Lean proofs separately check the dynamics and seam histories.

### Replaying a crossing

The even-even crossing in §6 of [Intrinsic Universality](../papers/intrinsic/intrinsic.pdf) uses these [three masks](../lean/Universal/CrossingData.lean). Read bit zero at the right. At column `x`, row `y` the bit number is `13*y+x`. A set bit of `K` marks a gate. `H0` and `V0` are the horizontal and vertical masks with outputs 00.

```text
K  = 1fbe367e35da22d9782e56cfadb82fdaef55fffff9f
H0 = 0000103023882013e02000082f00260ac1ff8000000
V0 = 0000103021882415606101082d41760bd1558000000
```

Take old outputs 11 and send in 11 on the first step. Toggle bit 90 of `H0` and bits 90 and 162 of `V0` to get `H,V`. The gate at the east exit copies its bit to both masks. Even rows run east and odd rows west. Even columns run south and odd columns north.

```text
save (H,V)
for t = 0,...,20
    for i = 0,...,12
        e = 12 if i is even, else 0
        assert H[e,i] = V[i,e] = (t = 0 and i = 6)
    for each (x,y) in the square
        read h from the preceding column of H and v from the preceding row of V
        for a missing input use (t = 0 and street index = 6)
        (a,b) = (h,v) if x+y is even, else (v,h)
        g = a and not b
        (u,w) = (g,g) if K[x,y] is set, else (0,b)
        write (u,w) if x+y is even, else (w,u), to the next H,V at (x,y)
    replace both masks simultaneously
assert (H,V) = saved pair
```

Run [`python3 -B data/replay_tiles.py`](replay_tiles.py) from the repository root with Python 3.10 or newer and assertions enabled. The changed bit counts relative to `H0,V0` at steps 0, 1, 20 and 21 are (1, 2), (10, 12), (10, 12) and (1, 2). The script checks every exit and the final picture. It also reads the [physical tile literals](../lean/Universal/Tiles/) and [Rule 474 data](../lean/Theorem252/Data.lean), replays 128 runs per rule, checks seam histories and reset, compares unused rule entries with the [64-run test in §B.2 of the intrinsic supplement](../papers/intrinsic/optimisations.pdf#page=7) and prints the changes along the 3506 vertical seam. The seam coordinates are (row including frame, column within seam).

For the [worked 3506 gate](../papers/intrinsic/optimisations.pdf#page=14), the replay also checks the stride of 71, the change at bit 1846 at step 2, both output masks and the complete interior at step 87. With old outputs 00 and inputs 10, the changed bits relative to the resting gate are 3119, 3191, 4729 and 4801.

Run [the scalar street checker](replay_rotations.py) with `python3 -B data/replay_rotations.py`. It checks all 832 runs for the 52 supplied triples, then repeats with four rotations of each of the 13 even-even triples. A clockwise turn sends `(x,y)` to `(12-y,x)` and column and row parities `(i,j)` to `(j,1-i)`. The two families differ at 33 triples. Lean uses the supplied triples. With `--generators-only` the checker replays just the 208 even-even cases and checks the north exit of the rotated storage fork.

### Replaying the balanced layout

Run [`python3 -B data/replay_balanced.py`](replay_balanced.py) to check one full round of the balanced lookup on a three-by-three torus of blocks. The replay builds the gates from the coordinates in the article and checks both outputs everywhere against a fresh encoding of the updated plane. It tests one rule per alphabet, covering all 32 binary and 243 ternary central crosses. Add `--remainder` to check 1,331 selected eleven-state crosses, including both possible remainders and the partially used final quotient. Add `--every-step` to compare every bit at every step, for two and three states, with the list in Appendix F of the intrinsic supplement. The proof for arbitrary rules and planes is in [BalancedPlane.lean](../lean/Universal/BalancedPlane.lean).

### Regenerating the veto witnesses

To regenerate the two selective veto witnesses with the bundled CaDiCaL, run these commands from the repository root.

```sh
(cd lean && python3 -B ../data/synthesize.py vetoA)
(cd lean && python3 -B ../data/synthesize.py vetoB)
```

### Register bounds and finite examples

Run [`python3 -B data/binary_radius.py`](binary_radius.py) for the nonlinear lower bound in [§A.1 of the intrinsic supplement](../papers/intrinsic/optimisations.pdf). The check leaves 14 of 110,155 normalised colourings after the ring tests and finds a collision in all 4,704 remaining cases. The 42-state lower bound assumes disjoint alphabets of full binary tuples and recovery of the whole radius-three diamond. The [37-state construction](../lean/Universal/Radius37.lean) shares states between phases.

Run [`python3 -B data/last_examples.py`](last_examples.py) to compare the entire next picture after one simulated generation on each of two tori. Use Python 3.10 or newer without `-O`.

* The [20-cell Rule 110 ring](not-proved/ring110_20_3832.rle) in 3506 and 3514 uses seven gates and three clocks per 471 × 416 block and takes 960 steps. Alternate blocks are reflected vertically, so this example falls outside the article's definition of a block code.
* The [Life block](not-proved/life-block.json) uses 384 × 384 cells and 5,472 steps in 3506, 3514, 3504 and 3512. The register pairs are in row, column order. The test uses a 4 × 4 torus.

These programs reproduce the certificates from the supplied witnesses. The search history and seeds that produced the witnesses are not required for replay.

## Rule 131 on a cylinder

[Download the Rule 54 example](stripe81-54.rle) and open it in Golly with [QuickLife](https://golly.sourceforge.io/Help/Algorithms/QuickLife.html). Keep the rule string `B03/S0V:T0,512`. This is planar rule 131 on a [cylinder](https://golly.sourceforge.io/Help/bounded.html) of height 512, unbounded horizontally. Each of the eight lanes is 64 cells high. The input `00010111` contains every three-bit neighbourhood once when read cyclically.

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

At tick 521 the smaller layout has a dead cell at (131,451) where the binary seam requires a live cell. A pulse arrives four ticks late and still represents zero. The [local certificate](../lean/Universal/Stripe81/TwoFinite.lean) tracks prompt, late and absent pulses. The [assembly proof](../lean/Universal/Stripe81/Two.lean) establishes the same readout for all rows and times. The [finite checks](search/README.md#one-edit-in-rule-131) include a restricted lower bound on the number of edits.

The script also reconstructs the original six-lane Rule 110 cylinder. Pass Naszvadi's RLE file as a positional argument to compare it cell by cell. The first even-time signal at X = 128 arrives at tick 512. The next two arrive at ticks 1,028 and 1,544. Successive generations take **516 ticks**. At tick 1,024 both X = 256 and X = 258 still give `000000`, while generation two requires `111000`.

**Counting the hosts.** Rule 131 and its exchange 1775 give one additional class alongside the 25 JSON towers. The Rule 54 total is 13 intrinsic classes + 296 direct codes + 26 circuit classes = **335 classes (650 numbered rules)**. With Cook's theorem, 1283 and 1785 give **336 classes (652 rules)**.

## Reading Rule 110 in `rule110.json`

Each of the 25 entries gives a repeating `block` and the end cap (`foot`) below the lowest block. For a 1 in the starting row, apply the triples (row, column, value) in `signal`, counting from the top left of the lowest block. Coordinates start at zero. Each generation takes `steps` ticks and moves `shift` blocks horizontally. If `probe` is `[r0, r1, c0, c1]`, the readout region covers rows `r0 ≤ r < r1` and columns `c0 ≤ c < c1`.

<a id="coordinates-for-theorem-d"></a>

### Rule 110 readout coordinates

[Table 1 of the Rule 110 note](../papers/census/rule110.pdf#page=3) gives the readout parameters for all 26 host classes. The [worked example](../papers/census/rule110.pdf#page=4) follows one block in rule 594.

The JSON block starts 5 rows below the cut used in Lean and the paper, or 10 rows below for rule 3096. To use the readout formula with the JSON origin, leave `x` and the time unchanged and subtract that offset from `y`.

| Rule | Readout row for generation `k` in the JSON layout |
|---|---|
| 3096 | `H - 1 - H*k - 10` |
| All others | `H - 1 - H*k - 5` |

For example, in rule 3376 the paper reads cell 0 at `(x, y) = (8, 791)` at step 199 and `(-172, -1)` at step 1,501. In the JSON layout these positions are `(8, 786)` and `(-172, -6)`.

To recover the Lean blocks instead, move the last 5 rows of `block` (10 for 3096) to the top of the repeating block. Prepend a copy of those rows to `foot` as well. With this cut, use the paper's coordinates directly.

### Seam histories for rule 594

The JSON specifies a start. A Lean certificate also records what crosses each block boundary over time. Here is how to reconstruct those data for [rule 594](../lean/Universal/D/R452.lean) from the pictures. Use the Lean cut described above. Each block is 190 cells wide and 874 high.

1. Arrange copies above the caps and run rule 594. Record the middle block for each of the eight choices of input bits at block offsets 0, 1 and 2. For trial runs, repeat each triple horizontally and extend the blocks upwards far enough to cover the light cone of the observations. The local checks below establish independence from the rest of the row.
2. At each tick record both columns straddling the left edge of the block (`V`) and of the cap (`C`). At local row `y`, pack those two bits at indices `192*(y+1)` and `192*(y+1)+1`, left first. Record the last row of the block and first row of the cap as `D`, at indices `x+1` and `192+x+1` for each column `x`. Leave unused bits zero. In [Blocks.lean](../lean/Universal/Blocks.lean), `Shape.seamsOk` compares this packing with both sides of each edge.
3. Keep one copy of each distinct history. A constant value is `Film.still`. Split at each change using `Film.cut t before after`, whose second branch starts at tick `t`. For 594 the cap always gives `c0`. The lower seam is `d0` or `d1` according to bit 0. The left seam is `v0` if bit 0 is zero, otherwise `v1` or `v2` according to bit 1. These are the three decision trees in `tower`.
4. Record the upper seam starting at tick 1,474, the start of the next generation. Match this history to a lower seam of the next block to obtain its symbol `N`. Here the shift is −1, so evaluate Rule 110 on bits 2, 1 and 0 in that order. The result selects `d0` or `d1`. If two signals representing one give different histories, assign distinct nonzero symbols and repeat the comparison for the new inputs until the set closes. For example, [rule 3096](../lean/Universal/D/R3208.lean) uses 1 in the first row and 2 and 3 for the two later forms of one.
5. Check each block and cap with [Climb.lean](../lean/Universal/Climb.lean). The right seam is the next block’s left seam. The top seam uses the next generation’s lower history at time `max(0,t−1474)`. At tick 199 the lower seam must show the input in column 9. By tick 1,481 all seams must have settled, and two more steps must restore the whole picture. A mismatch rejects the proposed histories even if a particular trial run looked correct.

## Other patterns

The examples in [`not-proved/`](not-proved/) were tested in simulation and are not proved in Lean.

- [`life-block.json`](not-proved/life-block.json) gives a block for Conway's Game of Life in rules 3506, 3514, 3504 and 3512, with 384 × 384 cells and 5,472 steps per generation. `grid` is the block of a dead cell. For a live cell set the six cells in `register` to `live_cell`.
- [`ring110_20_3832.rle`](not-proved/ring110_20_3832.rle) and [`rule3832.rule`](not-proved/rule3832.rule) give the pattern and rule file for running Rule 110 on a ring of 20 cells in rule 3514 with Golly.

## Candidates for computational universality

For these fifteen rules, up to exchange, we found a working set of single-use parts in our own tests, but did not assemble a complete circuit: 1072, 1074, 1576, 1578, 1616, 1746, 1832, 1834, 1874, 1904, 1906, 2642, 3224, 3226 and 3664.

## Ordered circuits

The [ordered circuit searches](search/README.md#ordered-circuit-minima) give the gate counts and replay commands. Of the 25 JSON towers in [census Theorem 4.7](../papers/census/census.pdf#page=14), seventeen use eighteen operations. In the other eight a timed XOR junction allows a shorter circuit. The [generator](../lean/Rule54/Circuits/generate.py) expands the selected pictures and [computes seam histories](../lean/Rule54/Circuits/films.cpp). The [Lean proof](../lean/Rule54/Climb54.lean) checks the resulting physical layouts on all eight triples and assembles the full evolution. Rule 131 uses the separate stripe above. [draw_circuit54.py](draw_circuit54.py) draws the circuit of rule 1696 and close-ups of its gates for the article, after checking both against a simulation. Add `--check` to compare the two figures with the data.
