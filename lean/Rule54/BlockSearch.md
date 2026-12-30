# Block simulations of elementary Rule 54

We tested all 256 elementary cellular automata as possible intermediate simulators. Only 54 and its bit exchange 147 worked at the scales below. Applying the block test directly to the planar catalogue yielded **twelve more exchange classes**. [Pairs.lean](Pairs.lean) checks their dynamics on every source row, the initial geometry, the fixed halting test and the combined class count.

## Reproduce

From the repository root with a C++17 compiler and Python 3, run

```sh
cd lean/Rule54
build=$(mktemp -d)
c++ -O3 -std=c++17 blocks.cpp -o "$build/blocks"
"$build/blocks"
"$build/blocks" --phases
python3 periodic_search.py
c++ -O3 -std=c++17 pairs.cpp -o "$build/pairs"
"$build/pairs"
```

These discovery programs do not require Lean or an upstream download. See the [proof instructions](README.md#reproduce-from-the-repository-root) for independent positive verification.

## Elementary hosts

[blocks.cpp](blocks.cpp) assigns two different binary words P and Q of length w to the bits 0 and 1. A successful code evolves in t host ticks to the concatenation encoding one Rule 54 step, with every output block displaced by the same signed distance d. Positive displacement is to the right. The same code must work for all bi-infinite input rows.

| Word width w | Ticks t, inclusive | Drift d, inclusive |
|---|---|---|
| 1–10 | w to 4w | w−t to t−w |
| 11–14 | w to 2w | w−t to t−w |
| 15–18 | w | 0 |

The speed bound follows by changing a single source bit in an all-zero row. After one step, Rule 54 changes exactly the three consecutive bits centred there. The leftmost and rightmost differences in the encoding must therefore move by d−w and d+w respectively. Neither can move faster than one cell per host tick.

The search enumerates Q. On a uniform source row, both 0 and 1 evolve to 0. Thus t steps on the w-cell ring containing Q determine P uniquely after correcting for displacement. The periodic input 001 must become 111, giving another fast rejection test. Each survivor then passes a separate scalar simulation of **every** source word covering the backward light cone of one output block. The numbers of surrounding source blocks are ⌈(t−d)/w⌉ to the left and ⌈(t+d)/w⌉ to the right. Translation by a whole block extends that test to the entire line.

The complete output, with the leftmost bit printed first, is

```text
rule width ticks drift zero one
54 1 1 0 0 1
147 1 1 0 1 0
```

### Changing the code between generations

The `--phases` run allows a different pair of output words. It enumerates all ordered input pairs through width 8 with 1 ≤ t ≤ 3w and |d| ≤ t−1. Both output words are inferred from periodic rows and checked on the full light cone. The extreme differing pixels can move by up to w−1 positions within a block when the code changes. This widens the drift bound by w−1 on each side.

```text
rule width ticks drift zero one next_zero next_one
54 1 1 0 0 1 0 1
108 1 1 0 1 0 0 1
147 1 1 0 1 0 1 0
201 1 1 0 0 1 1 0
```

To run indefinitely, transitions for the **same host** must form a cycle. Rule 108 requires an inverted input code and outputs the ordinary code. Rule 201 does the reverse. Neither can repeat its own transition. The searches leave open larger scales, other types of encoding and more general simulations.

## Planar hosts

This section uses [Wolfram numbers](../../papers/README.md#reading-a-rule-number). The search programs print Lean identifiers. Convert their output with `python3 -B papers/wolfram.py --from-lean N` from the repository root.

[periodic_search.py](periodic_search.py) reproduces the 82 exchange classes obtained from one-column codes of temporal period one or two. This includes the nine one-bit strips on a dead exterior. [pairs.cpp](pairs.cpp) considers a separate family with two columns per bit, two ticks per generation, arbitrary vertical period, fixed code and zero drift.

Encode one horizontal row of the two tiles by a hexadecimal digit. Bits 0 and 1 give the left and right pixels for source 0. Bits 2 and 3 give those for source 1. Each vertex stores four consecutive digits. Appending a fifth row supplies the complete vertical dependency neighbourhood of the middle row after two ticks. Horizontally, only three consecutive source bits can affect a two-column output block. Each edge checks both output pixels on all eight triples.

At the intermediate tick the left pixel depends on the left and middle bits, and the right pixel on the middle and right bits. If the left output pixel distinguishes bits, it must sense a change of the right input when the left input is zero, for either middle bit. Only the intermediate right pixel can carry that change. The reflected condition holds for the other output. These necessary conditions prune the graph before the full test.

A vertically periodic code corresponds to a directed cycle containing a row that distinguishes the two inputs. The graph has 65,536 vertices. A search for strongly connected components finds a witness or rules out all vertical periods for that representative. Live/dead exchange preserves the simulation, so one representative per exchange class suffices.

| Representatives | A short repeating code |
|---|---|
| 604, 860, 606, 862 | `30f030` |
| 564, 692, 820, 948 | `11505` |
| 628, 884, 630, 886 | `111155` |

The program prints one witness per class. Several codes can work for the same rule. The table uses common short codes checked in Lean. The [column diagrams](README.md#two-columns-and-two-ticks) spell these out in binary. The Lean proofs establish the embeddings and the count of distinct positive classes. Exhaustiveness within the search bounds is a property of the discovery programs.

## Four ticks

Run `python3 -B lean/Rule54/cones.py` from the repository root. At each time and height the row must be a fixed function of just the current source bit in the same column. Take one tick per generation and require some row to distinguish the bits at tick four. Every input triple is possible at ticks zero through three. The outputs on 000 and 001 force the next middle label of any three adjacent labels. Check it on all eight triples. A distinguishing output requires a distinguishing centre label.

The Python calculation extends a surviving word of row labels by one on each end. Its one-step image must itself survive the shorter test. The counts by depth are 2,080, 862, 111, 83 and 82 classes. Only 1226 drops at depth four. [Cone.lean](Cone.lean) proves a weaker necessary condition by retaining triples whose labels can arise from overlapping triples one tick earlier. It proves the source-triple coverage using short explicit seeds. A `#guard` evaluation independently gets exactly the 82 classes in [Periodic.lean](Periodic.lean). This enumeration is a computational check. The kernel-checked lower bounds need only the positive certificates.

[check_codes.py](check_codes.py) enumerates the additional window codes and checks the strip for 3266. Wider windows, paired columns, drift and slower simulations fall outside the four-tick argument.
