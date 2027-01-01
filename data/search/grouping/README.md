# Grouping with bounded delay, by sorting on a mesh

Programs and notes for Theorem 3.13(i), Corollary 3.15 and Lemma 3.16 of
[the intrinsic simulation paper](../../../papers/intrinsic/intrinsic.pdf#page=12). The complete rule
and the proofs are in [Appendix G of its supplement](../../../papers/intrinsic/optimisations.pdf#page=23).

A whole group of cells is looked up at once, by sorting. Each simulated cell uses order log q
cells, and block side and delay have order q^(5/2) (log q)^(1/2), for groups of order q^5 cells.
The earlier conveyor (now Lemma G.10 of the supplement) also uses order log q cells for each
simulated cell, but its delay has order at least q^5 log q.

## Statements

All are proved in Lean, with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

| Statement | Declaration | File |
|---|---|---|
| For every universal `F` there is one `C` such that, for all `q ≥ 2` and every cross rule on `q` states, some `nx × ny` grouping is simulated with side `W` and delay `T`, where `W² ≤ C log q · nx ny`, `W² ≤ C q^5 log q`, `T² ≤ C q^5 log q` and `nx ny ≤ C q^5` | `CA.Grouped.grouped_costs` | `lean/MeshHosts.lean` |
| For one sequence of rules, cells for each simulated cell, block area, delay and group size are optimal at the same time | `CA.Grouped.grouped_costs_optimal` | `lean/MeshHosts.lean` |
| The same bounds in the fixed automaton `mesh 120`, with constants `512`, `2^37` and delay `121 W` | `CA.Mesh.mesh_costs` | `lean/Universal/MeshCost.lean` |
| One round is exact, for all dimensions with `Geo.Ok` | `CA.Mesh.mesh_round`, `mesh_runs` | `MeshSim.lean`, `MeshCost.lean` |
| A constant number of row and column phases sorts `R × s²` records, `s` even and dividing `R` | `CA.Mesh.fullsort_sorted` | `MeshSort.lean` |
| Sort by key, merge equal keys in four phases, sort by address: every record gets the value of its key | `CA.Mesh.batch_value` | `MeshBatch.lean` |

The lower bounds are those of `CA.Grouped.costs_survive_grouping` in `lean/GroupedHosts.lean`, see
[lower bounds](lower-bounds.md). This automaton simulates one step at a time.

## The automaton

* **Records.** A column of the block is cut into slots of `H` cells. A slot holds one record in
  binary, top bit first: tag, key (five states), address, value (five copies). Even slots
  belong to simulated cells, odd slots to entries of the transition table.
* **Control.** Commands move down every column, one cell per step, on 120 parallel streams. A
  marker moves with them and selects the stream to obey. The program may therefore be any
  list of fewer than `120 W` commands, and no counter grows with `q`.
* **Comparison.** Two records are compared and exchanged by one command as it runs down a
  slot. A new comparison starts at every step, so odd-even transposition sorts a row of `W`
  records in `W + 2` commands. In a column each round first shifts copies of the records by
  one slot, which takes `3 H` commands, hence order `R H = W` in all.
* **Sorting.** The rotatesort of Marberg and Gafni (Algorithmica 3, 1988, 561–572), as
  described by Nigam and Sahni (J. Parallel Distrib. Comput. 23, 1994, 37–48, Section 5 of the
  technical report): seven column sorts, six row sorts and four fixed permutations. Each
  permutation is performed as a sort by a stored destination. Slices are `s = √W` columns wide,
  and bands are `s` rows high.
* **Seams.** Row `y` runs the program `y` steps after the top row, so the blocks above and
  below are one block height out of step. The states of the northern and southern
  neighbours are shifted across twice, one block height apart.
* **Restoration.** The table, the addresses and the destinations never move. Only the record
  registers do, and the last command clears them.

The numbering used for the transfer has `2^31 · 121 · 360^120` symbols, and nothing was done to
reduce it.

## Programs

Run from this directory. NumPy is needed for the Python programs.

    python3 -B stream_conveyor.py                      # the conveyor of Lemma G.10
    python3 -B mesh_sort.py                            # the sort on 0-1 arrays, with the spreads used in the proof
    python3 -B mesh_automaton.py                       # every cell with its real neighbours, three small cases
    python3 -B mesh_automaton.py 3,2,8,8,2,2,4 3,2,8,8,1,2,5 4,2,8,32,1,2,6
    python3 -B mesh_automaton.py --negative            # without the northern states, or without merging: must fail
    c++ -std=c++17 -O3 -march=native square.cpp -o /tmp/square
    /tmp/square 2 1 38 38 2 1 1                        # square blocks, two million cells each, about 25 s
    /tmp/square 2 1 38 38 1 2 2
    /tmp/square 4 2 52 52 1 1 3

All of these passed: successor correct, all registers clear, and in the Python program all
streams restored. `mesh_automaton.py` uses blocks that are not square, because it is slow.
`square.cpp` is a second implementation. Neither runs the dimensions of `mesh_costs`, whose
block for `q = 2` has side `2^20`.

## Build

From `lean/`:

    lake build MeshHosts
    lake build Universal Audit
