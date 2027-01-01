# Checking intrinsic universality

The articles and this guide use [Wolfram numbers](../../papers/README.md#reading-a-rule-number). Lean identifiers and file names retain the coding in `Rule.ofNat`. For example, the proof of the lookup for rule 3474 is `CA.WaveExample.lookup3312`.

The [paper](../../papers/intrinsic/intrinsic.pdf) proves that thirteen rules and their exchanges simulate every planar cellular automaton. For the main proofs use Lean 4.37.1. From the repository root run

```sh
cd lean
lake build Audit
lake env lean Audit.lean
```

[Audit.lean](../Audit.lean) lists the results and checks their axiom dependencies. The last command repeats that check using the built modules. The periodic-exterior reduction has a separate build below.

## Matching bounds for a labelled cross rule

[BalancedHosts.lean](../BalancedHosts.lean) contains the combined theorem
`CA.Balanced.uniform_costs_for_thirteen_classes`. For each of the 26 numbered binary hosts
and each $q\ge4$, the worst-case side and delay for exact simulation of
**one step** of a $q$-state von Neumann rule both have order
$\Theta(q^{5/2}\sqrt{\log q})$. The proof uses integer inequalities on
squares. Write $D=q^5\lfloor\log_2 q\rfloor$.

* One side $w$ and delay $g$ work for every table at that alphabet size.
  They satisfy $w^2\le (13\cdot640)^2\,3528D$ and
  $g^2\le (42\cdot1860)^2\,3528D$. Each table has its own encoding.
* For each host some table forces $D\le110w^2$ and $w+|d_x|\le g$ in
  every simulation, even allowing a fixed translation $(d_x,d_y)$ per
  round. In particular $D\le110g^2$. These numerical bounds allow the witness to depend on the host.

For the [balanced tables](../../papers/intrinsic/intrinsic.pdf#page=9),
[`geometry`](BalancedTable.lean) and [`WaveGeometry`](BalancedMacro.lean)
use the following notation.

| Lean | [Balanced tables, §5](../../papers/intrinsic/intrinsic.pdf#page=9) | Meaning |
| --- | --- | --- |
| `n` | $q$ | Alphabet size |
| `K` | $2k$ | Index of the unconditional rail, with $C=K+1$ rails in all |
| `B` | $L=2h$ | Side measured in operations |
| `G` | $2L=4h$ | Ticks per simulated step before physical substitution |

Here `G` counts operation ticks. The host delay $G$ in Section 6.1 counts physical steps per step of $U$. In [BalancedSpec.lean](BalancedSpec.lean) the fixed `WaveProgram` determines the operations. `Env` supplies the current states and winning rows.

[Theorem 1](../../papers/intrinsic/intrinsic.pdf#page=4),
`CA.Balanced.optimal_costs_in_universal_hosts`, chooses **one sequence** of hard
tables before quantifying over hosts. Fix any intrinsically universal
$F$ with a finite alphabet (witnessed by `Coded`). A single constant
$C_F>0$ works for every $q\ge4$. One pair of dimensions with
$w^2,g^2\le C_F D$ suffices for all tables without drift. Every simulation
of the chosen table, even with drift, has $D\le C_F w^2$ and $D\le C_F g^2$.

The article applies the transfer argument to the grouped operation automaton.
The Lean proof uses a fixed simulation of 3506 in $F$ for the upper bound. For the converse
choose the hard tables of 3506 and simulate $F$ in 3506 with side $a$ and
delay $b$. [`runsDrift_comp`](BlockLower.lean) sends side, delay and drift
$(w,g,d)$ in $F$ to $(aw,bg,ad)$ in 3506. Both simulations between the
hosts are fixed before $q$ varies.

### Lower bound with unrestricted delay

[BlockLower.lean](BlockLower.lean) applies to **any** binary host that
simulates every such rule. A chain of uniform configurations visits all
$q$ symbols. If two simulations agree on their side and their blocks for
0 and 1, the corrected host updates commute and agree along the chain.
This determines the entire code. A marker distinguishes any two different
tables in the family by forcing their target updates to fail to commute.

For the hardest table's minimum side $b$, the resulting count is
$q^{(q-2)^5-q}\le b\,2^{2b^2}$. A change on either horizontal side of a
uniform zero configuration forces $w+|d_x|\le Rg$ for horizontal radius
$R$. See `CA.BlockLower.hard_target_drift_sharp` and its zero-drift
counterpart `hard_target_sharp`. [BlockSize.lean](BlockSize.lean) converts
the count to the explicit area inequalities. The earlier, weaker bounds
remain available under their original names.
The [joint bound in §3.2](../../papers/intrinsic/intrinsic.pdf#page=6) gives a
written counting argument and a finite torus test to compute one hard
target for all 4,096 binary isotropic cross rules at once.

### Typical costs

[Theorem 1A](../../papers/intrinsic/intrinsic.pdf#page=4) chooses a family
of sets of hard tables before the host is fixed. For $q\ge1024$ each set
contains at least a $1-4/q$ fraction of the $q^{q^5}$ labelled cross rules.
For each finite-alphabet host $H$, every simulation of a table in these sets
satisfies $D<C_H w^2$ and $D<C_H g^2$, even with drift. Only $C_H$ depends
on the host. For universal hosts Theorem 1 supplies matching upper bounds.

In [§3.3](../../papers/intrinsic/intrinsic.pdf#page=6),
[`CA.Typical.binary_typical`](TypicalLower.lean) proves the sharper bounds
$D<10w^2$ and $w+|d_x|\le Rg$ outside the exceptional set for a fixed
binary host of horizontal radius at most $R$. The [count](Typical/Count.lean)
injects the exceptions into a finite type of size $4q^{q^5-1}$, avoiding
any decision procedure for arbitrary delays.

1. On the [five-site quotient](Typical/Orbit.lean), a typical orbit
   visits every symbol in $\lfloor q^2/4\rfloor$ steps. The [list count](Typical/Bad.lean)
   and [extension to tables](Typical/Extension.lean) bound the exceptions.
2. [Seven blocks and the orbit](Typical/Short.lean) determine the code.
   [Two subsets of the encoded planes](Typical/Multi.lean) distinguish the
   possible tables for a fixed code. The [size estimate](Typical/Budget.lean)
   bounds the number of tables admitting small blocks.
3. [East and west witnesses](Typical/Speed.lean) force the propagation
   bound. [`CA.Balanced.typical_costs`](../BalancedHosts.lean) chooses
   the hard tables of 3506 and transfers both inequalities to every host.

### Balanced construction

The balanced construction applies for $q\ge2$. The cubic layout in Appendix B
of the supplement gives smaller blocks for binary targets.

1. [BalancedCost.lean](BalancedCost.lean) takes $k=\lceil\log_2 q\rceil$,
   $C=2k+1$, $m=\min(q,\lfloor\sqrt{qC}\rfloor+1)$ and $\ell=\lceil q/m\rceil$.
   For $M=\max(q^2m,q^2\ell C)$ the operation square has half-side
   $h=2+16q+4M$, side $L=2h$ and delay $2L$.
2. [BalancedTable.lean](BalancedTable.lean) splits the centre symbol into
   quotient and remainder modulo $\ell$. The first table tests the quotient,
   west and north. The second tests the remainder, east and south and
   selects output rails. Each bit has two rails. One additional rail
   starts every candidate decoder row. [BalancedSpec.lean](BalancedSpec.lean)
   separates the fixed program from the predicted signal paths.
3. [BalancedMacro.lean](BalancedMacro.lean) verifies both outputs of each
   operation, the four boundaries and both endpoint frames. Only the
   correct candidate passes all lit rails and reaches its storage column.
4. [BalancedPlane.lean](BalancedPlane.lean) defines the executable
   `CA.Balanced.waveCode`. The theorem `waveRealizes` proves injectivity
   and exact reset on every infinite configuration. The planar host $U$
   uses side $13h$ and delay $42L$. For either member of a physical row
   of width $W$ and time $T$, `host_vn_exact` gives side $13WL$ and
   delay $42TL$.

### Compact cubic construction

For $q\ge2$ the [compact tables](../../papers/intrinsic/optimisations.pdf#page=6)
use $L=16q+8q^3-8$ operations per side. In [Compact.lean](Compact.lean),
`CA.Compact.wave_kinds` restricts the layout to eight operations and
`eight_examples` exhibits all eight in the binary constant-zero layout.
The two clearing rows share one port order. For binary targets the side
and delay are 44 and 176 in X, then 572 and 3,696 in U.
[CompactHosts.lean](CompactHosts.lean) proves the [physical costs](../../papers/intrinsic/intrinsic.pdf#page=18)
for all 26 hosts, including side 78,936 and delay 321,552 in 3506.
The worked trace and the smaller-alphabet proofs use the original cubic layout.

## From a local rule to a physical block

Start with `Runs` in [Basic.lean](Basic.lean). A single substitution has positive side and time, distinguishes states inside each square and gives the exact next encoding for every configuration. [Composition.lean](Composition.lean) multiplies costs. [Grouping.lean](Grouping.lean) gives the coordinate identities for packing four tiles per cell, including at negative coordinates.

[Drift.lean](Drift.lean) shows why the fixed block positions matter. Move the output of rule 3506 two columns east at each step. The resulting automaton retains every simulation with a moving observer, yet cannot simulate binary identity at fixed positions. See `CA.drift_separates` for the two quantifiers.

| Step in the paper | Where to read the proof |
| --- | --- |
| Arbitrary offsets to the cross | [Radius.lean](Radius.lean) bounds the number of steps and states. |
| Cross to two waves | In [Macro.lean](Macro.lean) `hb` and `vb` specify **every** outgoing bit. Compare `.st` and `.tabB` of `hb` and `.cS` and `.cN` of `vb` with the four segment formulas in [Supplementary Appendix B.1](../../papers/intrinsic/optimisations.pdf#page=4). The four `edge_*` lemmas match neighbouring blocks. In [Plane.lean](Plane.lean) `pic_step` proves the update, `pic_zero` and `pic_end` identify both ends of a round. [WaveKinds.lean](WaveKinds.lean) checks the nine-operation restriction for the original cubic and balanced layouts separately (`CA.wave_kinds` and `CA.Balanced.wave_kinds`). It also checks the 3474 example and the projection onto the western neighbour. |
| Operations to the street automaton $U$ | The triples in [CrossingData.lean](CrossingData.lean) encode the kind and two output masks with bit $13y+x$ at $(x,y)$. [CrossingBlocks.lean](CrossingBlocks.lean) uses all 832 runs in Lemma 3. [Crossing.lean](Crossing.lean) proves Theorem 4 as `CA.planar_street_universal`. |
| $U$ to physical tiles | [Tiles.lean](Tiles.lean) and [BlinkTiles.lean](BlinkTiles.lean) join the histories on each seam. In addition to the 128 runs, verify that each orientation distinguishes all eight pictures. [The numbered files](Tiles/) cover twelve rules. For 474 start at [Data.lean](../Theorem252/Data.lean) and follow the checked pieces into [Theorem252.lean](../Theorem252.lean). |
| Thirteen hosts and their exchanges | In [TheoremA.lean](../TheoremA.lean) the witnesses `HostCost.valid252` through `HostCost.valid3832` prove the physical simulation and rule exchange for each row. `rows_valid` combines them. `shared_tiles` checks equality of the complete tables within sets 1 and 6. `thirteen_universal_classes` covers all thirteen classes. `universal_wire_classes` covers the ten wire constructions. `intrinsic_numbered_hosts` gives universality and `printed_costs` gives the costs. |

Section 6.3 compares three signal mechanisms. Appendix C of the intrinsic supplement states and proves the obstruction for still wires. [Signals.lean](Signals.lean) proves the two parts of Theorem 5 as `CA.still_wire_geometry` and `CA.still_wire_independence`. See [Widths.lean](Widths.lean) for the signal classification and [Independence.lean](Independence.lean) for the more general sufficient condition. Both initial live sets must lie in the same filled still pattern.

The alternative [common clock](Clock/README.md) has a checked cost **given a schedule**. The schedule construction is a written argument.

### How the two seam lines give a tiling

In the [3506 example](../../papers/intrinsic/optimisations.pdf#page=11), use [`TileSet.pic`](Tiles.lean#L34) for the interior and [`BlinkTiles.seams`](Tiles.lean#L48) for the four ordered pairs of lines. [`Shape.check_sound`](Blocks.lean#L137) gives all seam checks through time $G$ and the masked interior at $G$.

1. [`sharedSeams`](Tiles.lean#L96) identifies the prescribed histories on the two sides of each edge.
2. In [`assembly_of_runs`](Tiles.lean#L108), [`vert`](Tiles.lean#L130) equates the two columns bit by bit and [`horiz`](Tiles.lean#L139) does the same for rows. One line belongs to the first interior and the other to its neighbour.
3. [`tiling`](Tiles.lean#L148) uses each equality twice, once in each direction, to supply the missing neighbour of every boundary cell. [`Tiling.whole_eq`](Blocks.lean#L74) then identifies the joined pictures with the global orbit. The initial and final interiors give exact simulation.

## Smaller alphabets and tile sets

The [intrinsic universality supplement](../../papers/intrinsic/optimisations.pdf) reduces the number of states at two stages of the simulation. Its [proof index](../../papers/proofs.md#intrinsic-supplement) lists the declarations and their audits.

* **Section A, Proposition 3.** For binary rules of Manhattan radius three, [Radius42.lean](Radius42.lean) uses disjoint alphabets at successive steps. [Radius37.lean](Radius37.lean) reuses five states while keeping side one and time three. Each target determines its own 37-state rule. The separate [nonlinear lower bound](../../data/README.md#register-bounds-and-finite-examples) assumes disjoint full binary alphabets and recovery of the entire diamond.
* **Section B.2.** [SmallStreet.lean](SmallStreet.lean) keeps one signal bit per tile. Its `universal_64_runs` tests an implementation using 64 local runs.
* **Section B.3, Proposition 4.** [Checker.lean](Checker.lean) gives the storage test and a 40-run criterion. Its `universal_64_states` concerns the size of the alphabet. [Four.lean](Four.lean) and [Six.lean](Six.lean) prove universality with four and six states respectively. In the six-state system, `checker` simulates the checkerboard subtype with side two and time two. The inverse law `encode_decode` transports this simulation to the numbered alphabet in `numbered_checker`.

## Periodic exterior

From the repository root run `python3 -B lean/Rule54/check.py`. This [separate build](../Rule54/README.md) uses Lean 4.23.0 and rebuilds the needed host proofs with that toolchain. [IntrinsicAlarm.lean](../Rule54/IntrinsicAlarm.lean) excludes spurious occurrences. [UnrestrictedIntrinsic.lean](../Rule54/UnrestrictedIntrinsic.lean) proves the halting equivalence for a fixed periodic exterior and a pattern specifying every site of a square of side $2Rg+2w$. Use `periodic_at` for a specified simulation of the 34-state target or `periodic_of_bound` to obtain one from intrinsic universality. The article supplies the computability argument and the extension to drift and rectangular blocks. The [finite-start construction](../../papers/finite-start/finite-start.pdf) also gives [verified finite-orbit and grid searches](../Rule54/GridDecision.lean) for the confined uniform starts.

## Independent replays

Run these from the repository root with Python 3.10 or later and assertions enabled.

```sh
python3 -B data/replay_rotations.py
python3 -B data/replay_tiles.py
python3 -B data/binary_radius.py
```

The first checks both families of logical masks, supplied and rotated. The second checks the [worked crossing](../../data/README.md#replaying-a-crossing), the seam of 3506 and the physical cases for all thirteen rules. Both work from the stored pictures, independently of the [device searches](../../data/search/README.md). The last supports the nonlinear lower bound for **disjoint alphabets** in [§A.1 of the intrinsic supplement](../../papers/intrinsic/optimisations.pdf). These Python checks are outside the Lean proofs.

For the [rotated family](../../data/replay_rotations.py), a clockwise quarter turn sends $(x,y)$ to $(12-y,x)$ and exchanges the bit planes. Local parity stays fixed. Changing the block parities from $(i,j)$ to $(j,1-i)$ reverses global parity because the block side is 13. Thus the main port rotates with the streets, preserving silence and reset. The 208 even–even cases suffice to generate this alternative family. Use each physical tile in its supplied orientation, as the [wire examples](../../data/README.md) show.
