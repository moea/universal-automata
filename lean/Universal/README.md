# Checking intrinsic universality

The [paper](../../papers/intrinsic/intrinsic.pdf) proves that thirteen rules and their exchanges simulate every planar cellular automaton. For the main proofs use Lean 4.37.1. From the repository root run

```sh
cd lean
lake build Audit
lake env lean Audit.lean
```

[Audit.lean](../Audit.lean) lists the results and checks their axiom dependencies. The last command repeats that check using the built modules. The periodic-exterior reduction has a separate build below.

### A lower bound with unrestricted delay

Suppose a binary host of horizontal radius $R$ simulates every labelled $q$-state cross rule, with $q\ge4$. Then one target forces
$w^2\ge(q-4)^4\lfloor\log_2 q\rfloor$ and $w\le Rg$ in **every** exact one-step simulation of side $w$ and delay $g$.
[BlockLower.lean](BlockLower.lean) proves the counting and propagation bounds together. Two rules sharing an encoding must commute, even if their delays differ. [BlockSize.lean](BlockSize.lean) gives the explicit inequality in `CA.BlockLower.hard_target_explicit`. For the hosts of Theorem A take $R=1$.

Allowing a fixed output translation $(d_x,d_y)$ per round preserves the area bound and gives $w+|d_x|\le Rg$. The binary part of the target takes the OR of the two horizontal neighbours, so either side can force the output to change. See `CA.BlockLower.hard_target_drift_explicit`.

## From a local rule to a physical block

Start with `Runs` in [Basic.lean](Basic.lean). A single substitution has positive side and time, distinguishes states inside each square and gives the exact next encoding for every configuration. [Composition.lean](Composition.lean) multiplies costs. [Grouping.lean](Grouping.lean) gives the coordinate identities for packing four tiles per cell, including at negative coordinates.

[Drift.lean](Drift.lean) shows why the fixed block positions matter. Move the output of rule 3824 two columns east at each step. The resulting automaton retains every simulation with a moving observer, yet cannot simulate binary identity at fixed positions. See `CA.drift_separates` for the two quantifiers.

| Step in the paper | Where to read the proof |
| --- | --- |
| Arbitrary offsets to the cross | [Radius.lean](Radius.lean) bounds the number of steps and states. [Radius37.lean](Radius37.lean) gives the separate three-step, 37-state binary construction in Appendix A. |
| Cross to two waves | In [Macro.lean](Macro.lean) `hb` and `vb` specify **every** outgoing bit. Compare `.st` and `.tabB` of `hb` and `.cS` and `.cN` of `vb` with the four examples in §5.2. The four `edge_*` lemmas match neighbouring blocks. In [Plane.lean](Plane.lean) `pic_step` proves the update, `pic_zero` and `pic_end` identify both ends of a round. [WaveKinds.lean](WaveKinds.lean) checks the nine operations, the 3312 example and the projection onto the western neighbour. |
| Operations to the street automaton $U$ | The triples in [CrossingData.lean](CrossingData.lean) encode the kind and two output masks with bit $13y+x$ at $(x,y)$. [CrossingBlocks.lean](CrossingBlocks.lean) uses all 832 runs in Lemma 1. [Crossing.lean](Crossing.lean) proves Theorem C. |
| $U$ to physical tiles | [Tiles.lean](Tiles.lean) and [BlinkTiles.lean](BlinkTiles.lean) join the histories on each seam. In addition to the 128 runs, verify that each orientation distinguishes all eight pictures. [The numbered files](Tiles/) cover twelve rules. For 252 start at [Data.lean](../Theorem252/Data.lean) and follow the checked pieces into [Theorem252.lean](../Theorem252.lean). |
| Thirteen hosts and their exchanges | In [TheoremA.lean](../TheoremA.lean) the witnesses `HostCost.valid252` through `HostCost.valid3832` prove the physical simulation and rule exchange for each row. `rows_valid` combines them. `shared_tiles` checks equality of the complete tables within sets 1 and 6. `theorem_A` covers all thirteen classes. The earlier ten-class result is now named `theorem_A_wires`. `theorem_A_numbered` gives universality and `printed_costs` gives the costs. |

The obstruction in §8 is independent of the simulation. [Signals.lean](Signals.lean) states Theorem B. See [Widths.lean](Widths.lean) for the signal classification and [Independence.lean](Independence.lean) for the more general sufficient condition. Both initial live sets must lie in the same filled still pattern.

For Appendix B start at [SmallStreet.lean](SmallStreet.lean) for the one-bit projection and [Checker.lean](Checker.lean) for the storage test. The 64 local runs in `universal_64_runs` test an implementation. The separate theorem `universal_64_states` concerns a numbered alphabet. In [Six.lean](Six.lean), `checker` gives a side-two, two-step simulation on the checkerboard subtype. The inverse law `encode_decode` transports it to the numbered alphabet in `numbered_checker`.

The counting argument in §6 is part of the written proof. The alternative [common clock](Clock/README.md) has a checked cost **given a schedule**. The schedule construction is a written argument.

## Periodic exterior

From the repository root run `python3 -B lean/Rule54/check.py`. This [separate build](../Rule54/README.md) uses Lean 4.23.0 and rebuilds the needed host proofs with that toolchain. [IntrinsicAlarm.lean](../Rule54/IntrinsicAlarm.lean) excludes spurious occurrences. [UnrestrictedIntrinsic.lean](../Rule54/UnrestrictedIntrinsic.lean) proves the halting equivalence for a fixed periodic exterior and a pattern specifying every site of a square of side $2Rg+2w$. Use `periodic_at` for a specified simulation of the 34-state target or `periodic_of_bound` to obtain one from intrinsic universality. The article supplies the computability argument and the extension to drift and rectangular blocks. The [finite-start construction](../../papers/finite-start/finite-start.pdf) also gives [verified finite-orbit and grid searches](../Rule54/GridDecision.lean) for the confined uniform starts.

## Independent replays

Run these from the repository root with Python 3.10 or later and assertions enabled.

```sh
python3 -B data/replay_rotations.py
python3 -B data/replay_tiles.py
python3 -B data/binary_radius.py
```

The first checks both families of logical masks, supplied and rotated. The second checks the [worked crossing](../../data/README.md#replaying-a-crossing), the seam of 3824 and the physical cases for all thirteen rules. Both work from the stored pictures, independently of the [device searches](../../data/search/README.md). The last supports the nonlinear lower bound for **separate phases** in [Appendix A](../../papers/intrinsic/intrinsic.pdf). The 37-state construction shares states across phases. These Python checks are outside the Lean proofs.
