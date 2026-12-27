# The Rule 54 detector and its use in 139 classes

This directory contains the Lean proofs for Section 10 of [*Lower Bounds for Universality in Two-State Isotropic Cellular Automata on the Square Grid*](../../paper/paper.pdf). The [repository README](../../README.md#what-is-proved) maps the paper’s results to their Lean statements.

[Complete.lean](Complete.lean) proves that a finite-state binary Turing machine halts exactly when three specified cells are simultaneously dead somewhere on a fixed spacetime grid in elementary Rule 54. The same grid and pattern work for every machine and input. We transfer this test to **139 planar exchange classes**. Of these, 129 use direct column encodings, including twelve with two columns per bit and two ticks per generation.

[Theorem A](../TheoremA.lean) supplies the other ten classes. Apply their intrinsic simulations to Rule 54 on every row and read a pixel that distinguishes the two encoded values. This gives **139 exchange classes and 272 numbered rules without Cook**. With Cook’s compiler theorem, [Theorem D](../TheoremD.lean) brings the lower bound to **164 of 2,080 exchange classes** and **322 of 4,096 numbered rules**. Only 931, 1449, 1481, 2614, 2646 and 3164 are their own exchanges. The [checker](check.py) brings the three families into the same Lean environment.

| Where the lower bound comes from | Added classes | Cumulative total |
|---|---:|---:|
| Theorem A with the Rule 54 detector | 10 | 10 |
| Rule 54 in one-bit strips with a dead exterior | 9 | 19 |
| Rule 54 in constant columns | 64 | 83 |
| Rule 54 in other static periodic columns | 4 | 87 |
| Rule 54 in periodic columns with two alternating phases | 5 | 92 |
| Rule 54 in columns depending on neighbouring bits | 35 | 127 |
| Rule 54 using two columns and two ticks | 12 | 139 |
| Theorem D with Cook’s Rule 110 compiler | 25 | 164 |

**Rule 110 status.** Theorem D supplies all 25 classes counted via explicit Rule 110 circuits. The 139 unconditional classes use the Rule 54 detector. None of the 164 classes overlaps the [15 candidates with single-use parts](../../data/README.md#more-on-the-open-questions-of-section-13) or the separate report for rule 81 in Section 12, even after exchanging live and dead. Those cases remain outside this count.

These are lower bounds. In particular the paper’s argument excluding strong universality uses rule entries that vary across the new classes. The twelve two-column classes are all outside the original 128-rule search.

The default build checks the 28,314 collision fixtures with [kernel proof terms](kernel/README.md). The axiom audit covers the upstream universality theorems, the fixed-grid detector and the planar transfers. Only `propext`, `Classical.choice` and `Quot.sound` occur.

## The combined lower bound

The hypotheses and conclusions live in `CA.Weak`. Start with the three theorem types.

```lean
theorem lower_bound (cook : Cook) : Bound Detector.Pairs.allRules 164 322
theorem unconditional_bound : Bound unconditional 139 272
theorem rule54_bound : Bound extra 129 252
```

1. [Reduction.lean](Reduction.lean) defines the source problem for every finite binary Turing machine and finite tape. `Cook` asserts that a single terminating counter program constructs two nonempty periodic tails and a finite middle. The word `01101001101000` occurs somewhere in the Rule 110 orbit exactly when the source machine halts. This is the external [compiler theorem in Cook’s Section 1](https://arxiv.org/pdf/0906.3248). It is an explicit argument to the first proof. The other two proofs use the concrete Rule 54 compiler directly.
2. [Observation.lean](Observation.lean) defines a sufficient special case of Definition 2. Only the three finite words vary with the input. A finite substitution table (`Stamp`) tiles each horizontal region by columns, strips or blocks with caps. Each entry sees three consecutive bits and the horizontal residue. Even an exterior level can depend on these arguments. The actual strip and tower codes give it a constant colour. A window uses one extra bit at each end of the middle word, moving each periodic cut one column into its tail. A `Test` gives a finite horizontal pattern and two integer grid generators. `Test.nonnegative` proves that testing natural generations covers exactly the nonnegative times of this grid.
3. In `Universal` the encoder, table and test are fixed before quantifying over inputs. Compilation must finish on every input, and every completed output must satisfy the halting equivalence. The budget counts instructions only for the counter program. The Rule 54 encoder returns its finite data for any budget, including zero. This supplies no time bound for computing those data. The only encoders allowed are a finite counter program or the verified Rule 54 construction. In particular an arbitrary function on machines cannot encode an answer to the halting problem.
4. [CookTransfer.lean](CookTransfer.lean) obtains the word test for Theorem D. [QueueTransfer.lean](QueueTransfer.lean) reconstructs the precise Rule 54 row from the finite words, then transfers its detector to the ten intrinsic simulations, 82 one-bit columns, 35 local windows and twelve paired rules. `Universal.exchange` complements the finite table and the test for every family.
5. [CatalogueSize.lean](CatalogueSize.lean) counts 2,080 classes in the 4,096 rules. [LowerBound.lean](LowerBound.lean) proves distinctness and universality for each numbered rule, checking that the exchange numbers decode to the actual complemented rules. [UniversalCount.lean](UniversalCount.lean) imports Theorem D and discharges the circuit and clock requirements with `table_D` and `tableD_delay`.

## Main theorems

| Name in `Detector` | Conclusion |
|---|---|
| `rule54_fixed_grid` | Fixed-pattern halting on the original Rule 54 input row. |
| `nine_fixed_grid` | The same halting equivalence for every strip. |
| `nine_weak` | Both the periodic starting geometry and the fixed-grid test for each of the nine rules. |
| `exchanged` | The corresponding result with a live exterior and three live target cells. |
| `grid_affine` | The horizontal grid stride has the magnitude of the left background period. |
| `Periodic.additional` | Periodic starts and the halting equivalence for the 82 one-bit columns. |
| `Window.sample` | The same readout at multiples of four for each local window. |
| `Pairs.orbit` | Every source row and generation is reproduced at double the width and time. |
| `Pairs.additional` | Periodic starts and the halting equivalence for the twelve two-column rules. |
| `Pairs.total` | The combined list has 164 entries with distinct exchange representatives. |
| `Pairs.numbered` | The list and its exchanges contain 322 distinct rule numbers. |

Andrej Vukovic’s manuscript is [*Weak Turing universality of elementary cellular automaton Rule 54*](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/Rule_54_Weak_Universality_Paper.pdf). The construction uses [the Rule 54 formalisation at revision 2be37e7](https://github.com/SpectralOP/rule54/tree/2be37e794e10230edf76c3546af7b595976b7c4c). Its [readout discussion](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/manuscript/readout.tex) explains the difficulty of identifying a halt without reconstructing the synchronization schedule. The new proof uses a packet in flight as the signal. It excludes false detections throughout the orbit, including during collisions. [Geometry.md](Geometry.md) explains the argument.

## Pattern and grid

Let P be the station spacing in four-cell digits, C the number of stations in the fixed program, and D the number of stations before phase 98. All phases are numbered from zero. For every integer z and every natural t, put

    P = 16,777,216       C = 56,897,671       D = 20,829,431
    a = 4 P (−D − z C) + 3

At time 4t inspect row zero at columns **a**, **a + 799,998** and **a + 839,982**. All three cells must be dead simultaneously. The theorem uses the exact symbolic lengths C and D. The displayed integers come from evaluating the verified station counter and agree with the independent [phase.py](phase.py) calculation. The numerical printout is not a proof premise.

`rule54_grid_range` permits any gap g between 200,000 and P − 200,000 grouped digits, giving elementary offsets 0, 4g − 2 and 4g + 39,982. We use the lower endpoint. The spacing between stations is unchanged.

For the nine one-bit strips use a dead exterior and the following column codes, in order of increasing row index from zero.

| Rules | Source 0 | Source 1 |
|---|---|---|
| 2708, 2716, 2740, 2748, 2772, 2780, 2804, 2812 | 010 | 111 |
| 3164 | 0111 | 1011 |

The input program computes a finite queue from the source transition table and input tape. The starting plane consists of two periodic half-strips, a finite intervening rectangle and a constant exterior. The code overwrites the same rows at each generation. The simulated machine still consumes fresh stations along the strip. The result concerns weak computational universality. Intrinsic universality remains open for these rules.

### Vertically periodic columns

For the 64 constant-column rules, copy every bit down its column. The vertical neighbours agree with the centre. A dead centre sees only B0, B1 and B2o, which must be 0, 1 and 1. A live centre sees only S2o, S3 and S4, which must be 1, 0 and 0. These are exactly the six constraints needed to compute `middle XOR (left OR right)`. The remaining six entries are free. The rule numbers satisfy `(n & 3595) == 522`.

Two dead rows separate copies of each one-bit strip. The resulting periods are `01000 / 11100` and `011100 / 101100`. The other nine codes below repeat vertically. Each pair gives the column for 0 followed by the column for 1, starting at row zero. The left column of the table identifies the planar rules. For alternating codes the even phase is used for initialization and sampling.

| Rules | Even phase | Odd phase |
|---|---|---|
| 2709, 2741, 2773, 2805 | 010010 / 111010 | 010010 / 111010 |
| 157, 189, 221, 253 | 0100 / 1110 | 0001 / 1011 |
| 931 | 011100 / 101100 | 100011 / 010011 |

For 157, 189, 221 and 253 the odd phase shifts the period by two rows. For 931 it complements the 3164 pattern. In fact `CA.even_931` proves equality of their even iterates on every plane. The finite strip of 3164 thus also works for 931 with alternating background.

### Local windows

Write l, a, b for three successive source bits centred at the column. B means the complement of b and p means `!a && (l || b)`. [Window.lean](Window.lean) checks the six words `ab`, `aabb`, `a0ab0b`, `a1aB0B`, `a1aB0B` with odd-time complementation and `ap110`. The six groups contribute 12, 12, 6, 1, 3 and 1 distinct additional classes. [Strip54.lean](Strip54.lean) also checks `ap11` between dead half-planes for 3156. [QueueTransfer.lean](QueueTransfer.lean) gives separate reduction proofs for the one-bit strips, 931 and 3156.

### Two columns and two ticks

Each entry below gives the left and right columns of one block in increasing row order. Repeat the displayed rows vertically. The same code is restored after every two ticks.

| Rules | Source 0 | Source 1 |
|---|---|---|
| 398, 430, 462, 494 | 101010 / 101010 | 001000 / 001000 |
| 898, 914, 930, 946 | 11101 / 00000 | 00101 / 00000 |
| 902, 934, 966, 998 | 111111 / 000000 | 000011 / 000000 |

The left column at row zero is the complement of the source bit. At time **8t**, test for three **live** cells at twice the three horizontal coordinates above. In both periodic constructions the two tails give periodic half-planes. The finite middle word gives a finite number of vertically periodic, unbounded rectangles. These satisfy the starting condition of Definition 2.

## Reproduce from the repository root

Install the two toolchains in elan if needed. The default check requires Python 3, elan and Lake. Allow a few gigabytes of temporary disk space. The check was run on Apple silicon with macOS. Use `--jobs 1` to limit peak memory.

```sh
elan toolchain install leanprover/lean4:v4.23.0
elan toolchain install leanprover/lean4:v4.37.1
python3 lean/Rule54/check.py --jobs 2
```

[check.py](check.py) pins the Git commit `2be37e794e10230edf76c3546af7b595976b7c4c` in `REV`. It downloads the GitHub source tarball for that exact commit. A second pin, `DIGEST`, is the SHA-322 of the sorted relative filenames and file contents, each followed by a zero byte. Repacking the tarball does not change this digest. Upstream branch changes have no effect. Updating the dependency requires reviewing the new revision, updating both pins and rerunning the full check.

To run offline, pass a local copy of that tarball or the upstream `lean/` directory as the positional argument. The checker verifies the digest of the 104 selected source, build, script and witness files before running any upstream code. It builds 92 upstream modules from source in a temporary directory, generates and checks 56 batches of proofs, checks the upstream theorem declarations and compiles our detector and embeddings. The witness database supplies hints for proof construction. The checker does not regenerate it.

The [main Lake project](../lakefile.toml) uses [Lean 4.37.1](../lean-toolchain). The checker first verifies [Strip54.lean](Strip54.lean) in that environment. It then rebuilds Theorems A and D from source in a temporary Lake project under Lean 4.23.0. It adds an import of [Legacy.lean](Legacy.lean) to the copies of Street and Blocks for three renamed library lemmas. No declaration is cut from a source file. For the combined result it uses the upstream project’s Lean 4.23.0. Both builds compile [Basic.lean](../Universal/Basic.lean), [Catalogue.lean](../Universal/Catalogue.lean), [Rules.lean](../Universal/Rules.lean) and [Bend.lean](../Universal/Bend.lean) unchanged. This keeps the planar dynamics and the two lists of earlier representatives identical. Both use the [composition proofs](../Universal/Composition.lean). The extra build takes time comparable to a fresh check of the main certificates, even if the newer toolchain has cached them.

### Retaining a joint build

The default run uses a temporary directory. Choose a **new** directory on the first command. The second command is for subsequent edits.

```sh
D="$HOME/ca-kernel-423"
python3 lean/Rule54/check.py --keep "$D" --jobs 3
python3 lean/Rule54/check.py --reuse "$D"
```

Reuse trusts the retained compiled files. Use only your own successful kernel build. The checker rechecks the pinned upstream digest and the seven replay sources, refreshes the main project through Lake, rebuilds all local detector and counting modules and repeats the joint axiom audit. It does not replay the collisions. Make a new build for changes to replay code or the pin. Native builds cannot supply this cache.

For a separate lemma importing `UniversalCount`, use the same environment in a subshell.

```sh
(
  export ELAN_TOOLCHAIN=leanprover/lean4:v4.23.0
  export LEAN_PATH="$D/main/.lake/build/lib/lean:$D/proofs:$D/proofs/replay:$D/upstream/.verify"
  lean -j2 -s 262144 MyLemma.lean
)
```

### Repository footprint

No upstream source, witness file or generated proof batch needs to be committed here. The pinned input includes two witness files in the upstream `lean/BulkData/` directory totalling 36,773,144 bytes. The generated jump proof modules occupy about 1.2 GiB during the run. The temporary directory is discarded at the end.

### Trust boundary

The default build substitutes a kernel-checked proof of `Manifest.TransportValid ∧ Manifest.WritersValid` at the original `Rule54Native` import. It retains the name `NativeReplay.all_collisions` for source compatibility. The native plugin and the two upstream `native_decide` proofs are excluded. [Audit.lean](kernel/Audit.lean) traverses the dependencies of the final theorems and rejects every axiom outside the standard three. See [kernel/README.md](kernel/README.md) for the construction and audit scope.

For comparison, `python3 lean/Rule54/check.py --native` selects the original [upstream verifier](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Native.lean). This path requires a working Lean native compiler and its final results also depend on `Lean.ofReduceBool` and `Lean.trustCompiler`.

## Proof map

| File | Role |
|---|---|
| [Strip54](Strip54.lean) | Exact orbit embedding at every time, readout, exchanges and count of distinct classes. The scope of Theorem B and its application to the nine one-bit strips and 3156. |
| [TagDetector](TagDetector.lean) | Distinguish a selected coloured halt marker from one discarded as a second letter. |
| [QueueDetector](QueueDetector.lean) | Cover every bit deletion, including padding and discarded frames. |
| [Halting](Halting.lean) | Equivalence of source halting and reading a one at phase 98. |
| [Probe](Probe.lean) | Exclude collision interiors and other packets. Identify the exact alignment of a maximal train. |
| [Orbit](Orbit.lean) | Recover the active station and program phase from the probes. |
| [Program](Program.lean) | Construct and count stations and prove the cursor arithmetic. |
| [Result](Result.lean) | Convert grouped coordinates to elementary bits and transfer the result to planar strips. |
| [Transit](Transit.lean) | Describe every tick of travel between arbitrary successive stations. |
| [RouteAudit](RouteAudit.lean) | Combine complete flight intervals with collision intervals along a route. |
| [Amplitudes](Amplitudes.lean) | Bound the incoming packet at every event after the first subtraction. |
| [ReadPhase](ReadPhase.lean) | Identify the station program with the upstream one and classify the remaining flights. |
| [Physical](Physical.lean) | Prove both geometric obligations by induction over all pop prefixes, including startup. |
| [Complete](Complete.lean) | Close the proof with the collision certificate and prove periodic starts and the affine grid. |
| [Periodic](Periodic.lean) | One-column codes with vertical periods and optional alternating phases. |
| [Window](Window.lean) | Three-bit window inputs and two phases. |
| [Cone](Cone.lean) | Necessary four-tick label condition and finite regression check. |
| [Pairs](Pairs.lean) | Two-tick block dynamics, scaled readout and combined count. |
| [Counts](Counts.lean) | Outer-totalistic, totalistic and blinking classes. The rule tables for 3312 and 990 and the comparison with Banks. |

## Discovery checks

From the repository root, run [`python3 lean/Rule54/search.py`](search.py) for the finite graph search and [`python3 lean/Rule54/phase.py`](phase.py) for the numerical checks. Neither script is used to prove the Lean results.

The search takes the 128 rules with B0, B1 and S2a off and B2a and B3 on. Each vertex stores two successive rows of the two column codes and one bit indicating whether the columns have differed. Each edge checks all eight source triples in the middle row. A path from two exterior rows back to two exterior rows with distinct codes gives exactly an embedding of the chosen form. At most 32 vertices suffice for arbitrary finite heights. The negative results apply only to this single-column, synchronous, dead-exterior encoding of Rule 54.

[BlockSearch.md](BlockSearch.md) gives the bounds, algorithms and reproduction commands for the elementary and planar experiments. The search programs are independent of the Lean proof. Lean verifies the positive constructions and their distinctness. The numerical exclusions are computational. Lean also proves the necessity of the four-tick test for one-bit columns.
