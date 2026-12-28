# Theorem H · Detecting halting from a finite start

Given a binary Turing machine, an initial state and a two-way infinite tape with zeros outside a finite interval, compute a list of sites. For rules 453 and 461 start those sites live on a dead plane and watch the origin at times 0, 2, 4, … . It is live at one of these times if and only if the machine halts. Exchanging the two symbols gives 1739 and 1227 respectively. Then the start is a list of dead sites on a live plane and the target colour is dead.

This is strong computational universality under Definition 1 of [Paper I](../../papers/finite-start/finite-start.pdf). The background alternates, so an observer sampling at odd times would be testing a different condition. We require neither a stable passive tape nor global termination. Both pairs already occur in the 335 classes of the [Rule 54 bound](../Rule54/README.md).

| Host and exchange | Halting equivalences in `CA.Strong` | One-state examples | Axiom checks |
|---|---|---|---|
| 453 and 1739 | [`rule453`, `rule1739`](Rule453/StrongPair.lean) | [Examples](Rule453/Examples.lean) | [AuditStrong](Rule453/AuditStrong.lean) |
| 461 and 1227 | [`rule461`, `rule1227`](Rule461/StrongPair.lean) | [Examples](Rule461/Examples.lean) | [AuditStrong](Rule461/AuditStrong.lean) |

## Reproduce

From the repository root, with Python 3.10 or later and elan, run

```sh
elan toolchain install leanprover/lean4:v4.23.0
python3 -B lean/Strong/check.py --jobs 4
```

The [checker](check.py) uses the [same pinned archive and digest](../Rule54/check.py) as the Rule 54 check. It builds only the imported machine and compiler library and the common planar definitions before checking both physical constructions. The upstream collision witnesses and Rule 54 dynamics play no part in this reduction. The main Lake project uses a different Lean version.

- Use `--source PATH` for an offline build from the pinned source archive or its upstream `lean/` directory. The digest is checked before compilation.
- Use `--rule 453` or `--rule 461` for one pair. Each includes its exchange.
- Use `--jobs 1` to reduce peak memory. The finite spatial checks take a substantial fraction of the build.
- Use `--keep DIR` with a new directory to keep generated sources and object files. A fresh build also keeps the prerequisites there.
- Use `--reuse BASE` with a trusted fresh build retained by this checker or by `lean/Rule54/check.py`. This checks the upstream source pin and trusts the existing prerequisite object files. It regenerates both layouts and checks all local Strong modules. With this option, `--keep DIR` stores the new host-specific outputs separately from BASE.

The [453](Rule453/Host.lean) and [461](Rule461/Host.lean) host modules supply scoped numerals for the common physical proofs. The public statements give the rule numbers explicitly. The two proofs use overlapping Lean module and declaration names. The [manifest](manifest.json) lists public targets and the expected one-state evaluations shared by both builds. The checker compiles [Common](Common) once per host with that host's modules and generated tables, in **separate** import paths. To import a result in a local lemma after a fresh retained build, choose one directory at a time. For example, use the following commands after replacing the directory name.

```sh
D="/absolute/path/to/retained-build"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.23.0
export LEAN_PATH="$D/Rule453:$D/main/.lake/build/lib/lean:$D/upstream/.verify"
lean -s65536 MyLemma.lean
```

Start the file with `import StrongPair`. If you used `--reuse`, take the last two paths from BASE instead.

## Following the proof

1. [U15](Common/U15.lean) applies `Rule54Lean.U15Universal.universal_simulation` from the [pinned machine library](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/U15Universal.lean). The interpreter is the 15-state, two-symbol machine of Neary and Woods, [Table 16](https://dna.hamilton.ie/assets/dw/NearyWoods-FI09.pdf#page=17). The compiler takes gap zero. The unique missing instruction is state 9 on true (u₁₀ on b), as in the [pinned table](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/SourceMachine.lean#L98). The corresponding text on p. 123 names c. Each sweep implements one interpreter step. One source step can take many sweeps.
2. [Flight](Common/Flight.lean) proves that just these two hosts support the chosen particle and displacement among all 4096 rules. [Pair](Common/Pair.lean), [PairEcho](Common/PairEcho.lean) and [Epoch](Common/Epoch.lean) prove the diagonal memory law and the effects of the read and write particles. [Slots](Common/Slots.lean) shows why older writes do not corrupt a later read. [Reduction](Common/Reduction.lean) relates the logic circuit's halt pulses to the source machine for all times.
3. [Fabric](Common/Fabric.lean) composes local two-tick evolutions. [GateRealize](Common/GateRealize.lean) matches all the packet handovers. [GateWorld](Common/GateWorld.lean) reduces the remaining spatial separation to checked route data. The final applications in [453](Rule453/GateStrong.lean) and [461](Rule461/GateStrong.lean) discharge both hypotheses of the observation theorem. In particular, the results require no manual placement or noninterference argument.
4. [PhysicalSeed](Common/PhysicalSeed.lean) identifies the time-zero slice of the constructed trajectory with a picture determined by the finite input. [SeedList](Common/SeedList.lean) uses [FinitePattern](Common/FinitePattern.lean) to enumerate the **fixed** hardware once per host. For width b the state and scan lanes are empty by construction. Emit the enable, validity and last lanes directly, then use 2b bit tests for the payload. The theorem `sites_eq` proves equality with the general ten-lane list, including order. `CA.Loader.Smaller.packet_count` gives exactly b + 2 + popcount(left) + popcount(right) packets before drawing, each with seven entries. The theorem `draw_sites` identifies the result with the prescribed picture. The data definitions use at most `propext` and `Quot.sound`. The proof audits also allow `Classical.choice`. Both audits reject additional axioms.
5. [OneState](Common/OneState.lean) supplies a machine that moves right on blanks and halts on a one. The two examples prove different starts and opposite observer outcomes. The marked and blank inputs give 59,353 and 59,073 variable list entries respectively, before deduplication. Computing the fixed list by exhaustive enumeration of a square of side 2^161 + 1 remains impractical. The proofs use the equations of the encoder.

For a single pixel use `CA.Strong.cell` in [SeedList](Common/SeedList.lean). Its correctness theorem `cell_correct` and `draw_sites` identify the same plane. The startup delay is the least power of four strictly above 6b + 48. At width 8,071 the delay is 65,536 and the example has ⌊log₂ R⌋ = 193. The checker prints the evaluations under each host's `OneState` label. The tuples are in marked, blank order. The first reports width, start slot, radius exponent, the origin, a fixed live site and an outside site. The difference search runs by pair then lane, independently of the lane-major output order. The final tuple lists operation count, total operation length, program bits, unexpanded queue bits, left and right lengths, then left and right one counts.

The ordinary build includes all isolated port results. [Epoch](Common/Epoch.lean) proves the physical transaction under the condition that no two writes differ by a power of two, then derives the installed controller's common-residue case. [OneLine](Common/OneLine.lean) and [OnePort](OnePort.lean) serialize four fields at 48 and 24 slots per pair. [ThreeFields](Common/ThreeFields.lean) and [Scan](Common/Scan.lean) recover three fields and a trailing blank with a periodic probe. [NoLast](Common/NoLast.lean) proves the corresponding sweep and scan at the level of complete pairs. [Together](Common/Together.lean) puts the clock and these fields on one physical diagonal at 36 slots per pair with a 126-slot lag to the next write. These results assume scheduled input streams at an open port. Theorem H uses the complete installation with nine diagonals.

## The large finite tables

[generate.py](generate.py) builds the circuit [connections](netlist.py), assigns [positions and delays](layout.py), [clips routes](road.py) at device boundaries and memory crossings and builds a [spatial index](zones.py). The checker generates `HTable.lean` and `Atlas.lean` in each host's build directory. To inspect one set separately, run `python3 -B lean/Strong/generate.py 453 OUT`.

These are proposed certificates. Lean verifies the physical paths and the coverage and separation properties of the index. In each build the proof splits the spans into 22 independent batches and [joins them](Common/ZoneProof.lean) to cover all 2,097 spans. In [SeedBound](Common/SeedBound.lean), `pieces_ok` unfolds the list of all 66 pieces and checks each one separately in the kernel. The theorem `drawing` transfers the result to every span in the flattened list. Other numerical tables and proofs are included directly in the Lean sources. The dependency on the generator is for reproducing the data. Its correctness is unnecessary for trusting the final theorems.

For the worked example in Section 6.2, run `python3 -B lean/Strong/route_example.py DIR` with both builds in DIR. The script follows the request on link 755 and reply on link 734, checks the two crossings and all three span durations, and compares them to the generated tables. Without DIR it checks just the source and reconstructed routes. This is an explanatory cross-check outside the kernel proof.
