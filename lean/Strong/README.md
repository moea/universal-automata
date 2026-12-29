# Theorems H and H′ · Detecting halting from a finite start

Given a binary Turing machine, its initial state and a two-way infinite tape with finite support, compute a list of live sites on an otherwise dead plane. For each of rules 453 and 461, the origin is live at some time if and only if the machine halts. Exchanging the colours gives 1739 and 1227 respectively. In those rules list the dead sites on a live plane and test the origin for zero.

[Paper I](../../papers/finite-start/finite-start.pdf) uses **one list per host and memory design** for both schedules. The origin stays dark through both phases of the alternating background until the first halt signal. The 13-site terminal lights the origin ten ticks after nominal entry. This first hit is even, so watching every tick (**H′**) or only even ticks (**H**) gives the same answer. The construction needs no passive output tape or global termination. Both pairs occur among the 335 classes of the [Rule 54 bound](../Rule54/README.md).

| Host and exchange | Any tick (H′) | Even ticks (H) | Axiom checks |
|---|---|---|---|
| 453 and 1739 | [`anyTick453`, `anyTick1739`](Rule453/StrongPair.lean) | [`rule453`, `rule1739`](Rule453/StrongPair.lean) | [AuditStrong](Rule453/AuditStrong.lean) |
| 461 and 1227 | [`anyTick461`, `anyTick1227`](Rule461/StrongPair.lean) | [`rule461`, `rule1227`](Rule461/StrongPair.lean) | [AuditStrong](Rule461/AuditStrong.lean) |

The public statements above are in the namespace `CA.Strong`. All use `CA.AnyTick.sites` in the nine-diagonal installation. The [single-diagonal installation](#autonomous-installation) implements the same two tests with one memory port and two finite input lanes.

The same suffixes in `CA.SerialLine` identify the one-diagonal results. See [SerialPair for 453/1739](Rule453/SerialPair.lean) and [SerialPair for 461/1227](Rule461/SerialPair.lean). They use `CA.SerialLine.Planar.anySites` and have a [separate audit](Serial/SerialAudit.lean). All sixteen public statements explicitly name the numeric physical rule.

## Start with a point query

The fixed hardware fits in a square whose side is 2¹⁶¹ + 1. To see the encoder run without enumerating that square, check the one-state example in [§7.2](../../papers/finite-start/finite-start.pdf#page=19). From the repository root, with Python 3.10 or later and elan, use a new output directory.

```sh
elan toolchain install leanprover/lean4:v4.23.0
D="$PWD/finite-start-demo"
python3 -B lean/Strong/check.py --rule 453 --keep "$D"
```

The checker builds the required modules, prints the point query and checks the answer independently. To repeat just the query with this retained build, run

```sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.23.0 \
LEAN_PATH="$D/Rule453:$D/main/.lake/build/lib/lean:$D/upstream/.verify" \
lean -s65536 --stdin <<'LEAN'
import OneState
open CA.Strong.Example
#eval anyTickDifference
#check CA.AnyTick.cell_correct
LEAN
```

Read the result as `some (86, 9, (x,y), false, true)`. The point (x,y) belongs to the possible loader packet for pair 86 on lane 9. The initial cell there is dark on the marked input and live on the blank input. The final two bits describe **time zero**. The origin eventually lights on the marked input and stays dark forever on the blank one. The theorem `cell_correct` identifies the point query with the plane drawn by the common list.

## Reproduce

To check all four combinations of host and layout from the repository root, run

```sh
elan toolchain install leanprover/lean4:v4.23.0
python3 -B lean/Strong/check.py --jobs 4
python3 -B lean/Strong/check.py --serial --jobs 4
```

The [checker](check.py) uses the [same pinned archive and digest](../Rule54/check.py) as the Rule 54 check. It builds only the imported machine and compiler library and the common planar definitions before checking both physical constructions. The upstream collision witnesses and Rule 54 dynamics play no part in this reduction. The main Lake project uses a different Lean version.

- The first Python command checks the nine-diagonal constructions and the abstract serial controller. The second checks the complete one-diagonal installations. Each generates its own layout tables.
- Use `--source PATH` for an offline build from the pinned source archive or its upstream `lean/` directory. The digest is checked before compilation.
- Use `--rule 453` or `--rule 461` for one pair. Each includes its exchange.
- Use `--jobs 1` to reduce peak memory. The finite spatial checks take a substantial fraction of the build.
- Use `--keep DIR` with a new directory to keep generated sources and object files. A fresh build also keeps the prerequisites there.
- Use `--reuse BASE` with a trusted fresh build retained by this checker or by `lean/Rule54/check.py`. This checks the upstream source pin and trusts the existing prerequisite object files. It regenerates both hosts’ layouts and checks every local dependency of the selected results. With this option, `--keep DIR` stores the new host-specific outputs separately from BASE.

### Identifying a build

Each `--keep` directory contains a `Rule453/sources.json` or `Rule461/sources.json` file for every selected host. It records the host, colour exchange, layout, Lean toolchain, pinned machine revision and digest, roots and public declarations. The checker prints the SHA-256 digest of each manifest. Under `sources`, each selected `Strong` module has a selected path, direct imports and a SHA-256 hash. Paths are relative to `lean/Strong`, except for `generated/`, which denotes that host's output directory. These files describe the planned local graph. Check for the final verification message before treating a retained build as complete. They do not authenticate reused object files.

The [serial builder](Serial/build.py) checks the owning template and the replacement for every shadowed module. It rejects unexpected or missing replacements. The nine-diagonal build rejects duplicate module names. The checker reads the simple import headers in this project, then invokes Lean on each selected local module.

The [453](Rule453/Host.lean) and [461](Rule461/Host.lean) host modules supply scoped numerals for the common physical proofs. The public statements give the rule numbers explicitly. The two proofs use overlapping Lean module and declaration names. The [manifest](manifest.json) lists public targets and the expected one-state evaluations shared by both builds. The checker compiles [Common](Common) once per host with that host's modules and generated tables, in **separate** import paths. To import a result in a local lemma after a fresh retained build, choose one directory at a time. For example, use the following commands after replacing the directory name.

```sh
D="/absolute/path/to/retained-build"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.23.0
export LEAN_PATH="$D/Rule453:$D/main/.lake/build/lib/lean:$D/upstream/.verify"
lean -s65536 MyLemma.lean
```

Start the file with `import StrongPair` for nine lines or `import SerialPair` for one. The latter includes [SerialFinal](Serial/SerialFinal.lean) and its `CA.SerialLine.Planar` statements. Use `import SerialCount` for the size and support bounds. If you used `--reuse`, take the last two paths from BASE instead.

## Following the proof

1. [U15](Common/U15.lean) applies `Rule54Lean.U15Universal.universal_simulation` from the [pinned machine library](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/U15Universal.lean). The interpreter is the 15-state, two-symbol machine of Neary and Woods, [Table 16](https://dna.hamilton.ie/assets/dw/NearyWoods-FI09.pdf#page=17). The compiler takes gap zero. The unique missing instruction is state 9 on true (u₁₀ on b), as in the [pinned table](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/SourceMachine.lean#L98). The corresponding text on p. 123 names c. Each sweep implements one interpreter step. One source step can take many sweeps.
2. [Flight](Common/Flight.lean) proves that just these two hosts support the chosen particle and displacement among all 4096 rules. [Pair](Common/Pair.lean), [PairEcho](Common/PairEcho.lean) and [Epoch](Common/Epoch.lean) prove the diagonal memory law and the effects of the read and write particles. [Slots](Common/Slots.lean) shows why older writes do not corrupt a later read. [Reduction](Common/Reduction.lean) relates the logic circuit's halt pulses to the source machine for all times.
3. [Fabric](Common/Fabric.lean) composes local two-tick evolutions. [GateRealize](Common/GateRealize.lean) matches all the packet handovers. [GateWorld](Common/GateWorld.lean) reduces the remaining spatial separation to checked route data. The final applications in [453](Rule453/GateStrong.lean) and [461](Rule461/GateStrong.lean) discharge both hypotheses of the observation theorem. In particular, the results require no manual placement or noninterference argument.
4. [PhysicalSeed](Common/PhysicalSeed.lean) identifies the time-zero slice of the constructed trajectory with a picture determined by the finite input. [SeedList](Common/SeedList.lean) uses [FinitePattern](Common/FinitePattern.lean) to enumerate the **fixed** hardware once per host. For width b the state and scan lanes are empty by construction. Emit the enable, validity and last lanes directly, then use 2b bit tests for the payload. The theorem `sites_eq` proves equality with the general ten-lane list, including order. `CA.Loader.Smaller.packet_count` gives exactly b + 2 + popcount(left) + popcount(right) packets before drawing, each with seven entries. The theorem `draw_sites` identifies the result with the prescribed picture. The data definitions use at most `propext` and `Quot.sound`. The proof audits also allow `Classical.choice`. Both audits reject additional axioms.
5. [Interior](Common/Interior.lean) isolates the radius-42 diamond around the terminal. [Beacon](Common/Beacon.lean) verifies the idle cycle and all eleven pictures from nominal entry through tick ten. [Patch](Common/Patch.lean) and [RunBeacon](Common/RunBeacon.lean) justify replacing the terminal through first entry. [TerminalFacts](Common/TerminalFacts.lean) shares the stopping-time uniqueness proof and the translation, filtering, permutation and count lemmas between the two layouts. [AnyTick](Common/AnyTick.lean) implements the common finite encoder and its point query. [FirstHit](Common/FirstHit.lean) identifies the exact first hit from the number of moves of the compiled interpreter and deduces the even-tick result. Its `first_even` theorem states halting as a first hit at an even tick with every earlier tick dark. [DistinctPackets](Common/DistinctPackets.lean) proves that the reference and final lists have no repetitions and counts the variable live sites. Replacing the reference absorber (21 sites in 453, seven in 461) by the 13-site terminal removes eight sites in 453 and adds six in 461.
6. [OneState](Common/OneState.lean) supplies a machine that moves right on blanks and halts on a one. The two examples prove different starts and opposite observer outcomes. The marked and blank inputs give 59,353 and 59,073 variable list entries respectively, before and after the terminal change. Computing the fixed list by exhaustive enumeration of a square of side 2^161 + 1 remains impractical. The proofs use the equations of the encoder.

For both H and H′, query a single pixel with `CA.AnyTick.cell` in [AnyTick](Common/AnyTick.lean). The intermediate absorber layout has its own query `CA.Strong.cell` in [SeedList](Common/SeedList.lean). Both namespaces supply a `cell_correct` theorem. The startup delay is the least power of four strictly above 6b + 48. At width 8,071 the delay is 65,536 and the example has ⌊log₂ R⌋ = 193. The checker prints the evaluations under each host's `OneState` label. The tuples are in marked, blank order. The first reports width, start slot, radius exponent, the origin, a fixed live site and an outside site. The difference search runs by pair then lane, independently of the lane-major output order. For both the reference and final layouts the checker reconstructs the first differing coordinate at pair 86, lane 9 and checks both bits there. The final tuple lists operation count, total operation length, program bits, unexpanded queue bits, left and right lengths, then left and right one counts. The [OneState](Common/OneState.lean) theorems `operation_lengths` and `queue_lengths` check the decomposition of the 3,722 operation bits and the queue frames in §7.2 against the pinned compiler.

## A single diagonal

[SerialHandover](Common/SerialHandover.lean) proves `CA.SerialLine.Handover.universal` for both hosts. A finite startup train supplies the initial word and an enable pulse. A mark on the same line supplies the clock. Each later step is determined by the unread suffix of that train, the finite controller and the current memory plane. This intermediate result concerns the controller’s halt pin. Proposition 4 connects the physical port to the circuit and a fixed observation site.

- [Epoch](Common/Epoch.lean) proves the physical transaction when no two writes differ by a power of two and there is no probe at slot zero or during a write. The first missing validity after a nonempty word ends the sweep, so three fields suffice for each pair.
- [NoLast](Common/NoLast.lean) proves the pair transducer. [Serial](Common/Serial.lean) reads and emits individual bits, [SerialSlots](Common/SerialSlots.lean) assigns them to slots, and [SerialClock](Common/SerialClock.lean) decodes the two clock phases. Each field is computed as the matching field of the next triple arrives. Three sample intervals cost 36 slots. [SerialCompact](Common/SerialCompact.lean) holds the computed bit for six more slots in one register. The read-to-write lag is 42 slots. [SerialRegister](Common/SerialRegister.lean) packs the complete controller state into 22 bits (2,677,584 combinations) and proves that the update commutes with packing.
- [SerialTiming](Common/SerialTiming.lean) locates the reads and writes. For width b > 0, `CA.SerialLine.least` proves that the initial power of four is the least one strictly above 36b + 49, the offset of the first unused validity bit. [SerialFeedback](Common/SerialFeedback.lean) proves that the controller and loader issue exactly the candidate history, even between sweeps and after a halt. [SerialMachine](Common/SerialMachine.lean) removes the candidate history from the operational definition. The final handover proof uses [PortTrace](Common/PortTrace.lean) with a probe displacement of 10,000 and 512 uninterrupted physical ticks per ordinary interaction.
- Run `python3 -B lean/Strong/serial_example.py` to compare five logical echo traces to a tape interpreter, including the input and output triples of the worked right move in §8.1 and tests with stray replies after the first blank. This small experiment does not run the planar rule.

### Comparing the schedules

For sweep n let T be the starting power of two, doubled at each sweep. Number the fields from zero across the whole word, writing a for the field index. The last column measures the delay from reading a field to writing the same field of the next word.

| Schedule | Fields per pair | Slots per pair | Write slot | Read delay | Rewrite lag |
|---|---:|---:|---|---:|---:|
| [OneLine](Common/OneLine.lean) | 4 | 48 | T + 120(n + 1) + shift + 12a | T | 113 or 127 |
| [OnePort](OnePort.lean), [ThreeFields](Common/ThreeFields.lean) and [Scan](Common/Scan.lean) | 3 | 18 | T + 21(n + 1) + 6a | T | 21 |
| [Together](Common/Together.lean) | 3 | 36 | 2(T + 21(n + 1) + 6a) + 7 | 2T | 42 |

The first two rows describe data ports with a prescribed schedule. In the first, shift is 8 when T is 4 modulo 12 and 1 otherwise. The first T must be at least 64(120 + 48(b + 10)) for initial width b. In the second row the proof covers the initial validity of the silent suffix at index 3(b + 2n). The last row doubles the data gaps to make room for the clock on the same line. This is the schedule whose controller and feedback are verified in Section 8.

### Autonomous installation

[SerialFinal](Serial/SerialFinal.lean) takes just the source machine and its input. In the namespace `CA.SerialLine.Planar`, `even` and `even_dual` prove the two even-tick reductions. On the very same list `anySites`, the all-tick reductions are `any_tick` and `any_tick_dual`. Here too `first_even` quantifies over every earlier tick. If the compiled interpreter stops after n moves, `first_time` and `first_time_dual` give the first hit at tick 2(16 + 4TₙQ + 31916 · 2¹⁶⁰) + 10. The construction uses T₀ equal to the least power of four strictly above 36b + 49 for nonempty inputs, Tₙ = 2ⁿT₀ and Q = 2¹⁷⁶.

- [Logic](Serial/Logic.lean) proves the Boolean equations for the [circuit](serial_netlist.py) from the all-zero reset. Its `register_count` theorem identifies the 27 physical register pins with the direct representation of circuit state. These store six phase bits, one enable bit, 17 sweep bits, two timing flags and one holding bit. The abstract 22-bit bound uses mixed radices. A slot q takes the enable and reply for q and the initial data bit for q + 1. It sends the write pair and probe for q + 1 and reports a halt in q. The initial clock pair is fixed. No probe returns at slot zero.
- [CircuitRow](Serial/CircuitRow.lean) and [SerialPorts](Serial/SerialPorts.lean) connect the register and gate equations to the physical ports. [SerialAssembly](Serial/SerialAssembly.lean) applies the assembly theorem to the certified drawing. [SerialHardware](Serial/SerialHardware.lean) checks the installed devices by role. Its 657 devices comprise 27 registers, 314 combinational vetoes, one terminal and 315 forks.
- [SerialStart](Serial/SerialStart.lean) identifies the time-zero plane independently of the signal history. [SerialObserve](Serial/SerialObserve.lean) supplies the common list `anySites` and point query `cellAtAnyTick`. The intermediate absorber layout uses `sites` and `cell`. [SerialCount](Serial/SerialCount.lean) proves the distinct site counts and linear radius bounds.
- [SerialExample](Serial/SerialExample.lean) evaluates the two one-state inputs, with the [manifest](manifest.json) and an independent calculation checking the results. There are 59,346 and 59,066 variable sites. The starting power is 1,048,576. The first differing packet has field index 260 and leaves lane 1 in slot 2,100,320. The script checks its first site before and after the terminal change.
- [SerialAudit](Serial/SerialAudit.lean) checks the axiom sets. The [builder](Serial/build.py) generates a separate import tree for each host, including the tables, paths, contact checks and terminal geometry. The build compares the [Boolean graph](Serial/logic.py) with the checked-in Lean sources before kernel checking.

### Smaller checks

The Python test compares the three output pins against the slot model for all 30 interpreter entries in both clock phases. The [router](serial_routes.py) uses the same circuit on both hosts. Its 974 links cross the memory line twice, on the reply and on one arm of the write pair. Those two cuts give 976 spans. The [separate Lean check](serial_routes_check.py) verifies each span from its first to last contact, pairwise separation of the route segments for arbitrary signals, and [the memory contacts](SerialCuts.lean). These last checks cover the positions, orientations, signal numbers and times of all four leads and both sides of the two crossings, including the crossing windows.

To reproduce from the repository root, use a trusted retained build of **both** hosts from the current sources. With a fresh build, set `BASE` and `BUILD` to the same directory. For a build using `--reuse BASE --keep BUILD`, keep them separate.

```sh
python3 -B lean/Strong/serial_netlist.py
work=$(mktemp -d)
python3 -B lean/Strong/serial_routes.py "$work/routes"
python3 -B lean/Strong/serial_routes_check.py "$work/routes" --base "$BASE" --build "$BUILD"
```

These smaller checks can isolate routing errors. Use `check.py --serial` for the entire reduction, including startup, all subsequent slots and both observers.

## Resource bounds

Section 11 of Paper I distinguishes the memory left after loading, the rate during one word and the space occupied at tick zero. Both checker commands run [OptimalAudit](Common/OptimalAudit.lean). Each host audit also checks the concrete loader positions for its memory design.

| Result | Checked claims and scope |
|---|---|
| Proposition 7 | [MemoryLower](Common/MemoryLower.lean) gives a finite search for a halt signal after a finite input, rules out both exact clocks with bounded state, and proves the three-slot write bound. The selected bank’s validity line attains the maximum burst density for writes of one when gaps that are powers of two are excluded. The long-run density on a continuing computation tends to zero. |
| Proposition 8 | [SerialStride](Common/SerialStride.lean) proves a minimum of 12 slots per field for an eventually periodic clock that reads unaltered echoes and catches all sufficiently late powers of two. Fields have uniform spacing, arbitrarily long words are allowed, and gaps that are powers of two between writes of one are forbidden. The proof also requires either a fixed lag with doubling delays or the stated overlap condition. [FieldCount](Common/FieldCount.lean) proves the 36-slot result for distinct equal-length binary codewords for four pairs and an end symbol. |
| Proposition 9 | [RadiusModel](Common/RadiusModel.lean) measures sites of a drawn picture, ignoring list order and duplicates. [RadiusLower](Common/RadiusLower.lean) constructs a program that forces distinct pictures on a family of halting inputs. There are 2ⁿ pictures at input length 2n plus a fixed prefix cost. A radius R admits at most 1 + 2R(R + 1) varying bits on the plane and at most K(R + 1) on K fixed diagonals. |

The general computability arguments have two explicit premises. To pass from finite search to impossibility of a halting reduction, the source can run the complement of the bounded test on its own input. For the general radius bound the source can run bounded searches using the given total computable encoder. The paper explains why standard universal programs supply these premises. The two clock obstructions and the direct bounds on the concrete starts are unconditional.

[WidthLower](Common/WidthLower.lean) and [InputWidth](Common/InputWidth.lean) compute the exact initial width. A zero in a side list costs 28 queue bits and a one costs 48. [PlaneSpace](Common/PlaneSpace.lean) bounds a packet’s diagonal coordinates and tracks the enable packet through the change of terminal. [NineSpace](Common/NineSpace.lean) and [SerialSpace](Serial/SerialSpace.lean) prove linear radius in the side-list length for each fixed machine. At most ten and four diagonal coordinates respectively can vary. These counts concern the initial picture only. The matching lower bound is a worst-case statement in the total length of the explicit side lists for the interpreter and input convention of §11.3. Its proof needs the linear-size family of self-applications specified there.

## From a routing certificate to an orbit

Lemma 6 uses the following checks in both layouts.

| Check | Proof |
|---|---|
| Local orbit and matching | [Fabric](Common/Fabric.lean) packages each local two-tick equation and its initial bound as a `Part`. A `Pins` certificate identifies the arrivals and departures at positive times as unions over the same signal set. |
| A span reaches its endpoint | [HCompiler](Common/HCompiler.lean) verifies the instructions and durations. The packaged physical calculations give disjointness across handovers. [HScan](Common/HScan.lean) checks the other legs of the same link. |
| Separation of different links | [ZonesBase](Common/ZonesBase.lean) proves the tree-pruning rule. [Zones](Common/Zones.lean) combines it with the exclusive phase test. [HNetwork](Common/HNetwork.lean) joins the two separation checks. |
| Global orbit | In [Fabric](Common/Fabric.lean), `protect` separates components using shared space at distinct phases and `compose` combines `Pins` and pairwise `Apart`. For the one-line build [SerialFinal](Serial/SerialFinal.lean) discharges the Boolean equations in `pins` and derives `autonomous`. |

## The large finite tables for nine lines

[generate.py](generate.py) builds the circuit [connections](netlist.py), assigns [positions and delays](layout.py), [clips routes](road.py) at device boundaries and memory crossings and builds a [spatial index](zones.py). The checker generates `HTable.lean` and `Atlas.lean` in each host's build directory. To inspect one set separately, run `python3 -B lean/Strong/generate.py 453 OUT`.

These are proposed certificates. Lean verifies the physical paths and the coverage and separation properties of the index. In each build the proof splits the spans into 22 independent batches and [joins them](Common/ZoneProof.lean) to cover all 2,097 spans. In [SeedBound](Common/SeedBound.lean), `pieces_ok` unfolds the list of all 66 pieces and checks each one separately in the kernel. The theorem `drawing` transfers the result to every span in the flattened list. Other numerical tables and proofs are included directly in the Lean sources. The dependency on the generator is for reproducing the data. Its correctness is unnecessary for trusting the final theorems.

For the worked example in Section 6.2, run `python3 -B lean/Strong/route_example.py DIR` with both builds in DIR. The script follows the request on link 755 and reply on link 734, checks the two crossings and all three span durations, and compares them to the generated tables. Without DIR it checks just the source and reconstructed routes. This is an explanatory cross-check outside the kernel proof.

For the worked single-line drawing in §8.2 use `python3 -B lean/Strong/route_example.py --serial DIR` with a retained **serial** build of both hosts. It checks both memory crossings, the pruned rectangle subtree and the overlap of links 0 and 1 in phases 45072 and 30721. Omit DIR to reconstruct from source.
