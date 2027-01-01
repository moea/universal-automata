# Detecting halting from a finite start

[Wolfram](../../papers/README.md#reading-a-rule-number) rules 595 and 603 have Lean identifiers `453` and `461`. Their exchanges, 1087 and 1055, have identifiers `1739` and `1227`. The code blocks, commands and directory names use these Lean identifiers.

Given a binary Turing machine, its initial state and a two-way infinite tape with finite support, compute a list of live sites on an otherwise dead plane. For each of rules 595 and 603, the origin is live at some time if and only if the machine halts. Exchanging the colours gives 1087 and 1055 respectively. In those rules list the dead sites on a live plane and test the origin for zero.

[The finite-start article](../../papers/finite-start/finite-start.pdf) uses **one memory diagonal** for the clock and tape. Two finite input lanes supply an enable pulse and the initial word. Once loaded, the circuit runs autonomously. The [nine-line benchmark](#optional-nine-line-benchmark) gives a second implementation of the same reductions.

The origin stays dark through both phases of the alternating background until the first halt signal. The 13-site terminal lights the origin ten ticks after nominal entry. The first hit is even, so even sampling suffices on encoded starts. Both pairs occur among the 335 classes of the [Rule 54 bound](../Rule54/README.md).

The single-diagonal theorems below are in `CA.SerialLine`. They use `CA.SerialLine.Planar.anySites` and state the physical rule numbers explicitly. [SerialAudit](Serial/SerialAudit.lean) checks both the list definitions and the proofs.

| Host and exchange | Any tick | Even ticks |
|---|---|---|
| 595 and 1087 | [`anyTick453`, `anyTick1739`](Rule453/SerialPair.lean) | [`rule453`, `rule1739`](Rule453/SerialPair.lean) |
| 603 and 1055 | [`anyTick461`, `anyTick1227`](Rule461/SerialPair.lean) | [`rule461`, `rule1227`](Rule461/SerialPair.lean) |

- [Run a point query](#start-with-a-point-query) or [check both hosts](#reproduce).
- [Follow the proof](#following-the-proof) from the interpreter through the [autonomous installation](#autonomous-installation).
- [Import the combined library](#one-import-for-both-layouts) or use the optional [Mathlib proof of completeness](../Computability/README.md).

## Searching the entire plane

For every sufficiently large odd spacing `L`, search at any time and any
translate of the four horizontal offsets `0, L, 2L, 3L`. Require **1001**
in 595 and 603, or **0110** in 1087 and 1055. The gaps are unconstrained.
With `import Strong`, [`CA.Strong.marker_large`](Strong.lean) gives one
threshold for both hosts. For each host and spacing the same 13 entries
prefix every serial start. The first match is simultaneous with the first
origin hit. [`CA.Strong.marker_binary`](Strong.lean) handles serialized inputs.

[MarkerSupport](Serial/MarkerSupport.lean) bounds the reference circuit
by diagonal strips and controls parity outside the central rows.
[MarkerGeometry](Common/MarkerGeometry.lean) uses this parity to exclude
all odd ticks before detection. [MarkerOrbit](Serial/MarkerOrbit.lean)
keeps a distant copy of the receiver isolated. At an even tick the test
reduces to overlap after translating the copy back by `3L`.
[MarkerImpact](Serial/MarkerImpact.lean) checks the six even frames
from entry to the first overlap. [MarkerReduction](Serial/MarkerReduction.lean)
proves exact timing and excludes false matches forever without a halt.
The [Mathlib supplement](../Computability/Marker.lean) gives completeness
on arbitrary finite changes to either uniform background.

For a concrete spacing use **L = 2¹⁸⁰ + 1**. This numerical choice comes
from the written argument after Theorem 7.1. The Lean theorem gives a common
existential threshold. Run `python3 -B lean/Strong/route_example.py --serial`
to recompute the bounds, optionally supplying the retained serial build
directory to compare both route tables. The script encloses straight legs
by the endpoint ranges plus 11 and all other legs by the entry plus or
minus 2¹⁰⁶, as in [Guard.region](Rule453/GateGuard.lean). All 12,090
and 12,038 boxes have both absolute diagonal coordinates below 2¹⁴⁹.
The proof of [reference_support](Serial/MarkerSupport.lean) then allows
2¹⁷⁶ + 300. Another 20 covers the final shift and odd tick, and ten
times the resulting bound is strictly below L.

## Start with a point query

The one-state machine in [SerialExample](Serial/SerialExample.lean) halts immediately on a one under the head and moves right forever on blanks. The fixed hardware fits in a square of side 2¹⁶¹ + 1. A point query checks a single site of the initial picture without enumerating that square.

From the repository root, with Python 3.10 or later and elan, use a new output directory. For a quick test of the controller alone, [run the slot model](#a-single-diagonal) without a Lean build.

```sh
elan toolchain install leanprover/lean4:v4.23.0
D="$PWD/finite-start-demo"
python3 -B lean/Strong/check.py --serial --rule 453 --keep "$D"
```

The checker prints the evaluations and independently checks the coordinates and cell values. To repeat the query with the retained build, run

```sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.23.0 \
LEAN_PATH="$D/Rule453:$D/main/.lake/build/lib/lean:$D/upstream/.verify" \
lean -s65536 --stdin <<'LEAN'
import SerialExample
open CA.SerialLine.Planar.Example
#eval [sample true, sample false]
#eval difference
#check CA.SerialLine.Planar.cellAtAnyTick_correct
LEAN
```

The first output is `[(8071, 1048576, 59346), (8071, 1048576, 59066)]`. Each triple gives the word width, initial period and number of variable sites, first for a marked head and then for a blank head.

Read the second output as `some (260, 2100320, p, t, false, true, false, true)`. The coordinate `p` is in the reference layout and `t` is its translation in the final picture. Both queries give dark on the marked input and live on the blank input **at time zero**. These are loader cells. At the origin, the marked input eventually lights up and the blank one stays dark forever. The theorem `cellAtAnyTick_correct` identifies the final query with drawing the exact list.

### Locating the first differing packet

Each pair contributes three fields, in order of validity, left bit and right bit. The first difference is the right bit of pair 86, at zero-based field 3 × 86 + 2 = 260. The first power of four above 36 × 8,071 + 49 is 1,048,576. Only the blank input sends the corresponding packet on lane 1 at slot 2 × 1,048,576 + 48 + 12 × 260 = 2,100,320. [SerialPackets](Serial/SerialPackets.lean) places the packet and [SerialPacketCount](Serial/SerialPacketCount.lean) proves it lies outside the fixed square and is disjoint from all other packets.

### Checking the compiler counts

The compiler is common to both layouts. The benchmark module [OneState](Common/OneState.lean) proves the intermediate counts with `operation_lengths` and `queue_lengths`. For width b, [`CA.SerialLoader.packet_count`](Serial/SerialPacketCount.lean) gives one enable packet, b validity packets and one packet for each set bit on either side. Each packet has seven sites. The terminal replacement leaves these variable counts unchanged.

| Quantity | Marked | Blank |
|---|---:|---:|
| Number of operations | 28 | 28 |
| Total operation length | 3,722 | 3,722 |
| Program bits | 4,033 | 4,033 |
| Queue bits before tokenization | 120 | 80 |
| Left and right lengths | 8,071 and 236 | 8,071 and 156 |
| Left and right one counts | 286 and 120 | 286 and 80 |
| Variable packets, one diagonal | 8,478 | 8,438 |
| Variable sites, one diagonal | 59,346 | 59,066 |

The [bi-tag program](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/U15BiTag.lean) rotates a data symbol or processes a control followed by a data symbol. For this machine the symbol codes are $0^{10i+3}11$ for data $i=0,\ldots,3$, $0^{40(j+1)}$ for controls $j=0,\ldots,5$ and $0^{283}11$ for halt. An operation drops the first zero of its encoded output. The four rotations have lengths 4, 14, 24 and 34. The four pair operations for each successive control total 326, 601, 496, 781, 686 and 756 bits. Thus the operations occupy 76 + 3,646 bits.

The [program layout](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/U15Layout.lean#L36) assigns each operation of length $a$ a block with $a + 1$ zeros and ten ones. Appending three ones gives 3,722 + 11 × 28 + 3 program bits. Two bits per program bit plus five give the common left length b = 8,071. The queue codes have lengths 80, 5, 35 on the marked input and 40, 5, 35 on blanks. Replace each zero by `01` and keep the four ones single. The resulting right lengths are 2 × 120 − 4 and 2 × 80 − 4.

## Reproduce

To verify the full single-diagonal construction for both hosts, including their colour exchanges, run from the repository root with a new output directory.

```sh
elan toolchain install leanprover/lean4:v4.23.0
SERIAL="$PWD/finite-start-serial"
python3 -B lean/Strong/check.py --serial --jobs 4 --keep "$SERIAL"
```

Use **`--serial`** for the single diagonal. Omitting it selects the [nine-line benchmark](#optional-nine-line-benchmark). Each build generates its own layout tables. Omit `--keep` if you only want to verify the proofs.

The [checker](check.py) uses the [same pinned archive and digest](../Rule54/check.py) as the Rule 54 check. It builds only the imported machine and compiler library and the common planar definitions before checking the selected physical construction. The upstream collision witnesses and Rule 54 dynamics play no part in this reduction. The main Lake project uses a different Lean version.

- Use `--source PATH` for an offline build from the pinned source archive or its upstream `lean/` directory. The digest is checked before compilation.
- Use `--rule 453` or `--rule 461` for one pair. Each includes its exchange.
- Use `--jobs 1` to reduce peak memory. The finite spatial checks take a substantial fraction of the build.
- Use `--keep DIR` with a new directory to keep generated sources and object files. A fresh build also keeps the prerequisites there.
- Use `--reuse BASE` with a trusted fresh build retained by this checker or by `lean/Rule54/check.py`. This checks the upstream source pin and trusts the existing prerequisite object files. It regenerates the selected layouts and checks every local dependency of the selected results. With this option, `--keep DIR` stores the new host-specific outputs separately from BASE.

### Verify both layouts and the occurrence tests

To reproduce the article and [finite-start supplement](../../papers/finite-start/supplement.pdf) together, start at the repository root. Set `MATHLIB` to the absolute path of the [prepared Mathlib checkout](../Computability/README.md#run-the-checks). The serial route replay supplies the numerical clearance bounds for the four-site test.

```sh
cd lean
BUILD_DIR="$(mktemp -d)"
python3 -B Strong/check.py --serial --keep "$BUILD_DIR/one"
python3 -B Strong/route_example.py --serial "$BUILD_DIR/one"
python3 -B Strong/check.py --keep "$BUILD_DIR/nine"
python3 -B Strong/library.py --nine "$BUILD_DIR/nine" --serial "$BUILD_DIR/one" --keep "$BUILD_DIR/lib"
python3 -B Computability/check.py --mathlib "$MATHLIB" --strong "$BUILD_DIR/lib"
python3 -B Rule54/check.py
```

### Identifying a build

The [source map](../../papers/finite-start/builds.md) lists the selected module for each indexed result in the four environments. [HitTimes](Common/HitTimes.lean) shares the first-hit, even-time and colour-exchange arguments between both layouts.

The serial [contact generator](Serial/physical.py) uses one `ContactLayout`
for the sizes of the station, lane and bank index types and the start
of each address range. It instantiates those parameters in the common
Lean definitions and lemmas. [build.py](Serial/build.py) checks which
source each generated module replaces. The generated proofs are checked
by Lean for each host.

Each `--keep` directory contains a `Rule453/sources.json` or `Rule461/sources.json` file for every selected host. It records the host, colour exchange, layout, Lean toolchain, pinned machine revision and digest, roots and public declarations. The checker prints the SHA-256 digest of each manifest. Under `sources`, each selected `Strong` module has a selected path, direct imports and a SHA-256 hash. Paths are relative to `lean/Strong`, except for `generated/`, which denotes that host's output directory. These files describe the planned local graph. Check for the final verification message before treating a retained build as complete. They do not authenticate reused object files.

The [serial builder](Serial/build.py) checks the owning template and the replacement for every shadowed module. It rejects unexpected or missing replacements. The [physical assembly generator](Serial/physical.py) also checks each declaration boundary and the expected number of occurrences of each fragment it replaces. The nine-diagonal build rejects duplicate module names. The checker reads the simple import headers in this project, then invokes Lean on each selected local module.

The [595](Rule453/Host.lean) and [603](Rule461/Host.lean) host modules supply scoped numerals for the common physical proofs. The public statements give the rule numbers explicitly. The two proofs use overlapping Lean module and declaration names. The [manifest](manifest.json) lists public targets and the expected one-state evaluations shared by both builds. The checker compiles [Common](Common) once per host with that host's modules and generated tables, in **separate** import paths. These paths are needed to work with the raw certificates and run the examples. For a client of all four reductions, use [the merged library](#one-import-for-both-layouts). To inspect a raw build, select one directory as follows.

```sh
D="$SERIAL"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.23.0
export LEAN_PATH="$D/Rule453:$D/main/.lake/build/lib/lean:$D/upstream/.verify"
lean -s65536 MyLemma.lean
```

Begin `MyLemma.lean` with `import SerialPair` for the single diagonal. This includes [SerialFinal](Serial/SerialFinal.lean) and its `CA.SerialLine.Planar` statements. Use `import SerialCount` for the size and support bounds. If you used `--reuse`, take the last two paths from BASE instead.

## One import for both layouts

[Strong.lean](Strong.lean) combines both hosts, both memory layouts and
their colour exchanges in one Lean 4.23.0 library. From the repository root,
build into an unused directory and check the [example client](Client.lean).

```sh
LIB="$PWD/lean/Strong/.lake/build/lib/lean"
python3 -B lean/Strong/library.py --keep "$LIB"
ELAN_TOOLCHAIN=leanprover/lean4:v4.23.0 LEAN_PATH="$LIB" lean -s262144 lean/Strong/Client.lean
```

If you already have the [serial build](#reproduce) and [benchmark build](#optional-nine-line-benchmark), give `library.py` the
additional arguments `--nine "$NINE" --serial "$SERIAL"`. When both builds
reused prerequisites, also give `--reuse "$BASE"` for that directory.
The finished library only needs its own directory on `LEAN_PATH`.

```lean
import Strong
open CA CA.Gate CA.Strong Rule54Lean Tag SourceMachine

example {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape) :
    (∃ t, run 453 t (draw (sites .serial .r453 M z)) 0 0 = true) ↔
    (∃ t, run 1227 (2*t) (neg (draw (sites .serial .r461 M z))) 0 0 = false) :=
  (correct .serial .r453 M z).anyTick.symm.trans (correct .serial .r461 M z).evenDual
```

`correct` takes the machine table, state and tape. `binary` takes any bit
string in the [shared instance format](../Rule54/InstanceBinary.lean).
A malformed string selects a machine that moves right forever. This matters
because the empty background itself goes live on odd ticks.

The [builder](library.py) shares modules only if their sources and all
local dependencies agree across the four builds. [Link.lean](Link.lean)
collects the dependencies of the public reductions, renames the remaining
private declarations and asks Lean's kernel to check them again. The client
then checks the combined axiom sets. The raw builds retain the executable
code for the [point queries](#start-with-a-point-query). The library exposes `sites` and
`binarySites` as noncomputable definitions because kernel replay transfers
terms without executable code.

### Optional computability proof

The [Mathlib supplement](../Computability/README.md) proves that the exact
binary encoder is primitive recursive for both layouts. Its
[`complete_for`](../Computability/Reductions.lean) uses the single diagonal
to prove both origin tests complete for the computably enumerable sets
under computable many-one reductions. The predicates accept arbitrary
finite lists of sites. The two schedules can differ on lists outside the
image of the encoder. Use `import Computability.Strong` for these results
and the physical proofs. See the [build instructions](../Computability/README.md#run-the-checks).

## Searching arbitrary finite lists

The [Joint audit](../Rule54/kernel/Audit.lean) checks two algorithms for finite starts. Run `python3 -B lean/Rule54/check.py --jobs 3` from the repository root. This build includes the confinement counts and reuses [FiniteRepeat](Common/FiniteRepeat.lean) from the memory lower bound.

- [FiniteOrbit](../Rule54/FiniteOrbit.lean) evaluates a cell using its backward cone. For any list of exceptions, `scan r b s stride N` tests the opposite of the initial background at the origin at the first N observation times, beginning with tick zero. Use stride 1 or 2. The theorem `semidecide` characterizes success for some budget. A negative answer at a finite budget only excludes those observations.
- [GridDecision](../Rule54/GridDecision.lean) decides the entire infinite-time question for the [804 confined classes](../Rule54/Diamond.lean). The procedure takes a list of exceptions, a background bit, an arbitrary finite pattern and an affine spacetime grid. The [grid solver](../Rule54/GridCarry.lean) includes negative coefficients and dependent generators. Its cost and the number of possible frames can be large.

The theorem `Detector.Counts.Diamond.source_decider` converts a proposed halting reduction to a Boolean decision algorithm. The corollary `not_strong` takes source undecidability and effective composition with the grid checker as hypotheses. The effectiveness of the grid algorithm and the logspace analysis of the variable-machine encoder are in [the article](../../papers/finite-start/finite-start.pdf).

## Following the proof

1. [U15](Common/U15.lean) applies `Rule54Lean.U15Universal.universal_simulation` from the [pinned machine library](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/U15Universal.lean). The interpreter is the 15-state, two-symbol machine of Neary and Woods, [Table 16](https://dna.hamilton.ie/assets/dw/NearyWoods-FI09.pdf#page=17). The compiler takes gap zero. The unique missing instruction is state 9 on true (u₁₀ on b), as in the [pinned table](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/SourceMachine.lean#L98). The corresponding text on p. 123 names c. Each sweep implements one interpreter step. One source step can take many sweeps.
2. [Flight](Common/Flight.lean) proves that just these two hosts support the chosen particle and displacement among all 4096 rules. [Pair](Common/Pair.lean), [PairEcho](Common/PairEcho.lean) and [Epoch](Common/Epoch.lean) prove the diagonal memory law and the effects of the read and write particles. [Slots](Common/Slots.lean) shows why older writes do not corrupt a later read.
3. [SerialPulse](Serial/SerialPulse.lean) relates the controller’s alarm to the source machine. [SerialStart](Serial/SerialStart.lean) identifies the initial plane, [SerialPackets](Serial/SerialPackets.lean) enumerates the variable packets and [SerialObserve](Serial/SerialObserve.lean) joins them to the fixed list. The [autonomous installation](#autonomous-installation) closes the circuit and proves the observation theorems.
4. [Interior](Common/Interior.lean) isolates the radius-42 diamond around the terminal. [Beacon](Common/Beacon.lean) verifies the idle cycle and all eleven pictures from nominal entry through tick ten. The serial builder specializes the interior proof, [Patch](Common/Patch.lean) and [RunBeacon](Common/RunBeacon.lean) to justify replacing the terminal through first entry. [TerminalFacts](Common/TerminalFacts.lean) shares the stopping-time uniqueness proof and the translation, filtering, permutation and count lemmas between layouts. [SerialCount](Serial/SerialCount.lean) proves that the lists have no repetitions. Replacing the reference absorber (21 sites in 595, seven in 603) by the 13-site terminal removes eight sites in 595 and adds six in 603.

## A single diagonal

Run `python3 -B lean/Strong/serial_example.py` to compare five logical echo traces to a tape interpreter, including a worked right move and tests with stray replies after the first blank. This small experiment runs the slot model without simulating physical cells.

[SerialHandover](Common/SerialHandover.lean) proves `CA.SerialLine.Handover.universal` for both hosts. A finite startup train supplies the initial word and an enable pulse. A mark on the same line supplies the clock. Each later step is determined by the unread suffix of that train, the finite controller and the current memory plane. This intermediate result concerns the controller’s halt pin. [SerialFinal](Serial/SerialFinal.lean) connects the physical port to the circuit and a fixed observation site.

- [Epoch](Common/Epoch.lean) proves the physical transaction when no two writes differ by a power of two and there is no probe at slot zero or during a write. The first missing validity after a nonempty word ends the sweep, so three fields suffice for each pair.
- [NoLast](Common/NoLast.lean) proves the pair transducer. [Serial](Common/Serial.lean) reads and emits individual bits, [SerialSlots](Common/SerialSlots.lean) assigns them to slots, and [SerialClock](Common/SerialClock.lean) decodes the two clock phases. Each field is computed as the matching field of the next triple arrives. Three sample intervals cost 36 slots. [SerialCompact](Common/SerialCompact.lean) holds the computed bit for six more slots in one register. The read-to-write lag is 42 slots. [SerialRegister](Common/SerialRegister.lean) packs the complete controller state into 22 bits (2,677,584 combinations) and proves that the update commutes with packing.
- [SerialTiming](Common/SerialTiming.lean) locates the reads and writes. For width b > 0, `CA.SerialLine.least` proves that the initial power of four is the least one strictly above 36b + 49, the offset of the first unused validity bit. [SerialFeedback](Common/SerialFeedback.lean) proves that the controller and loader issue exactly the candidate history, even between sweeps and after a halt. [SerialMachine](Common/SerialMachine.lean) removes the candidate history from the operational definition. The final handover proof uses [PortTrace](Common/PortTrace.lean) with a probe displacement of 10,000 and 512 uninterrupted physical ticks per ordinary interaction. The [lead coordinates](Common/PortLeads.lean) place the write site at (20, 20), so the detector offset (10126, 9876) becomes (10146, 9896) in [Handover.pixel](Common/SerialHandover.lean).

### Autonomous installation

[SerialFinal](Serial/SerialFinal.lean) takes just the source machine and its input. In the namespace `CA.SerialLine.Planar`, `even` and `even_dual` prove the two even-tick reductions. On the very same list `anySites`, the all-tick reductions are `any_tick` and `any_tick_dual`. The theorem `first_even` quantifies over every earlier tick. If the compiled interpreter stops after n moves, `first_time` and `first_time_dual` give the first hit at tick 2(16 + 4TₙQ + 31916 · 2¹⁶⁰) + 10. The construction uses T₀ equal to the least power of four strictly above 36b + 49 for nonempty inputs, Tₙ = 2ⁿT₀ and Q = 2¹⁷⁶.

- [Logic](Serial/Logic.lean) proves the Boolean equations for the [circuit](serial_netlist.py) from the all-zero reset. Its `register_count` theorem identifies the 27 physical register pins with the direct representation of circuit state. These store six phase bits, one enable bit, 17 sweep bits, two timing flags and one holding bit. The abstract 22-bit bound uses mixed radices. A slot q takes the enable and reply for q and the initial data bit for q + 1. It sends the write pair and probe for q + 1 and reports a halt in q. The initial clock pair is fixed. No probe returns at slot zero.
- [CircuitRow](Serial/CircuitRow.lean) and [SerialPorts](Serial/SerialPorts.lean) connect the register and gate equations to the physical ports. [SerialAssembly](Serial/SerialAssembly.lean) applies the assembly theorem to the certified drawing. [SerialHardware](Serial/SerialHardware.lean) checks the installed devices by role. Its 657 panel devices comprise 27 registers, 314 combinational vetoes, one terminal and 315 forks.
- [SerialStart](Serial/SerialStart.lean) identifies the time-zero plane independently of the signal history. [SerialObserve](Serial/SerialObserve.lean) supplies the common list `anySites` and point query `cellAtAnyTick`. The intermediate absorber layout uses `sites` and `cell`. [SerialCount](Serial/SerialCount.lean) proves the distinct site counts and linear radius bounds.
- [SerialAudit](Serial/SerialAudit.lean) checks the axiom sets. The encoders use at most `propext` and `Quot.sound`. Proofs may also use `Classical.choice`. Both checks reject additional axioms. The [builder](Serial/build.py) generates a separate import tree for each host, including the tables, paths, contact checks and terminal geometry. The build compares the [Boolean graph](Serial/logic.py) with the checked-in Lean sources before kernel checking.

#### The six signals of the controller

The article defines the controller in §5, and Appendix E.1 of its [supplement](../../papers/finite-start/supplement.pdf#page=14) prints the netlist. Run `python3 -B papers/finite-start/controller.py` from the repository root to compare both with `LogicTable.lean`.

At each command [`Ready`](Serial/LogicBoundary.lean#L18) relates the active registers to the sweep state and clears the holding bit. The [query schedule](Common/Together.lean#L30) probes in phases 3, 4, 5 and 8 even after the stop latch is set. The latch prevents a second alarm or another instruction launch.

Read [`Logic.outputs`](Serial/Logic.lean#L149) and [`PinsAt`](Serial/SerialAssembly.lean#L18) in the same order. Every signal is measured in slot $q$ at its source.

| Signal | Meaning | Slot at the memory port, if applicable |
|---|---|---|
| 29 | Enable pulse at $2T_0$ | — |
| 30 | Initial word from the loader | $q+1$ |
| 31 | Raw reply, zero when no probe was requested | $q$ |
| 42 | Probe request | $q+1$ |
| 85 | Halt pulse to the terminal | — |
| 345 | Write request including the loader contribution | $q+1$ |

[`pins`](Serial/SerialFinal.lean#L16) proves [`PinsOK`](Serial/SerialAssembly.lean#L28), the six equations for every slot. [`installed`](Serial/SerialAssembly.lean#L31) uses the five loader and port equations to establish the autonomous orbit. [`alarm_wire`](Serial/SerialObserve.lean#L59) uses signal 85 for the observation. [`initialized`](Serial/SerialStart.lean#L28) identifies the physical seed without running the controller. The [source map](../../papers/finite-start/builds.md) links the One columns to the serial generators.

### How the two controllers use the same station proof

A station index specifies a physical position. A signal index also accounts for the external inputs, which occupy no station. For example, the first combinational veto in the serial panel is station 29, and its output is signal 32.

| Layout | Register stations | External signals | Veto stations | Veto outputs | Alarm signal |
|---|---:|---:|---:|---:|---:|
| [One line](Serial/StationLayout.lean) | 2–28 | 29–31 | 29–342 | 32–345 | 85 |
| [Nine lines](Common/StationLayout.lean) | 2–47 | 48–66 | 48–666 | 67–685 | 165 |

In [StationSpec](Common/StationSpec.lean), `StationSpec.model_law` proves the signal equation for every station from the constants, register reset and update, and veto equations. Station 0 generates the clock, station 1 receives the alarm and the stations after the vetoes duplicate signals. Each layout proves `Run.laws` for its own controller. [GatePanel](Common/GatePanel.lean) checks every slot and splitter entry in `table_valid` and applies the common proof to the entire row. All four audits include these three declarations.

For the serial panel, [physical.py](Serial/physical.py) generates only the slot and signal pairs in `GateTable`. The two layouts use the same panel, aggregation, guard and startup proofs for a given host. The serial builder still specializes modules for the external ports, wiring and clearance checks. As with the host-specific geometry, select the intended import tree before using a declaration.

### Comparing the schedules

For sweep n let T be the starting power of two, doubled at each sweep. Number the fields from zero across the whole word, writing a for the field index. The last column measures the delay from reading a field to writing the same field of the next word.

| Schedule | Fields per pair | Slots per pair | Write slot | Read delay | Rewrite lag |
|---|---:|---:|---|---:|---:|
| [OneLine](Common/OneLine.lean) | 4 | 48 | T + 120(n + 1) + shift + 12a | T | 113 or 127 |
| [OnePort](OnePort.lean), [ThreeFields](Common/ThreeFields.lean) and [Scan](Common/Scan.lean) | 3 | 18 | T + 21(n + 1) + 6a | T | 21 |
| [Together](Common/Together.lean) | 3 | 36 | 2(T + 21(n + 1) + 6a) + 7 | 2T | 42 |

The first two rows describe data ports with a prescribed schedule. In the first, shift is 8 when T is 4 modulo 12 and 1 otherwise. The first T must be at least 64(120 + 48(b + 10)) for initial width b. In the second row the proof covers the initial validity of the silent suffix at index 3(b + 2n). The last row doubles the data gaps to make room for the clock on the same line. The autonomous installation uses this last schedule.

### Smaller checks

The Python test compares the three output pins against the slot model for all 30 interpreter entries in both clock phases. The [router](serial_routes.py) uses the same circuit on both hosts. Its 974 links cross the memory line twice, on the reply and on one arm of the write pair. Those two cuts give 976 spans. The separation proof groups 31 table pieces into 11 batches. The [separate Lean check](serial_routes_check.py) verifies each span from its first to last contact, pairwise separation of the route segments for arbitrary signals, and [the memory contacts](SerialCuts.lean). These last checks cover the positions, orientations, signal numbers and times of all four leads and both sides of the two crossings, including the crossing windows.

To reproduce from the repository root, use a trusted retained build of **both** hosts from the current sources. For the [fresh serial build](#reproduce), set `BASE="$SERIAL"` and `BUILD="$SERIAL"`. For a build using `--reuse BASE --keep BUILD`, keep them separate.

```sh
python3 -B lean/Strong/serial_netlist.py
work=$(mktemp -d)
python3 -B lean/Strong/serial_routes.py "$work/routes"
python3 -B lean/Strong/serial_routes_check.py "$work/routes" --base "$BASE" --build "$BUILD"
```

For the routes of the [second controller](#the-second-controller-a-first-hit-at-a-polynomial-tick), give `--zone` to both scripts. The check then uses [ZoneCuts](ZoneCuts.lean) for the contacts at the memory. It stops before Lean starts if the tables belong to the other layout.

```sh
python3 -B lean/Strong/serial_routes.py "$work/zone-routes" --zone
python3 -B lean/Strong/serial_routes_check.py "$work/zone-routes" --zone --base "$BASE" --build "$BUILD"
```

These smaller checks can isolate routing errors. Use `check.py --serial` for the entire reduction, including startup, all subsequent slots and both observers.

### Reading the history back, and reusing a delay

[PairDecode](Common/PairDecode.lean) defines `decodeBit`, which peels the oldest remaining clock pulse off a diagonal. `CA.Diagonal.Pair.Echo.decode_field` proves that on the painted line `field k L t` it returns the parity of the writes in every started slot, and `field_top` and `field_beyond` locate the last live diagonal site at `t+1`. For both hosts, `CA.Echo.Port.decode_execute` applies this to the plane that `execute` produces from real write and probe particles under `AllowedGap`, using `exact_execution_gap`: the diagonal returns `W m` for every slot `m ≤ n`. These statements concern one memory line alone. The corresponding statement for the installed machine at the first hit is in `SerialDecode`, below.

[DelayReuse](Common/DelayReuse.lean) is pure integer arithmetic. `CA.Echo.Reuse.reuse_read` and `reuse_write` show that one power-of-two delay serves several generations of a word when the lag is 1, 2, 5 or 7 modulo twelve, and `between_pows` is the separation step for a dominant long delay. Both modules are imported and audited by [SerialAudit](Serial/SerialAudit.lean).

[SerialDecode](Serial/SerialDecode.lean) carries the decoder to the installed machine. `CA.AnyTick.memory_only` shows that no station, loader lane or route leg has a live site on the memory diagonal, `moved_quiet` that the memory part is the painted line at the phase of the first hit, and `after_entry` that the patched orbit equals the reference orbit there. `CA.SerialLine.Planar.decode_at_hit`, `age_at_hit`, `decode_first` and `decode_row` then read the write history, the age, `T₀` and every frame off the plane at the first hit, with `decode_marked` for the four-site start and `decode_dual` for the exchanged rules.

[SourceValue](Common/SourceValue.lean) goes back to the source machine through the pinned compiler. `Stream15.Value.halt_form` writes out the configuration in which U15 stops, `tape_at_halt` reads the source tape on both sides of the head from the halting frame, and `lost` exhibits two runs with different source states and one halting configuration. `CA.SerialLine.Planar.decode_tape` composes everything into one map from the memory diagonal to the source tape. The decoder definitions are in the audit's list of data, whose axioms must be `propext` and `Quot.sound` alone.

[Quiescent](Common/Quiescent.lean) treats rules that fix the dead plane and give birth on one neighbour: `shadow` for all of them, `arrival` and `ever_live` for the 64 with every birth entry on, and `closed` for the whole orbit of key 62 (Wolfram 460).

[ZoneTiming](Common/ZoneTiming.lean) is integer arithmetic for a controller that keeps one delay inside zones cut out by the clock echoes: `herald`, `park_first`, `park_old`, `stop_first`, `zone_echo` and `alternate_read`.

The modules below verify the zone controller at the level of slots. [Zone](Zone) builds it from gates and installs it on the plane, as the next section describes.

- [ZoneSchedule](Common/ZoneSchedule.lean) defines the slots of one zone and proves that the next zone inherits the invariant, `good_next`.
- [ZoneStream](Common/ZoneStream.lean) defines the prescribed write stream `WP` from the frames of the interpreter and classifies the writes that a slot of a zone can hear, `contrib`.
- [ZoneEcho](Common/ZoneEcho.lean), [ZoneHerald](Common/ZoneHerald.lean) and [ZoneData](Common/ZoneData.lean) compute the echo of the prescribed stream in every slot that the controller uses: `hear_clock`, `hear_park`, `hear_stop`, `no_false_herald`, `hear_herald`, `hear_data`, `hear_parked`.
- [ZoneControl](Common/ZoneControl.lean) is the controller, the device `Dev` with its step `Dev.next`, its run `runDev` and its pins. Every register is a `Bool` or a `Fin`, and the write of a slot is decided in the slot before from the registers alone.
- [ZoneRun](Common/ZoneRun.lean), [ZoneSegments](Common/ZoneSegments.lean), [ZoneChain](Common/ZoneChain.lean) and [ZoneClosed](Common/ZoneClosed.lean) follow the controller on the replies of the port from one restart of the interpreter to the next.
- [ZoneTheorem](Common/ZoneTheorem.lean) has the results: `feedback`, `closed_loop`, `admissible`, `physical`, `alarm_iff`, `halt_bound`, and `zone_controller`, which collects them. The alarm slot after `m` moves is below `2^(J0+1) + 2^27·m²`.
- [ZoneDevice](Common/ZoneDevice.lean) states the pins on the port, `device_on_port`, bounded halting at the level of slots, `within`, and the equivalence with halting of any binary source machine, `zone_universal`. `s0_empty` and `choose_a0_3` give first zones for which every register is empty at the start.

An earlier variant of the controller is run as a program in [zone_controller.py](../../data/search/zone_controller.py).

### The second controller: a first hit at a polynomial tick

Theorem 10.5 of the paper uses a second installation on the same diagonal, with its own gates, routes and initial list. The installation of Theorem 1.2 is unchanged beside it. `check.py --serial` builds both. To build only the second, use a new output directory:

```sh
python3 -B lean/Strong/check.py --serial --controller zone --jobs 3 --keep <new directory>
python3 -B lean/Strong/zone_netlist.py
```

The second command compares the netlist with a reference program and needs no Lean. The build has 1510 devices (729 vetoes, 50 registers, 730 forks and the receiver) and 2242 links, of which 442 and 2240 cross the diagonal. The generator is shared with the first controller and takes its parameters from [design.py](Serial/design.py). [ZoneCuts](ZoneCuts.lean) checks its contacts at the memory, as [SerialCuts](SerialCuts.lean) does for the first.

- [logic.py](Zone/logic.py) writes the gate tables. [ZoneLogicRegs](Zone/ZoneLogicRegs.lean) and [ZoneLogicCount](Zone/ZoneLogicCount.lean) compare them with `Dev.next`, and [ZoneLogicLatch](Zone/ZoneLogicLatch.lean) concludes that the gates follow the device for every state and input: `latched`, `outs`.
- [ZonePulse](Zone/ZonePulse.lean) chooses the first zone from the length of the first word. [ZoneLoader](Zone/ZoneLoader.lean) and [ZoneStart](Zone/ZoneStart.lean) load the clock, the two park pulses, the word and the enable pulse.
- [ZoneAssembly](Zone/ZoneAssembly.lean), [ZoneObserve](Zone/ZoneObserve.lean) and [ZoneFinal](Zone/ZoneFinal.lean) install the circuit and read the origin: `reduction`, `any_tick`, `first_time`, `first_even`, `time_bound`.
- [U15Time](Common/U15Time.lean) and [SourceTime](Common/SourceTime.lean) bound the moves of U15 by the steps of the source machine, `Stream15.Moves.moves`.
- [ZoneTime](Zone/ZoneTime.lean) has the bounds of Theorem 10.5, `polynomial_hit`, `polynomial_marker` and `start_bound`, and the equivalence used in Corollary 10.6, `time_limit`. [Rule453/ZonePair](Rule453/ZonePair.lean) and [Rule461/ZonePair](Rule461/ZonePair.lean) state them for each host and its colour exchange. [ZoneAudit](Zone/ZoneAudit.lean) audits them.

The logspace bound for the printer of the new list and the membership half of Corollary 10.6 are written proofs in the paper. The decoder of `SerialDecode` is not restated for this installation, and the merged library does not include it.

## Resource bounds

Appendix D of the [supplement](../../papers/finite-start/supplement.pdf#page=11) gives the finite-memory and write-rate bounds, the least field spacing and lower bounds for the radius of the initial picture. Both checker commands run [OptimalAudit](Common/OptimalAudit.lean). Each host audit also checks the concrete loader positions for its memory design.

| Result | Checked claims and scope |
|---|---|
| Memory and burst density | [MemoryLower](Common/MemoryLower.lean) gives a finite search for a halt signal after a finite input, rules out both exact clocks with bounded state, and proves the three-slot write bound. The selected bank’s validity line attains the maximum burst density for writes of one when gaps that are powers of two are excluded. The long-run density on a continuing computation tends to zero. |
| Serial throughput | [SerialStride](Common/SerialStride.lean) proves a minimum of 12 slots per field for an eventually periodic clock that reads unaltered echoes and catches all sufficiently late powers of two. Fields have uniform spacing, arbitrarily long words are allowed, and gaps that are powers of two between writes of one are forbidden. The proof also requires either a fixed lag with doubling delays or the stated overlap condition. [FieldCount](Common/FieldCount.lean) proves the 36-slot result for distinct equal-length binary codewords for four pairs and an end symbol. |
| Initial radius | [RadiusModel](Common/RadiusModel.lean) measures sites of a drawn picture, ignoring list order and duplicates. [RadiusLower](Common/RadiusLower.lean) constructs a program that forces distinct pictures on a family of halting inputs. There are 2ⁿ pictures at input length 2n plus a fixed prefix cost. A radius R admits at most 1 + 2R(R + 1) varying bits on the plane and at most K(R + 1) on K fixed diagonals. |

The general lower bounds have two explicit program premises. To pass from finite search to impossibility of a halting reduction, the source can run the complement of the bounded test on its own input. For the general radius bound the source can run bounded searches using the given total computable encoder. The paper explains why standard universal programs supply these premises. The two clock obstructions and the direct bounds on the concrete starts are unconditional.

[WidthLower](Common/WidthLower.lean) and [InputWidth](Common/InputWidth.lean) compute the exact initial width. A zero in a side list costs 28 queue bits and a one costs 48. [PlaneSpace](Common/PlaneSpace.lean) bounds a packet’s diagonal coordinates and tracks the enable packet through the change of terminal. [SerialSpace](Serial/SerialSpace.lean) and [NineSpace](Common/NineSpace.lean) prove linear radius in the side-list length for each fixed machine. In the serial installation the two input lanes allow four diagonal coordinates to vary. The benchmark allows ten. These counts concern the initial picture only. The matching lower bound is a worst-case statement in the total length of the explicit side lists for the interpreter and input convention in the finite-start paper. Its proof needs the stated linear-size family of self-applications.

## From a routing certificate to an orbit

The following checks turn routed spans into a proof for the entire plane. The [serial builder](Serial/build.py) specializes the host templates for the single diagonal.

| Check | Proof |
|---|---|
| Local orbit and matching | [Fabric](Common/Fabric.lean) packages each local two-tick equation and its initial bound as a `Part`. A `Pins` certificate identifies the arrivals and departures at positive times as unions over the same set of packet histories. Each history maps a memory step to a picture on the whole plane. |
| A span reaches its endpoint | [HCompiler](Common/HCompiler.lean) verifies the instructions and durations. The packaged physical calculations give disjointness across handovers. [HScan](Common/HScan.lean) checks the other legs of the same link. |
| Separation of different links | [ZonesBase](Common/ZonesBase.lean) proves the tree-pruning rule. [Zones](Common/Zones.lean) combines it with the exclusive phase test. The generated [serial route proof](serial_routes_check.py) or [HNetwork](Common/HNetwork.lean) for the benchmark joins the two separation checks. |
| Clearance from the rest of the installation | [PortCross](Common/PortCross.lean) checks the gaps during crossings. [PortGuard](Common/PortGuard.lean) checks every leg against the memory strips. For rule 595, [GateAisle](Rule453/GateAisle.lean) handles the loader and [GateGuard](Rule453/GateGuard.lean) handles the panel. Rule 603 has its own [loader](Rule461/GateAisle.lean) and [panel](Rule461/GateGuard.lean) bounds. |
| Global orbit | In [Fabric](Common/Fabric.lean), `protect` separates components using shared space at distinct phases and `compose` combines `Pins` and pairwise `Apart`. For the one-line build [SerialFinal](Serial/SerialFinal.lean) discharges the Boolean equations in `pins` and derives `autonomous`. |

## Replaying the routes

Run [route_example.py](route_example.py) from the repository root. Supply the directory from the [two-host serial build](#reproduce) to compare every span with the retained `HTable.lean`. Omit the directory to reconstruct the paths from source.

```sh
python3 -B lean/Strong/route_example.py --serial "$SERIAL"
```

The check also follows link 382 across a slot boundary (supplement, §A.5). Signal
32 carries the complement of the last phase bit from veto `v0` to the
positive input of register `p0`, with its inhibitor off. From the slot
boundary, departure is at 31,250P + 128 and arrival at the receiver's
cut is at Q + 30,722P − 128. The extra Q gives the register its one-slot
lag. The [strip lemma](Common/HStrip.lean) composes the physical delays.
[HRepeat](Common/HRepeat.lean) handles the two runs of blocks and
[HEntrance](Common/HEntrance.lean) puts the leading stage between cuts
−64 and 576. The first ordinary block begins at 512 + 64.

The script checks that each link has two packed delays, recovers both handovers of every crossing from its anchor and runs the two rectangle tests below. These examples illustrate particular decisions of the checker. Lean verifies the entire installation.

### Both crossings on one diagonal

Take S = 2¹³², P = 2¹⁶⁰ and Q = 65,536P. The probe (396) and upper write arm (972) turn towards the port at j = 36S. The reply (190) heads out and the lower write arm (973) turns towards the port at j = 44S. Only those last two leads cross the memory at j = 40S.

| Link | Column label c | Crossing centre in memory steps from slot start | Window |
|---|---:|---|---|
| 190 | 27S | 20,528P + 35S − 9,992 | 20,480P to 28,672P |
| 973 | −27S | 45,552P + 50,475S + ε | 45,056P to 53,248P |

Here ε is −7 for 595 and +7 for 603. Both corrections to the multiples of P lie between zero and P/10. Both centres clear their window boundaries by more than 128 memory steps and both labels satisfy |c| < Q/32. Before translation the anchor is at (c + h + 1, c − h) with h = 40S. In diagonal coordinates it has i = c + ½ and j = h + ½. The packet occupies columns c and c + 1.

- **Pruning.** The first padded box on link 0 has x + y < −100S throughout in reference coordinates. The right child of the rectangle tree's root has x + y > 36,000S throughout. A single comparison skips the entire subtree.
- **Phase separation.** The two outgoing links of the feedback fork, 0 and 1, have intersecting boxes in shared space. Their flights occupy distinct phases 45,072 and 30,721. The corresponding intervals last ⌊P/10⌋ steps each and are disjoint modulo Q.

## Optional nine-line benchmark

The parallel installation uses one clock diagonal and eight data diagonals. This reduces the spacing of consecutive tape pairs from 36 slots to three. It gives the same origin tests with its own list, `CA.AnyTick.sites`. The raw public statements use `CA.Strong` and the same theorem suffixes as `CA.SerialLine`. All sixteen public statements across the two layouts explicitly name the numeric physical rule.

| Host and exchange | Any tick | Even ticks | Axiom checks |
|---|---|---|---|
| 595 and 1087 | [`anyTick453`, `anyTick1739`](Rule453/StrongPair.lean) | [`rule453`, `rule1739`](Rule453/StrongPair.lean) | [AuditStrong](Rule453/AuditStrong.lean) |
| 603 and 1055 | [`anyTick461`, `anyTick1227`](Rule461/StrongPair.lean) | [`rule461`, `rule1227`](Rule461/StrongPair.lean) | [AuditStrong](Rule461/AuditStrong.lean) |

To check both benchmark hosts and the abstract serial controller, use a new output directory. The second command compares the reconstructed routes with the retained tables and checks the request on link 755 and the reply on link 734. It sums the leg durations in all three spans and verifies both memory crossings.

```sh
NINE="$PWD/finite-start-nine"
python3 -B lean/Strong/check.py --jobs 4 --keep "$NINE"
python3 -B lean/Strong/route_example.py "$NINE"
```

For a raw client, select `D="$NINE"` in the [import instructions](#identifying-a-build) and use `import StrongPair`. The [combined library](#one-import-for-both-layouts) selects this layout with `.nine`.

### Proof and worked input

1. [Reduction](Common/Reduction.lean) relates the logic circuit's halt pulses to the source machine for all times.
2. [Fabric](Common/Fabric.lean) composes local two-tick evolutions. [GateRealize](Common/GateRealize.lean) matches all the packet handovers. [GateWorld](Common/GateWorld.lean) reduces the remaining spatial separation to checked route data. The final applications in [595](Rule453/GateStrong.lean) and [603](Rule461/GateStrong.lean) discharge both hypotheses of the observation theorem. In particular, the results require no manual placement or noninterference argument.
3. [PhysicalSeed](Common/PhysicalSeed.lean) identifies the time-zero slice of the constructed trajectory with a picture determined by the finite input. [SeedList](Common/SeedList.lean) uses [FinitePattern](Common/FinitePattern.lean) to enumerate the **fixed** hardware once per host. For width b the state and scan lanes are empty by construction. Emit the enable, validity and last lanes directly, then use 2b bit tests for the payload. The theorem `sites_eq` proves equality with the general ten-lane list, including order. `CA.Loader.Smaller.packet_count` gives exactly b + 2 + popcount(left) + popcount(right) packets before drawing, each with seven entries. The theorem `draw_sites` identifies the result with the prescribed picture.
4. [AnyTick](Common/AnyTick.lean) implements the common finite encoder and its point query. [FirstHit](Common/FirstHit.lean) identifies the exact first hit from the number of moves of the compiled interpreter and deduces the even-tick result. Its `first_even` theorem states halting as a first hit at an even tick with every earlier tick dark. [DistinctPackets](Common/DistinctPackets.lean) proves that the reference and final lists have no repetitions and counts the variable live sites.
5. [OneState](Common/OneState.lean) supplies the benchmark point query. Use `CA.AnyTick.cell` for the final layout and `CA.Strong.cell` for the intermediate absorber. Each `cell_correct` theorem identifies the result with drawing the corresponding list.

The benchmark adds one packet marking the last pair to the [serial counts](#checking-the-compiler-counts). This gives 8,479 and 8,439 packets, or 59,353 and 59,073 variable sites, for the marked and blank inputs respectively. The benchmark checker prints the word width, first slot, radius exponent, colours at three sites, both query results, variable counts and compiler details.

To repeat the final query, use the [point query commands](#start-with-a-point-query) with `D="$NINE"` and replace the Lean input with

```lean
import OneState
open CA.Strong.Example
#eval anyTickDifference
#check CA.AnyTick.cell_correct
```

The result is `some (86, 9, (x,y), false, true)`. The search compares pairs first and lanes second, reversing the order used to print the list. The least power of four above 6b + 48 is 65,536 and ⌊log₂ R⌋ = 193. With S = 2¹³², Q = 2¹⁷⁶ and d = 16 + 65,794Q, the first site of the candidate packet is

$$
(x,y)=((6 \cdot 9 - 10490)S-d, (6 \cdot 9 + 9370)S+d-1)-a_r,
$$

where the terminal offset $a_r$ is $(-2,1)$ for 595 and $(-8,-7)$ for 603. Separation excludes all other packets. The checker independently reconstructs the coordinate before and after the terminal change.

### The large finite tables for nine lines

[generate.py](generate.py) builds the circuit [connections](netlist.py), assigns [positions and delays](layout.py), [clips routes](road.py) at device boundaries and memory crossings and builds a [spatial index](zones.py). The checker generates `HTable.lean` and `Atlas.lean` in each host's build directory. To inspect one set separately, run `python3 -B lean/Strong/generate.py 453 OUT`.

These are proposed certificates. Lean verifies the physical paths and the coverage and separation properties of the index. In each build the proof splits the spans into 22 independent batches and [joins them](Common/ZoneProof.lean) to cover all 2,097 spans. In [SeedBound](Common/SeedBound.lean), `pieces_ok` unfolds the list of all 66 pieces and checks each one separately in the kernel. The theorem `drawing` transfers the result to every span in the flattened list. Other numerical tables and proofs are included directly in the Lean sources. The dependency on the generator is for reproducing the data. Its correctness is unnecessary for trusting the final theorems.
