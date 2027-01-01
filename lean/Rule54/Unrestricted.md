# Halting by unrestricted pattern occurrence

This guide connects Theorems 22, 49 and 54 of the [Rule 54 paper](../../papers/rule54/rule54.pdf)
to the transfer theorems and census in the [planar paper](../../papers/census/census.pdf).
The question is whether a single finite pattern can recognise halting when
the observer is allowed **every nonnegative elementary time and every
integer translation**. In the plane both coordinates are unrestricted.
All specified cells must match at the same time. The planar pattern and input plan are fixed per host. The logspace
printer in Theorem 22 is fixed per machine and initial state.

## Results

| Construction | Observation | Lean entry point |
|---|---|---|
| Original elementary Rule 54 start | Eight specified bits, 19 specified bits, or one contiguous word of length 7,114,177,158,185 | [`Short.eight`](ShortDetector.lean), [`Unrestricted.sparse` and `contiguous`](Unrestricted.lean) |
| 296 direct classes, 572 numbered rules | 8–10 cells, including 43 single-band encodings | [`Sparse.catalogueExact`](SparseCatalogue.lean), [`sparse_direct_bound`](SparseCount.lean) |
| 25 wire classes and the stripe for 131 | 10 cells on wires, 12 on the stripe | [`CircuitOccurrence.unrestricted`](UnrestrictedCensus.lean) |
| 13 intrinsic classes, 26 numbered rules | Four collinear cells, or a fully specified square pattern, with a periodic exterior | [`FourCells.four`](FourCells.lean), [`Alarm.catalogue`](UnrestrictedIntrinsic.lean) |
| All unconditional families | At most 12 cells in 335 classes (650 rules) | [`CA.Weak.sparse_bound`](SparseCount.lean) |
| With a fixed exterior | The same bound in 82 classes (152 rules) | [`CA.Weak.sparse_finite_bound`](SparseCount.lean) |
| 1283 and 1785, assuming Cook | A 28 by 9 rectangle, bringing the totals to 336 classes and 652 rules | [`Unrestricted110.unrestricted`](Unrestricted110.lean), [`unrestricted_lower_bound`](UnrestrictedCount.lean) |
| Changed production 98 → 4, program marker | **One contiguous word of 304 cells**, with exactly one match on halting | [`Combined.tape_word`](variants/TerminalCombined.lean) and [proof guide](interior/README.md) |
| The same programs, eight-site test | Eight or 19 bits spanning 137,539,656,746 cells | [Early program](EarlyRules.lean) and [separate replay](variants.py) |
| Compact input loader | Logarithmic workspace per fixed machine and initial control, with the same eight probes as the original row | [`Loader.tape_both`](variants/LoaderAudit.lean) and [proof guide](Logspace.md) |

The transfer in §§3–4 of the planar paper works on both the original and compact
Rule 54 rows in the direct and circuit classes. For these hosts,
[Census Theorem 7.2(iii)](../Computability/TheoremL.lean) uses the compact loader
with the original marker. The [combined construction](variants/CombinedAudit.lean) gives
one logspace printer whose output works for both the 137,539,656,746-bit
word and the eight probes with the shorter span.

## How the programs are compared

The labels below identify separate Lean environments. Every build has
its own `Stations.bit`, so a declaration name alone does not identify
a starting row.

| Program | Production at 98 | Seed | Result to inspect |
|---|---|---|---|
| `original` (Joint) | 99 | Original compiler | [`literal_occurrence`](CommonWord.lean) |
| `loader` | 99 | Compact counter | [`tape_both`](variants/LoaderAudit.lean) |
| `loader2` | 99 | Both counters from binary digits | [`tape_both`](variants/Loader2Audit.lean) |
| `early` | 4 | Original compiler | [Row and probe checks](variants/EarlyAudit.lean) and [occurrence audit](variants/Audit.lean) |
| `combined` | 4 | Compact counter | [`tape_word`](variants/TerminalCombined.lean) for 304 cells and [`tape_both`](variants/CombinedAudit.lean) |
| `combined2` | 4 | Both counters from binary digits | [`tape_word`](variants/TerminalCombined2.lean) |

The first two builds compile [LiteralWord.lean](LiteralWord.lean) unchanged.
It imports neither program. It expands the literal real token 99 and
one padding token, places the resulting stations westwards and overlays
the train halfway across the gap. Its bit function indexes the result
without constructing a list of 7,114,177,158,185 bits.

[`BankModel.Choice`](BankModel.lean) pairs a seed with a marker.
Each combination has a common phase-98 emission for that marker and
preserves the existence of a signal for that seed. In each physical
replay [`bank_implementation`](CommonWord.lean) proves that the
actual phases, station batches, seed, row, queue, probes and interval
realise the choice. The derivation of the target word is shared.

In the first two builds [`batch_literal`](CommonWord.lean) identifies the actual
phase-98 batch with these 165,819 stations. For any position in the
padded interval the station index is between 0 and 106,009, so no bit
can depend on another phase. The theorem `padded_literal` covers the
whole interval, including two extra bits on the left and one on the right. Then
`target_literal` identifies the finite word as a function on indices.
This is why the new loader can keep the target from Theorem 49 even though
its program period changes.

The builds `early`, `combined` and `combined2` use [ShortLiteral.lean](ShortLiteral.lean) with
real token 4, the same padding token, 165,534 stations and indices
0 through 2,049. They replay the same pointwise argument on the shorter
interval. [`Combined.first_signal`](CombinedRules.lean) relates the two
compact queues. The physical proofs run separately because even the
initial rows differ west of the queue.

## One reduction for each numbered rule

[`PatternWithin`](SparseCount.lean) fixes a finite input plan and a
nonempty list of coloured offsets before quantifying over machines and
tapes. The compiler must finish on every instance. For every completed
output the machine halts iff the pattern occurs somewhere in its orbit.
The plan permits the original queue compiler, a finite counter program
or a finite block table on a specific interpreter tape. This prevents
the input map from concealing a halting oracle.

The [same counting proof](LowerBound.lean) checks distinctness and colour
exchange for both the fixed-grid and unrestricted bounds.
`three_grid_bound` retains [three distinct offsets](QueueTransfer.lean)
in every class, including the exchanged rules. [The fixed-exterior condition](SparseCount.lean)
uses a reference machine with one state, no transitions and a blank
tape. In each of the 82 classes every input produces the same plane
outside some finite square as this reference input. The unrestricted
detector and this agreement use one and the same encoder.

### The intrinsic hosts

[FourCells](FourCells.lean) simulates a tape on row zero and propagates
one alarm symbol south after halting. Choose a pixel where the alarm
block and the blank block have different colours $a,b$. With block
width $w$, time $g$ and vertical radius bound $R$, sample $a,a,b,b$
down one column. Set $B=w+2R(g-1)$, the maximum disturbed height
allowed by locality before the next reset. [`four_aligned`](FourCells.lean)
takes $D=w\lceil B/w\rceil$ as spacing, so the four cells span
at most $3(B+w-1)+1$ rows. On nonhalting runs at most one
sample can see the disturbed strip at any tick. The remaining samples
include both colours but agree by periodicity. On halting runs the
growing alarm supplies the first two samples while the next two are
still blank.

[`alarm_witness`](FourCells.lean#L357) derives the geometry, encoding and
observers from intrinsic universality. The proof of Proposition 6.11 in the
census paper takes just a simulation of the 33-state alarm automaton
with specified side and delay. On the aligned grid the centre alone
suffices. The two flanks give the same test format as the other hosts.
The unrestricted four sites and the fully specified square of side $3D+1$ share
that start and require no alignment.

A separate square construction uses a different alarm.
[`AlarmMachine.simulation`](AlarmMachine.lean) runs the verified 15-state
interpreter on one row. A cell holds a tape bit and either no head or
one of the 15 controls. A missing instruction triggers exactly once and
removes the head. For an initially stopped interpreter this happens at time zero. The [target](AlarmTarget.lean)
adds two alarm colours. The alarm grows by a layer on each tick, flipping
colour everywhere in its diamond.

For a host of radius at most $R$ with simulation side $w$ and time $g$,
[`Alarm.periodic_of_bound`](UnrestrictedIntrinsic.lean) gives a fixed
square of side $2Rg+2w$. The start differs only finitely from a doubly
periodic plane. [The exclusion proof](IntrinsicAlarm.lean) advances an
arbitrarily translated candidate to the next simulation time. After
discarding the margins, each residue pair modulo $w$ occurs in two
rows $w$ apart. At least one lies outside the tape strip. On a nonhalting
run, periodicity would therefore make the evolved alarm plane a translate
of the blank plane, contradicting the alternation of the alarm. This proves
the halting reduction of [Proposition 7.1 of the intrinsic universality article](../../papers/intrinsic/intrinsic.pdf#page=29)
for any intrinsically universal host. The usual computability argument
for completeness remains external.

### The conditional pair

[The 1283 proof](Unrestricted110.lean) uses the vertically repeated
two-column code. A finite check on neighbouring triples shows that a
single matching tile forces the horizontal and vertical alignment,
the time parity and the source bit. For every nonempty word of length
$n$, `aligned_word` and `aligned_word_exchange` identify the exact
positions and times of the $2n$ by 9 rectangle in 1283 and 1785.
Applying this to Cook's fourteen bits gives a 252-cell halting test
under the [compiler premise](Reduction.lean).

## The eight elementary bits

The station pitch is $P=2^{24}$ **four-bit digits**. At the midpoint
the train's first digit lies $\Delta=P/2$ digits east of the station,
a distance of $G=4\Delta$ elementary cells.
Set $K=106009$ and $J=39984$. Read each row at its listed
offsets from a common origin. The sites within a row may be separated.

| Offsets in elementary cells | Required bits | Role |
|---|---|---|
| $-4KP+9$ | `0` | Program phase |
| $0,12,43$ | `100` | First unused subtractor |
| $G-4,G$ | `10` | Leading end |
| $G+J-7,G+J+1$ | `10` | Trailing end |

[ShortDetector](ShortDetector.lean) proves that all eight positions
are distinct, agree with the full word, and together detect halting.
The interior offsets differ from the 19-bit pattern below.

1. [ShortFlights](ShortFlights.lean) uses opposite bits at equal
   residues modulo four to find departures from the periodic background.
   The separation of the two ends forces the longest westward packet.
2. [ShortTables](ShortTables.lean) checks the four elementary times
   and 17 possible shifts of the train. Four cases survive. At the
   station only the aligned charge-three subtractor survives the
   three station probes and the residue forced by the train.
3. The western probe now reads the program at the known slot.
   [FreePhase](FreePhase.lean) forces phase 98. For the converse
   the existing full-word occurrence supplies the eight bits.

## The 19 elementary bits

Let $X$ be any elementary position. In each row below read the
indicated string from left to right starting at $X$ plus the given offset.

| Offset in elementary cells | Required bits | Role |
|---|---|---|
| $-4KP+9$ | `0` | Program phase |
| $3$ | `001111` | First unused subtractor |
| $P$ | `110` | Background clock |
| $4\Delta-3$ | `10100` | Leading end of the train |
| $4(\Delta+9996)-2$ | `0100` | Trailing end of the train |

The clock is one quarter of a station pitch from the origin in physical
space. [FreeSamples](FreeSamples.lean) defines the test.
[FreeWord](FreeWord.lean) checks the list of 19 distinct offsets. The
contiguous target is an indexed function on a finite interval. Its values
come from the phase-98 program and the train at the indicated crossing.
Checking the proof never requires materialising a seven-trillion-bit file.

[`indexed_crossing`](Physical.lean) associates each positive read with
its station fronts and the two physical checkpoints bounding the flight.
[`CrossingDuring`](RouteAudit.lean) retains the entire moving interval.

### Why an accidental match cannot occur

1. At a multiple of four steps, [the orbit classification](Orbit.lean)
   bounds every disturbance by distance 171,082 from a station origin
   or places it inside one moving interval of length at most 9,997,
   in grouped digits. The front and leading end each disagree with
   every possible background reading. Their backward light cones are
   separated by half a pitch. The two disturbances account for the
   available regions, leaving the clock window on the background.
   [FreeClock](FreeClock.lean) forces the time and position residues
   modulo four to be either $(0,0)$ or $(2,2)$.
2. In the second case, evolve the required bits two steps. All
   completions force the same three front bits `100` and two zero
   endpoint bits. In either case the endpoints are 9,996 digits apart.
   [FreeAlign](FreeAlign.lean) excludes collisions and eastward flights.
   A westward word must contain at least one endpoint, placing the
   front near a stationary site. Both endpoints then lie in the same
   quiet gap. Their separation forces a full 9,997-digit train and
   fixes its position.
3. The possible stationary records, including displaced records, cannot
   show the late front. At the true clock only the first subtractor
   qualifies. [FreePhase](FreePhase.lean) and [FreeProgram](FreeProgram.lean)
   identify phase 98 from the unused program bit, including wrap into
   the next batch. Full amplitude means that the deleted bit is one.
   Conversely every such deletion has a crossing with the entire
   contiguous target, two cells to its left and one to its right.

[UnrestrictedWords](UnrestrictedWords.lean) expresses the starting row by
two nonempty periods and a finite middle. The left period is indexed
outwards from its right endpoint. The finite middle begins at coordinate
4. The theorem `three_words` uses this row and a single contiguous target.

### Why the planar patterns work

The [host index](../../papers/census/supplement.pdf#page=3) gives the probe
rows, inversions and guards used in each direct class. Follow the cut first.
For example, 2588 uses a height-four band in place of its checkerboard.

For 236 direct classes (470 rules), [MixedDirect](MixedDirect.lean)
transfers any mixed query on $n$ sites with exactly $n$ probes. Each
vertical word uses the current bit, its right neighbour or a constant.
Offset the probes in alternate columns by half a period when the code
staggers the word. Every translation then reads one common letter.
A mixed match excludes the constants. In 88 classes (176 rules)
there are no constants, so monochromatic queries work too. These codes
repeat vertically, including the checkerboard for 604. The bitmap
construction for 604 uses a different, paired code.

For the halting test, [SparseCheck](SparseCheck.lean) tries every
relevant clock phase and translation. For each of the eight offsets
it lists the source triples consistent with the probes at that offset.
If all lists are nonempty, one shift must work for all eight.
Either every compatible triple has the required centre bit or every
compatible triple has the required right bit. Neighbouring triples
may vary independently in this test. [SparseOccurrence](SparseOccurrence.lean)
proves sufficiency for the full orbit, including cuts through a band.

[SparseCatalogue](SparseCatalogue.lean) checks 243, 23 and 30 direct
classes with eight, nine and ten sites respectively, using the 43
bands wherever available. On the same starts as before, 231, 1816 and
3864 can drop the probes at $(4,0)$ and $(5,1)$. Rules 909 and 3186
can drop the guard at $(\ell,1)$. [ObserverCounts](ObserverCounts.lean)
counts 334 classes (648 rules) with at most ten sites across all
families. Only the stripe for 131 and 1775 uses twelve. The
[full-block proof](DirectOccurrence.lean#L100) for Theorem S4 of the census uses the
overlap of the triples at offsets 4 and 5. The [forward implication](DirectOccurrence.lean#L107)
transfers an aligned display. The [reverse implication](DirectOccurrence.lean#L130)
recovers the masked source bits from a host hit at any time and position.

For circuits any finite query containing both colours works. Each source
offset is reflected and scaled by the block width. Two or four fixed guards
above the data row determine alignment. A guarded nonconstant readout
[recovers a complete row](CircuitOccurrence.lean) at one source generation.
The eight-probe equivalence follows by specialization.
[The circuit note](../../data/search/unrestricted-circuits.md) explains
the mask test and the checks on all clocks, caps and exterior cells.
[The catalogue](CircuitCatalogue.lean) fixes the same encoding for the
sparse test and for [filled rectangles and squares](CircuitRectangles.lean).
For a contiguous word of length $N$ containing both colours, the rectangle
has width $NW$ and height $2H$. If $NW\ge 2H$ we can extend it upwards
to a square. The [single-bit check](CircuitPictures.lean) compares the
entire interior of each read block, so neighbouring source bits are free.

[The shared predicate](SparsePattern.lean) packages both constructions
as a finite list of signed offsets and colours, plus a fixed input table.

### What the size experiments establish

[observer.py](observer.py) checks the complete station words at index
106,009 in all 396 phases of the original program. Only phases 41, 92
and 98 differ from the charge-three subtractor. At index 2,049 in the
short-marker version, only phase 98 differs. The script also replays
the two alignment tests in Section 8.5 of the
Rule 54 paper. The train end offsets are 0, 7, −2 and 5 at the four phases.
For the station, probes 0 and 12 leave 38 of 648 cases. Only offset 43
among the 48 bits of the aligned subtractor singles out the intended case.

For the earlier observer the script searches the first 18 front positions, the
five positions around each train end and one background period. For the
local requirements in the 19-bit proof it finds minima of 6, 5, 4 and 3 bits,
respectively. The program bit brings the total to 19. This search gives
no global lower bound. Phases 92 and 98 of the original bank have
identical first 106,008 stations. Reading their common prefix alone
cannot separate them.

[EarlyRules](EarlyRules.lean) changes the appendant of letter 98 from
`[99]` to `[4]`. The queue trajectories agree through the first signal.
The [new marker](EarlyMarker.lean) uses $K=2049$ and offset $-4KP+8$.
Only the western probe changes in each test. The physical replay is essential
because the modified program is present in the initial row, even before
the first signal.

## Common input for the planar tests

[Census Theorem 7.2](../Computability/TheoremL.lean) strengthens the two separate counts.
[PlanarRows](PlanarRows.lean) fixes a stamp and both tests before the
source row is chosen. The [compact loader](LoaderAlignment.lean) supplies
the aligned row for all direct and circuit classes. In the thirteen
intrinsic classes the [alarm](AlarmGrid.lean) supplies both tests.
Census Theorem 7.2(iv) looks for a [fully specified square pattern](SquareTest.lean)
on the same start at any time and position.
The [packet theorem](PlanarLogspace.lean) allows a separate printer per
machine and state. The [final printer](Logspace.md#literal-rectangles-for-arbitrary-binary-inputs)
accepts the table as part of its input. For 82 classes the checked
alternative output is a bitmap against a single reference per rule.

## Reproduction

From the repository root, set `BUILD` to a kernel build retained with
[`check.py --keep`](README.md). The first command rebuilds local proofs,
including the extra wire certificates. Omitting `--occurrence` skips
those 25 certificates and the combined unrestricted census. Use
`--jobs 1` if memory is limited. Each large wire proof can take several
gigabytes.

```sh
python3 -B lean/Rule54/check.py --reuse "$BUILD" --occurrence --jobs 2
python3 -B lean/Rule54/variants.py planar --reuse "$BUILD"
python3 -B lean/Rule54/variants.py early --reuse "$BUILD"
python3 -B lean/Rule54/variants.py loader --reuse "$BUILD"
python3 -B lean/Rule54/variants.py loader2 --reuse "$BUILD"
python3 -B lean/Rule54/variants.py combined --reuse "$BUILD"
python3 -B lean/Rule54/interior/replay.py --reuse "$BUILD" --out "$BUILD/interior"
python3 -B lean/Rule54/variants.py combined2 --reuse "$BUILD" --interior "$BUILD/interior"
python3 -B lean/Rule54/observer.py
python3 -B lean/Rule54/terminal.py
python3 -B lean/Rule54/encounters.py
python3 -B lean/Rule54/logspace.py
python3 -B data/check_circuit_occurrence.py
```

With `--interior "$BUILD/interior"` the replays `early` and `combined` also
prove the word of 304 cells. See the [guide to these checks](interior/README.md).

For the literal output of census Theorem 7.2, [retain the planar build and
check the printers with Mathlib](Logspace.md#checking-census-theorem-72).

Each variant builds its own modules under `Variant/` in a fresh directory.
Use `--keep NEW_DIRECTORY` to inspect the generated Lean sources and
`changes.patch`, a unified diff against the local and upstream modules.
The driver checks the expected number of substitutions at each site. The
[replay driver](variants.py) checks the pinned sources, substitutes the
chosen table and seed, and re-elaborates the dependency closure of
`Stations`. It omits downstream results about reading a continuing
interpreter trace which are unnecessary for halting. The unchanged
collision certificates come from the trusted cache. The [Planar audit](variants/PlanarAudit.lean) checks both counts with the
compact loader and census in one environment. The other variant
[audit](variants/Audit.lean) collects dependencies of the physical
geometry and observer theorems. [EarlyAudit](variants/EarlyAudit.lean)
and [LoaderAudit](variants/LoaderAudit.lean) check the exact starting rows.
[CombinedAudit](variants/CombinedAudit.lean) fixes both changes and
quantifies one printer before either test. Both compact builds use
[LoaderPrinter](variants/LoaderPrinter.lean) for the linear length bound
and the tape machines.

The `loader2` replay is the `loader` replay with four modules replaced:
[TwoLoader](variants/TwoLoader.lean), [TwoSchedule](variants/TwoSchedule.lean),
[TwoSize](variants/TwoSize.lean) and [TwoCompile](variants/TwoCompile.lean)
stand in for `LogspaceLoader`, `LogspaceSchedule`, `LogspaceSize` and
`LogspaceCompile`. Its sweeps come from the [abstract loader](TagLoader/Main.lean)
through a map of alphabets. [Loader2Audit](variants/Loader2Audit.lean) checks
the exact starting row and [TwoPrinter](variants/TwoPrinter.lean) gives the
length bound of Rule 54 Proposition 29. It also compiles `LiteralWord` unchanged.

Each retained build records a `sources.json` manifest with the program
label, pinned upstream revision and digest, and SHA-256 hashes of the
local Lean sources selected for that run. For the original program it
is under `$BUILD/proofs/`. For each alternate program it is at the top of
the directory supplied to `--keep`. Use the
[paired replay commands](../../papers/README.md#build) to check the
target hashes with `--compare`. The loader must match the original
`LiteralWord`. The combined build must match both `ShortLiteral` and its
dependency `LiteralWord` in the early build. In `CommonWord` the replay selects a
profile and redirects imports. The supporting physical proofs still use
counted source substitutions. [`same_observers`](variants/PlanarAudit.lean)
checks both long-marker banks together, comparing the eight probes and
every bit of the padded word. The same audit checks `compact_display`,
which locates that word and its margins together on the compact orbit
when the machine halts.
