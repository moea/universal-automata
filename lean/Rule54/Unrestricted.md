# Halting by unrestricted pattern occurrence

This guide covers Theorems I, J and K of [Paper III](../../papers/census/census.pdf).
The question is whether a single finite pattern can recognise halting when
the observer is allowed **every nonnegative elementary time and every
integer translation**. In the plane both coordinates are unrestricted.
All specified cells must match at the same time. The pattern and the
input encoder are fixed before the source machine and its input are chosen.

## Results

| Construction | Observation | Lean entry point |
|---|---|---|
| Original elementary Rule 54 start | 19 specified bits, or one contiguous word of length 7,114,177,158,185 | [`Unrestricted.sparse` and `contiguous`](Unrestricted.lean) |
| 296 direct classes, 572 numbered rules | At most 456 cells, or a full rectangle | [`Occurrence.unrestricted`](UnrestrictedDirect.lean) |
| 25 wire classes and the stripe for 81 | 21 cells on wires, 23 on the stripe | [`CircuitOccurrence.unrestricted`](UnrestrictedCensus.lean) |
| Direct and circuit classes together | 322 classes, 624 distinct numbered rules, at most 456 cells each | [`CA.Weak.unrestricted_census`](UnrestrictedCensus.lean) |
| 13 intrinsic classes, 26 numbered rules | A fixed square on a finite change to a periodic background | [`Alarm.catalogue`](UnrestrictedIntrinsic.lean) |
| 1121 and 1949, assuming Cook | A 28 by 9 rectangle | [`Unrestricted110.unrestricted`](Unrestricted110.lean) |
| All families | 335 classes (650 rules), or 336 (652) assuming Cook | [`unrestricted_bound` and `unrestricted_lower_bound`](UnrestrictedCount.lean) |
| Shorter program marker | 19 bits spanning 137,539,656,746 cells | [Early program](EarlyRules.lean) and [separate replay](variants.py) |
| Compact input loader | Logarithmic workspace per fixed machine and initial control, original observer span | [Tape compiler](TuringLogspace.lean), [separate replay](variants/LoaderAudit.lean) and [proof guide](Logspace.md) |

The first four rows use the original Rule 54 compiler. The last two use
different fixed left periods and have separate proofs. The loader
also changes the middle. Its space theorem concerns elementary Rule 54.
The planar count uses the original starts on the direct and circuit hosts.

## One reduction for each numbered rule

[`PatternReduction`](UnrestrictedCount.lean) fixes a finite input plan and a
nonempty list of coloured offsets before quantifying over machines and
tapes. The compiler must finish on every instance. For every completed
output the machine halts iff the pattern occurs somewhere in its orbit.
The plan permits the original queue compiler, a finite counter program
or a finite block table on a specific interpreter tape. This prevents
the input map from concealing a halting oracle.

The [same counting proof](LowerBound.lean) checks distinctness and colour
exchange for both the fixed-grid and unrestricted bounds. The 456-cell
bound applies to the 322 direct and circuit classes. In particular, a
direct code may repeat vertically. The count of 82 classes admitting
finite changes to a fixed plane concerns a separate restriction on starts.

### The intrinsic hosts

[`AlarmMachine.simulation`](AlarmMachine.lean) runs the verified 15-state
interpreter on one row. A cell holds a tape bit and either no head or
one of the 15 controls. A missing instruction triggers exactly once,
including at time zero, and removes the head. The [target](AlarmTarget.lean)
adds two alarm colours. The alarm grows by a layer on each tick, flipping
colour everywhere in its diamond.

For a host of radius at most $R$ with simulation side $w$ and time $g$,
[`Alarm.periodic_of_bound`](UnrestrictedIntrinsic.lean) gives a fixed
square of side $2Rg+4w$. The start differs only finitely from a doubly
periodic plane. [The exclusion proof](IntrinsicAlarm.lean) advances an
arbitrarily translated candidate to the next simulation time. A surviving
square outside the simulated tape would force the alternating alarm plane
to be fixed after $g$ steps, contradicting block injectivity. This proves
the halting reduction of [Paper II, Proposition 2](../../papers/intrinsic/intrinsic.pdf#page=20)
for any intrinsically universal host. The usual computability argument
for completeness remains external.

### The conditional pair

[The 1121 proof](Unrestricted110.lean) uses the vertically repeated
two-column code. A finite check on neighbouring triples shows that a
single matching tile forces the horizontal and vertical alignment,
the time parity and the source bit. Fourteen tiles in order therefore
detect Cook's word under arbitrary translation and time. The proof for
1949 complements the table and all 252 cells. Only the existence of the
source compiler in [`Cook`](Reduction.lean) is assumed.

## The 19 elementary bits

Write $P=2^{24}$ for the station pitch in **four-bit digits**, $g=P/2$,
$K=106009$. Let $X$ be any elementary position. In each row below read the
indicated string from left to right starting at $X$ plus the given offset.

| Offset in elementary cells | Required bits | Role |
|---|---|---|
| $-4KP+9$ | `0` | Program phase |
| $3$ | `001111` | First unused subtractor |
| $P$ | `110` | Background clock |
| $4g-3$ | `10100` | Leading end of the train |
| $4(g+9996)-2$ | `0100` | Trailing end of the train |

The clock is one quarter of a station pitch from the origin in physical
space. [FreeSamples](FreeSamples.lean) defines the test.
[FreeWord](FreeWord.lean) checks the list of 19 distinct offsets. The
contiguous target is an indexed function on a finite interval. Its values
come from the phase-98 program and the train at the indicated crossing.
Checking the proof never requires materialising a seven-trillion-bit file.

### Why an accidental match cannot occur

1. At a multiple of four steps, [the orbit classification](Orbit.lean)
   bounds every disturbance by distance 171,082 from a station origin
   or places it inside one moving interval of length at most 80,000,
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
   contiguous target and an extra cell at each end.

[UnrestrictedWords](UnrestrictedWords.lean) expresses the starting row by
two nonempty periods and a finite middle. The left period is indexed
outwards from its right endpoint. The finite middle begins at coordinate
4. The theorem `three_words` uses this row and a single contiguous target.

### Why the planar patterns work

[DirectOccurrenceCheck](DirectOccurrenceCheck.lean) tests each interpretation
of the adjacent source triples `001` and `011` at offsets 4 and 5.
For each surviving translation and clock phase, the centre bit of every
observed block is unique, even if its neighbours are unknown. Two-tick
codes include the intermediate tick and a one-column displacement.
[DirectOccurrence](DirectOccurrence.lean) lifts these finite tests to arbitrary
input rows. The same proof works with the whole interval or just the 19
selected blocks. Each block contains at most 24 cells.

For circuits the 19 probes are reflected and spaced by a block width.
Two or four fixed guards above the data row determine alignment.
[The circuit note](../../data/search/unrestricted-circuits.md) explains
the mask test and the checks on all clocks, caps and exterior cells.
[The shared predicate](SparsePattern.lean) packages both constructions
as a finite list of signed offsets and colours, plus a fixed input table.

### What the size experiments establish

[observer.py](observer.py) searches the first 18 front positions, the
five positions around each train end and one background period. For the
local requirements in this proof it finds minima of 6, 5, 4 and 3 bits,
respectively. The program bit brings the total to 19. This search gives
no global lower bound. Phases 92 and 98 of the original bank have
identical first 106,008 stations. Reading their common prefix alone
cannot separate them.

[EarlyRules](EarlyRules.lean) changes the appendant of letter 98 from
`[99]` to `[4]`. The queue trajectories agree through the first signal.
The [new marker](EarlyMarker.lean) uses $K=2049$ and offset $-4KP+8$.
The remaining 18 probes are unchanged. The physical replay is essential
because the modified program is present in the initial row, even before
the first signal.

## Reproduction

From the repository root, set `BUILD` to a kernel build retained with
[`check.py --keep`](README.md). The first command rebuilds local proofs,
including the extra wire certificates. Omitting `--occurrence` skips
those 25 certificates and the combined unrestricted census. Use
`--jobs 1` if memory is limited. Each large wire proof can take several
gigabytes.

```sh
python3 -B lean/Rule54/check.py --reuse "$BUILD" --occurrence --jobs 2
python3 -B lean/Rule54/variants.py early --reuse "$BUILD"
python3 -B lean/Rule54/variants.py loader --reuse "$BUILD"
python3 -B lean/Rule54/observer.py
python3 -B lean/Rule54/logspace.py
python3 -B data/check_circuit_occurrence.py
```

Each variant builds its own modules under `Variant/` in a fresh directory.
Use `--keep NEW_DIRECTORY` to inspect the generated Lean sources. The
[replay driver](variants.py) checks the pinned sources, substitutes the
chosen table and seed, and re-elaborates the dependency closure of
`Stations`. It omits downstream results about reading a continuing
interpreter trace which are unnecessary for halting. The unchanged
collision certificates come from the trusted cache. The variant
[audit](variants/Audit.lean) collects dependencies of the physical
geometry and observer theorems. [EarlyAudit](variants/EarlyAudit.lean)
and [LoaderAudit](variants/LoaderAudit.lean) check the exact starting rows.
The latter also proves that a single logspace writer prints a decodable
binary representation of all three words.
