# From a queue read to a fixed pattern

[Physical.lean](Physical.lean) proves both parts of [Bank.Geometry](Orbit.lean) using the finite collision manifests of [the upstream construction](https://github.com/SpectralOP/rule54/tree/2be37e794e10230edf76c3546af7b595976b7c4c). [Complete.lean](Complete.lean) supplies the manifests from the verified collision database. This note explains why the detector works at arbitrary grouped times, including times between consecutive pop checkpoints.

## Why the event is a halt

The [transition table](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/manuscript/interpreter.tex) has exactly one hole, state 9 scanning a one. The corresponding coloured head has code 98. Every first sweep in state 9 produces this symbol. When the scanned bit is zero, the odd final deletion discards it as the second letter of the pair. When the scanned bit is one, it survives at the head of the next sweep. A left move that writes a one can require an extra deletion. That deletion selects a shift letter.

In the [binary compiler](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/manuscript/compiler.tex), a selected real letter occupies the first 198 positions of the 396-phase program. A discarded real letter occupies the second half. Padding uses whole cycles with ones confined to offsets 151 through 197 in each half. Thus the event of interest is a **one deleted at phase 98**. The proof in [Halting.lean](Halting.lean) handles an arbitrary possible detection time by induction on the number of deletions before it. Every defined instruction consumes a strictly positive segment free of detections. This excludes false positives even on an infinite source run.

## Inputs to the geometric argument

Use [the grouped layout](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/manuscript/words.tex). One digit is four elementary cells, most significant bit first. Grouped tick t is elementary Rule 54 generation k = 4t. The slot pitch P is 2²⁴ digits. Slot j starts at digit jP, or elementary cell 4jP. Background digits are d = 1101.

Use the following results of the upstream construction.

1. The [physical pop](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/manuscript/physical.tex) executes the same list of stations on both branches. A zero suppresses the output. The binary queue always contains at least three ones. Every pop therefore has surviving records after the head is deleted.
2. The [sweep induction and collision insertion](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/manuscript/geometry.tex) give the stationary slots, consecutive collision locations, intervening free flights, their clearances and their durations on one orbit. The left bank ends at L and the right bank starts at R. Between them there are only empty slots and records at displacements 0 or 5 at a read checkpoint.
3. The [literal collision inputs and outputs](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/Manifest.lean) and [their itinerary](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/Encounters.lean) specify the travelling word on each flight. These identities rely on the upstream collision verification. The default build checks the supplied witnesses by [kernel replay](kernel/README.md).

[Program.lean](Program.lean) uses [Stations.lean](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/Stations.lean) directly. The first word in every batch is a charge-three subtractor. Each phase starts at d = 8 and low = 1,242. For a zero the weight and base are 1 and 1, for a one 10 and 4. The debit n = low − base costs ⌊n/3⌋ subtractors. Add two slots for the candidate and terminal. Increase d by the weight and set low to 1,241 − h − d, where h = 6 except on the final bit when h = 2. The theorem `count_ok` proves this recurrence counts the actual station list. Phase 98 begins with 412 charges of three and one charge of five. Its whole batch uses 165,819 slots.

The initial queue is the seeded encoding of the state compiled with zero extra padding. In the notation of [compile_initial](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/UniversalCheckpoint.lean) this is the projected state of the initial tape. The batch and cycle equalities in [ReadPhase.lean](ReadPhase.lean) hold by definition. The theorem `Detector.compiled` proves equality of the initial queues.

Let S(p) count the stations in the first p batches. Then C = S(396) and D = S(98). Before pop i the front is L = −S(i mod 396) − ⌊i/396⌋ C. Indeed it starts at zero and decreases by the batch length on either branch. Each batch is nonempty. The program phase at the front is therefore 98 exactly when L is a tested slot, namely L = −D − zC for an integer z. The modular arithmetic, including the wrap, is checked in Lean.

## Covering all grouped times

We prove `Geometry.cover`. Before the first pop there is an initial eastbound E₂ and its receiver collision. All later time belongs to flights and collisions of consecutive pops. This covers every finite time since the pop checkpoints have strictly increasing integer ticks, the queue never empties and each finite pop completes. Shared endpoints may be assigned to either interval.

**Collision intervals.** At entry, the incoming word and the affected station are within 40,010 digits of the collision slot. Other stationary material lies within 4,096 digits of its slot. In the terminology of [Probe.lean](Probe.lean), the entry row is quiet with radius 40,010. Every intermediate row, including the last, is obtained by at most 131,072 grouped ticks from that row. This is the `localStep` case. Radius-one locality keeps the second train probe at background digit 1101 for 161,087 ≤ g ≤ P − 200,000. This probe is at least g + 9,996 ≥ 171,083 digits from the slot on its left and P − g − 9,996 ≥ 190,004 from the slot on its right. Both distances exceed 40,010 + 131,072. This reasoning also covers the initial receiver.

**Free flights.** Throughout a flight the moving word translates by one digit per tick over the stationary grid. It has clear space at the endpoints and crosses only empty intervening slots. Equivalently, start with the fixed grid and the isolated moving word. As long as their non-background supports are separated beyond the interaction radius, each neighbourhood sees at most one of them. Applying one tick gives the same grid and the translated word. Iterate to the prescribed entrance using the [port clearances](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/PortFlights.lean). At a consumed slot there is no stationary word left to obstruct the departure. In particular the whole interval occupied by the moving word may be painted over background. The stationary grid is quiet with radius 4,096.

The following list exhausts the flights. The length column counts grouped digits.

| Word | Reason for its classification |
|---|---|
| Initial E₂, canonical eastbound trains, turned, erased and raw eastbound replies | All use the east encoding with digits d, c, 5, 4. Their 4's bit is always one. |
| Westbound command Y, raw read Rₙ, uniform return | At most 5,001 for n ≤ 1,250. |
| Short replies between a zero candidate and its terminal | One digit or seven digits followed by Bδ. Since δ ≤ 1,231, the latter has at most 9,852 digits. |
| Canonical Bₙ for 1 ≤ n < 1,250 | Length 8n−3 ≤ 9,989. |
| Canonical B₁₂₅₀ | Length 9,997. This requires a separate argument. |

For the last case, the read of zero gives amplitude 1,242 and the read of one gives 1,250 after normalization. Passing a surviving record preserves canonical amplitude. Each subtraction decreases it by at least three, and there is a subtraction at the start of every batch because the first debit is 1,238 or 1,241. At subsequent letters the high branch of a passive return is 1,241−6 = 1,235 and the low branch is smaller. At a candidate the amplitude is at most 4 + 1,231. Overflow launches the eastbound restart. Consequently a B₁₂₅₀ flight can only occur after deleting a one and before its first subtraction.

During that interval the receiver bank is still east of the packet, and the packet has yet to reach slot L. Its anchor a satisfies LP ≤ a < RP. Slot L starts with c = 1100 because the first charge is three. For L < j < R the slot is empty, starts with an undisplaced record f = 1111, or has a displaced record whose origin digit is d. The read has consumed its own record and has left no other kind of stationary material there. Together with the cursor formula this proves the `incoming` predicate for the full train. The alternatives above give all four constructors of `Bank.View`.

## Seeing each one-bit read

We prove `Geometry.lastFlight`. After the raw response to a one reaches the next surviving record, B₁₂₅₀ leaves that record. Each further surviving record passes the train unchanged. Let s be the westernmost remaining record slot. It exists by the queue guard and satisfies s ≥ L+1. Its displacement ε is 0 or 5. By the westward pass formula, the departure anchor is

    hi = sP + ε + |T| + 3 − 65,536 ≥ (L+1)P − 200,000.

No occupied slot intervenes before the first subtractor. The entrance anchor there is

    lo = LP + |subtractor 3| + 2 = LP + 14 ≤ LP + 40,005.

The proof needs only the upper bound from the entrance clearance and the five-digit displacement allowance. The stationary grid throughout this flight still has digit c at LP. At every integer d from zero through hi−lo the anchor is hi−d. This is precisely the crossing required by the second hypothesis. In particular the train visits every anchor LP + g for 161,087 ≤ g ≤ P − 200,000. Its first and last digits are both 1, separated by 9,996 digits.

## Consequence

The two distant probes can fire only on those endpoints of a maximal train. Their separation forces its anchor to be jP + g. The bounds on the anchor put j in [L,R). The header probe sees zero at L and one at every slot strictly between L and R, so j must equal L. Conversely the final flight gives all three zeros when a one is read at phase 98. Converting to elementary bits gives the [fixed grid](README.md).

## How Lean covers an infinite orbit

The upstream [route theorem](https://github.com/SpectralOP/rule54/blob/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean/RouteClock.lean) gives an elapsed time and the correct endpoint row. The detector needs stronger information. The proof separates the list of expected encounters from the physical time intervals.

1. [Transit.lean](Transit.lean) applies the upstream coasting lemmas at an arbitrary time up to the next entrance. If two ports assign opposite velocities to the same word, the upstream two-direction lemma forces it to be entirely background. This case cannot be a maximal packet.
2. [Amplitudes.lean](Amplitudes.lean) splits off the first reduction from the actual station itinerary. [ReadPhase.lean](ReadPhase.lean) tracks the read and subsequent passes through records. An annotation on each leg says whether the final crossing is still owed. On a one-bit pop the obligation persists through every remaining record and is discharged at the first subtractor.
3. [RouteAudit.lean](RouteAudit.lean) proves that the annotated itinerary describes the physical orbit. Every flight and every following collision has a covered time interval. The proof also records the required crossing and preserves the hypotheses for the next visit.
4. [Physical.lean](Physical.lean) proves that the prefix through n completed pops covers the initial trigger and all ticks strictly before a checkpoint at time at least n. For any proposed detection at tick t, choosing n = t+1 puts that tick inside a checked prefix. For a one-bit pop at index i, choosing n = i+1 supplies its crossing. The observer itself never computes n.

Thus both directions hold on a single orbit with the original initial conditions. The [kernel replay](kernel/README.md) supplies both collision hypotheses from the pinned witness data. The combined fixed-grid theorem uses only the standard Lean axioms.
