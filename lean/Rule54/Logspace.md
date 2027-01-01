# Logspace input for the Rule 54 observer

[Richard, Definition 1.1](https://richardg.users.greyc.fr/publis/Richard_2008a.pdf#page=3)
fixes the source Turing machine first. For that machine we need one word and
a logspace transducer that writes **three finite words** on each input.
Repeat the outer two indefinitely. The fixed word must occur somewhere in
this row's orbit, at any position and any nonnegative time, exactly on
halting inputs.

[Rule 54 Theorem 36](../../papers/rule54/rule54.pdf#page=23) composes this row printer with a [fixed interpreter](../Computability/Interpreter.lean) for **complete machine descriptions**. With the changed production the target is the [word of 304 cells](interior/README.md). With the original production the row supports the long word and its eight-site restriction. [Census Theorem 7.2](#literal-rectangles-for-arbitrary-binary-inputs)
fixes a printer per host and covers every bit string.

**What does linear length buy?** The loader builds the right counter during
the evolution. The left counter is still unary and depends on the fixed
machine. For the [one-state machine](../../papers/finite-start/supplement.pdf#page=10)
with a blank tape, the same 8,071-bit stack used by the finite-start
loader gives [more than $2^{8105}$ middle cells](../../papers/rule54/implementation.tex).
This is an example for that machine, before compiling the fixed interpreter.

**Which binary inputs are distinct?** [`inputTape`](LogspaceCompile.lean)
starts the head on the first bit and uses zero for all unspecified cells.
The empty word and `0` give the same tape. Trailing zeros can change the
length of the initial list without changing the symbols the machine can
read. The Lean theorem uses this tape convention. For a machine over a
finite input alphabet, the paper first assigns each letter a distinct
nonzero block of a fixed length, reserving the all-zero block for blank.
The simulated head starts at the left edge of a block. This preliminary
encoding and the simulation by a fixed binary machine are written
arguments. The tape printer is checked from the binary input onward.

The compiler used for the fixed-grid test in Theorem 44 requires exponential output.
In Theorem 22 and Corollary 51 a second program loads the right counter during the evolution. It uses
**a different left periodic background** and a linear-length seed per
fixed source machine. The [separate Lean replay](variants.py) verifies
the resulting elementary Rule 54 orbit and the unrestricted target word.
Lean checks the printer down to individual transitions on a single work
tape. [`Detector.Loader.tape_both`](variants/LoaderAudit.lean) fixes the
machine and initial control before choosing one transducer and two nonempty
periods. The theorem [`tape_fixed`](variants/LoaderPrinter.lean) shows that the
two periods do not depend on the machine. For every input it identifies the exact output packet, bounds the
middle length and proves both halting equivalences on the decoded row.
The word and the [eight probes](Unrestricted.md#the-eight-elementary-bits)
can match at different times and positions. The separate statements
`tape_serialized` and `tape_eight` are corollaries.
The companion theorem [`tape_words`](variants/LoaderPrinter.lean) also gives a transducer for each
word separately. The [lower bound](TuringLower.lean) uses the same model.
For the original marker, both proofs use [the same literal target](LiteralWord.lean).
[The comparison](variants/PlanarAudit.lean) covers the probes and the word
with two extra bits on the left and one on the right, independently of
either program period. Reflected circuits need the second bit on the left.
On a halt, `compact_display` combines this equality with
[LoaderAlignment](LoaderAlignment.lean) to locate the entire padded word
on [the marked row](../../papers/rule54/rule54.pdf#page=29).

## Why changing the cuts cannot rescue the published compiler

Use the literal finite input, with $m$ tape cells outside the scanned cell.
For an ordinary nonempty binary word with the head on the first letter,
$m=|s|-1$. The claim applies even to a fixed machine. The upstream sources
here are [Vukovic's pinned Lean development](https://github.com/SpectralOP/rule54/tree/2be37e794e10230edf76c3546af7b595976b7c4c/lean/Rule54Lean).

1. `UniversalCheckpoint.initialTape` writes a control, a marker, the right
   tape, a delimiter and the reversed left tape on the interpreter's right.
   In `U15BiTag.frame` followed by `U15Print.tokens` these cost at least 80,
   8, 28 per data bit and 68 for the delimiter. The last bit is always one.
   Thus the little-endian right tape counter $r_*$ is at least $2^{28m+155}$.
2. `Tag.encoding` writes two letters per unit of $r_*$ and `Weighted.encode`
   writes 198 bits per real letter. Thus the physical start has
   $n\ge396\cdot 2^{28m+155}$ data slots.
3. Let $P=2^{24}$ and $C=56{,}897{,}671$ be the original slot pitch in digits
   and program period in slots. Inspect elementary position $4Pj+2$, the
   third bit of the slot's first digit. Each data slot $1\le j\le n$ begins
   with hex `f` and has value one there. A receiver starts with `c` and
   has value zero. So does an intact program slot at a nonpositive
   multiple of $C$, whose word is the first subtractor.
4. Suppose an alternative left tail of period $p>0$ extended to that bit of
   slot $C$. Stepping back $4PC$ periods gives slot $C-Cp$ and flips the
   value, a contradiction. Likewise the right tail of period $q>0$ cannot
   extend back to that bit of slot $n$. Stepping forward $4P$ periods
   gives slot $n+q$. The finite middle therefore contains both positions
   and has length at least $4P(n-C)+1$.

[Logspace.lean](Logspace.lean) proves all four statements. The theorem
`Detector.InputSize.middle_lower` quantifies over arbitrary left and right
tail periods and cuts. Translating the whole row just translates the cuts.
The argument also applies to the `queueWords` presentation by
[`queue_read`](QueueTransfer.lean).

[`Transducer.Runs.length_lt`](LogspaceCounting.lean) counts configurations
of a deterministic machine with a read-only input and a write-only output.
A transition emits at most one bit. Each emitting configuration must be
distinct from all later ones since it has strictly more output remaining.
The terminal configuration also counts. Thus fewer than $N$ bits can be
printed if the reachable configurations inject into $N$ codes.

[`InputSize.no_small_printer`](LogspaceLower.lean) combines the two bounds.
For every coefficient $C$ there is an input of length $n=2^{2C+1}-1$
on which every presentation requires more middle bits than
$2^{C(1+\lfloor\log_2(n+1)\rfloor)}$. This rules out even printing
just the middle, with arbitrary tail periods and cuts, in any
deterministic model with that configuration bound.

[`TM.TuringLogspace.bounded`](TuringLower.lean) encodes the control
state, both head positions and the work tape up to the space bound.
All later cells remain blank by induction on reachability. The input
is fixed for this count, and the output cannot affect the next step.
The resulting bound gives [`InputSize.not_turing_logspace`](TuringLower.lean)
for the original starts, even when the transcript includes extra bits.
Succinct descriptions and different initial rows remain possible.

## An alternative program that expands its own input

Keep the 151-symbol deletion-two alphabet, the 396 phases, the bit frames
and the physical pitch. A tag step deletes two letters and appends the
production of the first. Phase 98 with a one records deletion of the
distinguished letter 98 in the active position. We want to reach the
ordinary interpreter input **after** generating the exponentially long
right counter internally, without firing that event on the way.

For a fixed source machine the interpreter's left tape depends only on
the machine. Its numerical value $l$ is a constant, however large. The
scanned interpreter bit is false. The remaining variable is the right
counter $r_*$. All letters below refer to the new deletion-two production
table, before conversion to a binary queue.

### Folding duplicate productions

Write $f$ for an idempotent map identifying 17 letters with letters having
the same old productions. The exact assignments are in
[LogspaceLoader.lean](LogspaceLoader.lean). On a retained letter use its
old production with $f$ applied to each output. The freed letters are
available for the loader. For each old letter $a$, the new production of
$f(a)$ equals the image of the old production of $a$. Also $f(a)=98$ iff
$a=98$. Consequently folding commutes with every tag step and preserves
the signal. `Detector.Loader.table` and `step_fold` check these properties.
Every new production has length at most four.

### The loader

Here are the 17 freed letters and their productions. The numerals 0, 1,
2 and 3 in the output are retained letters, respectively the guard,
the uncoloured head, the left letter and the right letter in interpreter
state zero.

| Name | Code | Appendant | Name | Code | Appendant |
|---|---:|---|---|---:|---|
| H | 18 | VV | J | 19 | 0 1 |
| V | 20 | HJ | U | 39 | WW |
| L | 40 | 2 2 | W | 46 | UL |
| A | 47 | BD | C | 56 | DBZ |
| Z | 57 | empty | B | 58 | AZ |
| D | 59 | CZ | P | 60 | IF |
| I | 69 | PZ | F | 70 | PZRE |
| R | 78 | TT | E | 79 | 3 3 |
| T | 80 | RERE | | | |

Represent a binary vector $x$ by the concatenation $S(x)$ of `AZ` for
zero and `CZ` for one. Start a pair of sweeps with

$$
\texttt{HJ}\ (\texttt{UL})^l\ \texttt{00}\ S(x)\
\texttt{PZ}\ (\texttt{RE})^r\ S(y).
$$

Initially $r=0$. In a sweep, consume all old letters. For odd length the
last deletion discards the first letter of the accumulated output. This
works here because the initial head letter always emits a nonempty word.

The first sweep changes the two kinds of stream pairs to `BD` and
`DBZ`. All other pairs give pairs. In the second sweep, the starting
parity at a stream block is the XOR of all previous input bits, continuing
across the two streams. On even parity, `BD` emits `AZ` and `DBZ` emits
`CZ` followed by nothing from `Z`. On odd parity the two outputs exchange.
Hence the new concatenated vector is the inclusive prefix XOR of $xy$.
Let $b$ be its last bit in the first stream and $c$ its last bit overall.

The intervening `IF` contributes `PZ` and, for $b=1$, one extra `RE`.
Each `TT` gives two copies of `RE` at either parity. Thus $r$ becomes
$2r+b$. The second sweep has odd input length exactly for $c=1$. In that
case it trims the leading `H`. Otherwise the output is again the starting
form. These are `initial_sweep` and `double_sweep` in the Lean file.

After the trim, the single leading `J` makes the second letter of every
remaining pair active. The stream letters and `PZ` disappear. The odd
sweep discards the initial 0 from the output of `J`, leaving exactly

$$
1\ (2\,2)^l\ 0\,0\ (3\,3)^r.
$$

This is the folded input of the interpreter with counters $l,r$ and
scanned bit zero, as checked by `release_sweep` and `initial_word`.
During loading each active letter belongs to the 17 new letters or is
the guard. Even in the last deletion of an odd sweep only the second
letter comes from the fresh output. No active letter during loading
can be 98.

Printing and loading have different costs. With $m$ input bits to the
right of the head, the release sweep consumes $r_*$ pairs $\texttt{RE}$,
where $r_* \ge 2^{28m+155}$. Even a machine that halts immediately
incurs this cost.

For a fixed machine and initial state, the
[written analysis in Appendix B](../../papers/rule54/implementation.tex)
gives $\Theta(r_*)$ tag deletions through release. For two streams of
$N$ bits each, the initial queue contains $4N+2l+6$ frames of 198 bits
and three pads of 396 bits. Including padding, the sweeps take
$R=\Theta(N\,93^{2N})$ binary queue reads. Each discarded frame in the first sweep produces
a padding token that gives 93 more such tokens on the next sweep.

The time for a read is proportional to the current distance between
the program and receiver fronts. Starting with $u'$ bits in the queue,
the first $R$ reads take $\Theta(Ru'+R^2)$ elementary Rule 54 steps
for $R\ge1$.
For a fixed machine and state the release checkpoint therefore takes
$\Theta(N^2\,93^{4N})$ elementary steps. At that checkpoint the old
trailing pads and the first fresh frame of $\texttt{01}$ have been
consumed. This written estimate concerns loading alone.
[Physical.lean](Physical.lean) checks the sequence of checkpoints
and crossings used in the detection proof.

### Choosing the streams in logspace

Let $N$ be the least power of two at least the length of the interpreter's
right tape. Pad the binary digits of $r_*$ with leading zeros to length $N$
and call them $b_1,\dots,b_N$, most significant first. Take

$$
x_{N-k}=\bigoplus_{j\subseteq k} b_{N-j},\qquad
y_i=1\oplus x_i \qquad(0\le k<N,\ 1\le i\le N),
$$

where $j\subseteq k$ means every set bit of $j$ occurs in $k$.

To see why this streams the bits in the required order, work over
$\mathbb F_2$ on vectors of length $2N$. Write $D$ for the right shift
with zero insertion on the left. The inclusive prefix operator is
$T=(I+D)^{-1}$. Since $D^{2N}=0$ and $N$ is a power of two,
$T^N=(I+D^N)^{-1}=I+D^N$. Therefore for $0\le k<N$,

$$
T^{N-k}(xy)=(I+D)^k(x\,\mathbf 1).
$$

Here $x\,\mathbf 1$ denotes $x$ followed by $N$ ones. Expanding the
product of $I+D^{2^i}$ over the set bits of $k$ gives the shifts by
precisely the submasks of $k$. Entry $N$ is
$\bigoplus_{j\subseteq k}x_{N-j}=b_{N-k}$. Each strict submask occurs
an even number of times in the double sum. Entry $2N$ is one exactly
when $k=0$. Thus the counter receives all $N$ bits in order and the
first trim occurs on the final pair of sweeps. In particular, release
returns $r=r_*$ and no earlier release can occur.

In [LogspaceSchedule.lean](LogspaceSchedule.lean), `Detector.Loader.planned_input`
verifies the full schedule through release. The proof counts from the
right, indexing the least significant bit by zero. It runs the prefix
scan backwards using $\Delta f(i)=f(i)\oplus f(i+1)$. For the Pascal
transform $P(f)(i)=\Delta^i f(0)$, induction gives
$\Delta^k(P(f))(i)=\Delta^i f(k)$. Setting $i=0$ gives the required
inversion. `diff_split` verifies the identity
$\Delta^{2^m+k} f(i)=\Delta^k f(i)\oplus\Delta^k f(i+2^m)$, so
successively splitting off the highest set bit visits exactly the submasks.
`Quiet` records that each active letter in each sweep differs from 98.

For a machine with $n$ states, `Detector.Loader.tape_upper` proves that
the right tape has length $d\le 48m+480n+76$, where $m$ counts the
source tape cells outside the head. `width_spec` and `width_bound`
give $d\le N\le 2d+1$. The right tape's tokens can be
enumerated from the scanned bit and a scan of each input ray, reversing
one ray as in `Clockwise.around`. Counting and rescanning gives any
requested digit with logarithmic workspace. For each index $k$, loop
over $0\le j\le k$, XORing the digit at index $j$ into a single bit
whenever the bitwise AND of $j$ and $k$ equals $j$. [LogspacePascal.lean](LogspacePascal.lean) proves
this implementation as `Detector.Loader.pascal_short`. Its tail-recursive
loop counts down from $k$ through zero. It stores one accumulator bit
and takes the current digit from a rescan of the input. Thus the two streams and the
initial tag word of length $4N+2l+6$ (checked by `planned_length`) can
be written in logspace.

### From the modified queue to elementary Rule 54

Apply `Weighted.seed` and `Weighted.encode` to this tag word. Each
ordinary letter takes 198 bits, and the three protective padding tokens
take a total of 1,188 bits. Every tag production still has length at
most four. Its weighted binary appendant ends in a one and has weight
1,233 by `Weighted.appendant_ends` and `Weighted.appendant_weight`.
In [LogspaceSignal.lean](LogspaceSignal.lean),
`Detector.Loader.Signal.halting_iff` proves that the source machine
halts iff some binary deletion has phase 98 and reads a one. This
includes the loader, the interpreter and all the padding steps. The
proof works for any exponent with a large enough stream. The
logspace compiler uses `Detector.Loader.compact t (Detector.Loader.width t)`
on the interpreter tape $t$. The fixed left
program now encodes these modified appendants. The receiver word on the
right is unchanged. One can print the middle in reverse slot order,
recomputing each data bit as needed. Slot length and both tail periods
are constants, so this gives three explicit words in logspace.

The modified cycle has 56,933,154 stations, with 20,864,914 before phase
98. At offset 106,009 from each phase front, counting through the next
phase if needed, 393 stations are again the subtractor of charge 3.
The exceptions are 41, 92 and 98. Bit 9 is zero precisely for phase 98.
In [LogspacePhase.lean](LogspacePhase.lean), `Detector.Loader.same_probe`
checks that the selected station coincides with the original one in all
396 cases, including the wrap to phase zero. `Detector.Loader.phase_test`
proves the bit test for this bank.
The phase-98 batch itself is unchanged and has 165,819 stations, so it
contains the whole unused program prefix required for the word.

The [loader replay](variants/LoaderGeometry.lean) specializes the physical
orbit proofs to this table and seed. It uses the original
kernel-verified collision manifest. The proof of
`Detector.Unrestricted.three_words` includes startup, every intervening
elementary tick and every spatial translation. Check both the program
and the starting row in [LoaderAudit](variants/LoaderAudit.lean).

### Combining the compact input with the short marker

[`Combined.rules`](CombinedRules.lean) replaces the production of
letter 98 by the singleton list [4] after folding the interpreter and
adding the loader. The compact seed is unchanged. The queue transitions
agree until the first positive read at phase 98. The bank has 56,932,869
stations, with 20,864,914 before phase 98. At index 2,049 the charge is
four for phase 98 and three for each other phase.

[`Combined.tape_both`](variants/CombinedAudit.lean) fixes a single
transducer, then quantifies over its inputs. Its output is the exact
packet of the three spatial words. The [shared printer proof](variants/LoaderPrinter.lean)
gives both marker choices fixed nonempty periods and the same linear
upper bound on the middle. On the restored row, halting is
equivalent both to a match of the [short literal word](ShortLiteral.lean)
and to a match of the eight probes. Each match can occur at any time
and position. The [shared comparison proof](CommonWord.lean) includes
all three padding cells and is replayed with the short marker for either seed.

### Counting output and workspace

For $n$ source states write $l$ for the numerical value of the interpreter's
left tape, which depends only on the machine. Let $m$ count the source
tape cells outside the head. By
[`compact_linear`](LogspaceSize.lean) the binary seed length $u$ satisfies

$$
u\le 76032m+396l+760320n+123552.
$$

The [three-word representation](UnrestrictedWords.lean) has exactly
$4P(u+1)-4$ elementary cells in its middle. Both tail lengths are fixed
constants. In the loader replay, `Detector.Loader.middle_linear` gives
the corresponding explicit upper bound in elementary cells. This is a
space-complexity result for fixed machines. The constants are too large
for practical printing.

### The verified printer

The input is a binary word of length $n$. The head starts on its first
bit, the rest lies to its right and all other cells are blank. The empty
input starts on a blank. The machine and initial control are fixed before
choosing the word. A separate end marker can be supplied in an input
encoding when trailing blanks carry information.

1. [The language](LogspaceRegisters.lean) has two scalar arguments per call,
   literal tables, read-only input access, bounded arithmetic, comparison,
   calls, descending sums and parity loops. A writer contains one length
   expression and one bit expression. [The closure proofs](LogspaceWriters.lean)
   implement concatenation, reversal, removing the first bit, substitution
   of two fixed blocks of possibly different lengths, and the Pascal streams.
   A bit request can rescan earlier blocks to find an offset. No intermediate
   word has to be stored.
2. [The compiler](LogspaceCompile.lean) expresses the right interpreter tape
   and the padded seed using these operations. [The physical layout proof](PrintLayout.lean)
   splits the middle into a fixed prefix of $4P-4$ cells, one block of $4P$
   cells per bit of the reversed queue tail, and one final block for the
   original queue head. This last block includes the initial pulse. The
   two outer words are fixed. [The serialization](LogspacePrinter.lean)
   writes each data bit $b$ as $0b$ and ends each word with a single one.
   The left period is printed in increasing spatial order. The proofs
   `unpack_packet` and [`Words.restore_spatial`](LogspacePrinter.lean)
   recover all three words, including the left period's internal reversal.
3. [`Loader.printable_compact`](LogspaceCompile.lean) gives a writer for
   each word and a fourth writer for the whole packet. For each requested
   output $f$ the proof supplies a fixed writer $p$ and coefficient $c$
   such that $p$ prints $f(w)$ for every input $w$ and every positive
   register limit $B\ge c(|w|+1)$.
4. [`Loader.Printable.to_turing`](TuringLogspace.lean) uses this guarantee
   at the limit $B=(c+1)(|w|+1)$ computed by the tape machine.
   [`TM.writer_logspace`](TuringLogspace.lean) proves that this machine
   halts and prints exactly the writer's output within the space bound.
   Applying this step to all four writers gives `Loader.tape_compact`.
5. [The physical replay](variants/LoaderAudit.lean) decodes that exact
   packet and proves the halting equivalence on the resulting row, for
   the contiguous word and for the eight probes. The space bound concerns
   printing the row. Neither the source machine nor the Rule 54 evolution
   has a time bound here.

### From writers to a single work tape

[`TM.TuringLogspace`](Turing.lean) quantifies over one finite control,
finite work alphabet and deterministic table fixed before the input.
The read-only input has two endmarkers. The work tape is semi-infinite
and initially blank. Each transition sees the control, the scanned
symbols and a work-origin flag. It writes one work symbol, moves each
head by at most one cell and may emit one bit. The space condition bounds
the work head in **every reachable configuration**, including the last.

The compiler translates the two expressions of a writer directly to
a finite transition table. The argument accounts for the space used
to compute each transition.

1. [Static allocation](TuringExpr.lean) gives a fixed register program
   for the length expression and successive bit requests. A call uses
   higher-numbered registers for its temporaries. Each loop reuses the
   same registers. [Finite control](TuringControl.lean) implements
   sequencing, branching and iteration by connecting transition tables.
2. [The work alphabet](TuringTracks.lean) holds one binary digit per
   register in each allocated column, least significant digits at the
   origin. The first unallocated column is blank. A sweep performs a
   copy, addition, subtraction, bitwise AND or comparison. The control
   carries one bit forward and returns the head to the origin. Six
   [reserved tracks](TuringSim.lean) hold the comparison result, zero,
   one, input length, saturation limit and a temporary value.
3. [Initialization](TuringInput.lean) scans the input and constructs
   $B=(c+1)(n+1)$ on the blank tape. Input requests move the input head
   to the selected position or the endmarker, then rewind it.
   [Literal and table routines](TuringLiterals.lean) use finite control.
   [Arithmetic](TuringArith.lean) compares before subtracting and caps a
   sum after adding. [Rounding](TuringRound.lean) doubles a temporary
   power of two. The largest temporary needed is at most $2B+1$.
4. [The compiler proof](TuringCompile.lean) preserves the transcript and
   restores both head positions at command boundaries. Write
   $\ell(z)=1+\lfloor\log_2 z\rfloor$ for $z>0$ and set
   $K=\ell(2(c+1)+1)+\ell(n+1)$. Then $2B+1<2^K$.
   [`TM.assemble_exec`](TuringLogspace.lean) permits at most $K+1$
   work cells, including the first blank. The machine receives no
   space budget or input length. The proof also covers $n=0$.

The row printer fixes the source machine and initial control. Its
constants include the fixed tables of the physical layout. The space
bound applies to the compiled tape machine. Evaluating the Lean list
definitions directly can use much more space.

### Separate register-machine results

[`LogspaceMachine.lean`](LogspaceMachine.lean) gives an independent
execution model for the same writers. A [stack of bounded depth](LogspaceExecution.lean)
records calls and loops. [Fixed control labels](LogspaceControl.lean)
and a [state decoder](LogspaceBits.lean) give logarithmic encodings of
reachable configurations. The joint audit retains the corresponding
upper and lower bounds and the comparison with the tape machine.
Neither tape bound nor the compact physical replay depends on this model.

### One packet for the planar tests

The intermediate result [`CA.Weak.Planar.filled_bound`](PlanarLogspace.lean)
fixes a decoder and three observers per host. For each binary source
machine and initial state, a logspace transducer prints a self-delimiting
packet of linear total length. The grid test, the sparse pattern and the
[fully specified square pattern](SquareTest.lean) all use the same decoded plane.
Their times and positions can differ.

- The 296 direct and 26 circuit classes use the long marker. The
  [compact grid](LoaderGrid.lean) has new bank offsets. The
  [alignment proof](LoaderAlignment.lean) gives the three grid samples,
  the eight unrestricted probes and four extra bits at the intended
  alignment. The square uses the entire interval from $\ell-2$ through
  $h+1$. [PlanarRows](PlanarRows.lean) applies the catalogue to this row.
- The thirteen intrinsic classes use the [interpreter tape](AlarmPrinter.lean)
  and one alarm block table. At the first trigger the two neighbouring
  columns have no head, giving [three distinct grid sites](AlarmGrid.lean).
  [The column invariant](FourCells.lean) fixes the whole square south of the tape.
- In 82 classes the start agrees with the empty-input start outside a
  rectangle of constant height and linear width. The proof uses absolute
  phase on both tails, including for reflected circuits.

The [planar replay](variants.py) recompiles the compact bank and its
dependents under `Compact`. The original and compact proofs share elementary
Rule 54, the machine model, transducer semantics and packet format.
[PlanarAudit](variants/PlanarAudit.lean) checks both counts together.

### Literal rectangles for arbitrary binary inputs

[`CA.Weak.Literal.theorem_L`](../Computability/TheoremL.lean) proves
all three guarantees of census Theorem 7.2. For each of **650 rules in
335 exchange classes**, one logspace transducer prints at most five
tiled rectangles using $O(n+1)$ bits on every $n$-bit input. Each of
three fixed observations on that start is equivalent to membership in
[`InstanceBinary.haltingCode`](InstanceBinary.lean).

- Three distinct horizontal sites match on a fixed affine spacetime grid.
- A nonempty pattern of at most twelve distinct sites matches anywhere.
- A square pattern with every cell prescribed matches anywhere.

[`literal_pair_exact`](../Computability/TheoremL.lean) takes an entry
$(m,k)$ of [the catalogue](ObserverCounts.lean). For both colour choices
of rule $m$, the sparse observation of that same start has exactly $k$
[distinct coordinates](DistinctObservers.lean). The corollary
[`literal_ten`](../Computability/TheoremL.lean) restricts this guarantee
to 334 classes (648 rules) with $k \le 10$. These are witness sizes.
No lower bound on other observers follows.

The unrestricted searches include time zero. A malformed description
fails all three tests. The printer still halts and produces a valid plane.

**One machine for all descriptions.** The [binary codec](InstanceBinary.lean)
includes the entire transition table, initial state, scanned bit and two
length-prefixed tape lists. [Language](../Computability/Language.lean)
proves that the valid halting strings form a computably enumerable set.
[`CA.Effective.fixed_interpreter`](../Computability/Interpreter.lean)
uses Mathlib's machine translations to obtain a single binary machine
recognizing this set. Its input has two fixed blocks followed by one
block per bit, all of the same positive width. This distinguishes the
empty string from `0` and preserves trailing zeros.
[`OnTapes.uniform`](../Computability/TheoremL.lean) applies the
[composition proof](PlanarPrinter.lean) to this substitution. The logspace
bound covers printing the initial configuration. The interpreter runs
during the simulation.

**What gets printed.** [`Rectangles.serialize`](AlarmRectangles.lean)
writes the count, then the bounds of two half-open intervals, two
positive tile dimensions and all tile bits in row order for each rectangle.
[`ValidPartition`](PrintedRectangles.lean) requires a lattice site in every
record, a valid tile in each, and exactly one covering rectangle of the right
colour at each coordinate. It applies both to input-dependent tiled outputs
and to fixed reference planes. A tile uses the absolute coordinate residues, including
at negative coordinates.

- For the 296 direct and 26 circuit classes,
  [WindowRectangles](WindowRectangles.lean) puts the variable middle
  between symmetric cuts $-A$ and $A$, with $A$ a multiple of a common
  horizontal period of the two tails. The central tile prints columns
  $0,\ldots,A-1$ before $-A,\ldots,-1$. Vertical repetition needs
  three rectangles. Bands and circuits add the regions above and below.
  [PixelAccess](PixelAccess.lean) handles the three-bit window and
  reflection. [WindowPrinter](WindowPrinter.lean) prints all bounds,
  dimensions and rows.
- For the thirteen intrinsic classes,
  [AlarmRectanglePrinter](AlarmRectanglePrinter.lean) prints a central
  tape tile and four regions tiled by the blank block.
- For **82 classes (152 rules)**, a second logspace transducer prints
  the bounds, dimensions and [bitmap of flips](ChangePrinter.lean) for
  one finite rectangle, without a count. Its height is bounded by a
  constant and its area is $O(n+1)$. The reference plane comes from
  the fixed machine on the empty tape word, before input substitution.
  Flipping the indicated cells gives the start used by all three tests.

[LogspaceAccess](LogspaceAccess.lean) proves indexed access, signed
arithmetic, tabulation and composition of writers.
[PrintedPlane](PrintedPlane.lean) states both output contracts and
derives the tape-space and output-length bounds. These proofs check the
serialized output and its meaning on the whole plane.
[Planar Appendix G](../../papers/census/census-printing.tex) gives the encoding
and cut formulas. The change format uses one bit per cell of the box.

**What remains on paper.** The
[logspace completeness corollary](../../papers/census/census-logspace.tex)
includes checking arbitrary tiled descriptions and enumerating
occurrences. These arguments and the general finite-alphabet extension
of the elementary row result remain outside the Lean theorem.

### Reproduction

Run the following from the repository root, with a trusted retained
kernel build in `BUILD`.

```sh
python3 -B lean/Rule54/check.py --reuse "$BUILD"
python3 -B lean/Rule54/variants.py loader --reuse "$BUILD"
python3 -B lean/Rule54/variants.py combined --reuse "$BUILD"
python3 -B lean/Rule54/variants.py loader2 --reuse "$BUILD"
python3 -B lean/Rule54/logspace.py
```

The first command checks both space bounds and runs
[270 small tape executions](TuringTests.lean) against the writer semantics.
The next two check the compact program with each marker. The fourth
checks the program that loads both counters from binary digits
([Rule 54 Proposition 29](../../papers/rule54/rule54.pdf#page=20),
[`tape_both`](variants/Loader2Audit.lean)).
The Python program tests literal pair deletion, checks the stream
calculation on longer vectors by linearity and reconstructs the modified
station program, for both loaders. The word of 304 cells needs the
[interior replay](interior/README.md#run-the-checks) as well. See [Unrestricted.md](Unrestricted.md) for the two
other programs and the scope of the planar transfers.

### Checking census Theorem 7.2

Start at the repository root with the [two Lean toolchains and build
prerequisites](README.md#reproduce-from-the-repository-root). For a
fresh build use a new directory for each retained output.

```sh
WORK="$(mktemp -d)"
BUILD="$WORK/joint"
python3 -B lean/Rule54/check.py --occurrence --keep "$BUILD"
python3 -B lean/Rule54/variants.py planar --reuse "$BUILD" --keep "$BUILD/planar"
```

If you already have a trusted joint kernel build, set `BUILD` to that
directory. To add the occurrence proofs, run
`python3 -B lean/Rule54/check.py --occurrence --reuse "$BUILD"`.
The planar replay must be retained at `$BUILD/planar`. Skip the steps
whose outputs are already current.

Prepare the [pinned Mathlib clone](../Computability/README.md#run-the-checks)
and set `MATHLIB` to its path. Use revision
`37df177aaa770670452312393d4e84aaad56e7b6` with unchanged tracked
files and all four cache targets, including `Mathlib/Computability/TMToPartrec.lean`.
The combined Strong library is unnecessary for this check.

```sh
python3 -B lean/Rule54/printed.py --joint "$BUILD" --mathlib "$MATHLIB" --keep "$BUILD/printed"
```

[`printed.py`](printed.py) trusts the retained imports and recompiles
the printer and computability modules with Lean 4.23.0. The final
[axiom audit](../Computability/TheoremL.lean) permits only `propext`,
`Classical.choice` and `Quot.sound`. With `--keep`, choose an unused
output directory. Its `sources.json` records the toolchain, Mathlib
revision, source hashes and hashes of the joint and planar manifests.
For a client importing `Computability.TheoremL`, export the printed
`LEAN_PATH` and `ELAN_TOOLCHAIN=leanprover/lean4:v4.23.0`.
Omit `--keep` to run the final check in a temporary directory.
