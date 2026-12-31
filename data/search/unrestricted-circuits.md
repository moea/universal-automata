# Finding a pattern anywhere in the 26 Rule 54 circuit simulations

For each of the 26 hosts of [census Theorem 6](../../papers/census/circuits54.tex), the following argument transfers **any fixed finite Rule 54 pattern containing both colours**. The host pattern has two extra cells on the 25 still-wire layouts and four extra cells on the rule 131 stripe. The argument uses the existing initial planes. Occurrences may start anywhere at any time, including zero.

The general argument below works for arbitrary starting rows. Lean specializes it to the [eight-site Rule 54 detector](../../lean/Rule54/ShortSamples.lean) and the [halting application](../../lean/Rule54/ShortDetector.lean). A [Python check](../check_circuit_occurrence.py) independently tests the finite pictures and also checks a strengthening to a full rectangle.

## The pattern and the forward implication

Take the block width $W$, height $H$, generation time $G$, delay $d$, read column $p$ and colour $v$ of zero from the circuit. Write $s=-1$ on wires and $s=0$ for the stripe. Rows increase downwards. Let the source pattern prescribe $h_\delta$ at offsets $\delta$ from a common origin.

* Specify $v\oplus h_\delta$ at $(p-W\delta,H-1)$ for each source offset.
* For every triple $(x,y,b)$ of this host in `GUARDS`, prescribe $b$ at $(x,y-H)$. The coordinates $(x,y)$ are local to the unused block immediately above the origin block. For example, in 594 the two extra live cells have offsets $(200,-512)$ and $(234,-506)$.

If the source occurrence starts at $Z$ in generation $k$, use the host translate $((sk-Z)W,-kH)$ at time $Gk+d$. [Theorem 6](../../papers/census/census.pdf#page=23) gives the read bits. The upper block has local time $d-G<0$ and shows the untouched block. For 131 the clock is even. The check confirms the guard values in that picture.

## Why a hit determines its own alignment

For the wires group all times together. For 131 use separate groups $q=0,1$ for even and odd times. The generation time 516 is even, so every block has the same clock parity as the entire plane, including at negative local times.

Within one group let $B_i$ be the set of residues $(x,y)$ at which colour $i$ occurs in **some** block history at **some** clock in the group. Let $C_i$ be the corresponding set for caps. Put

$$
 D=(B_0\cap B_1)\cup(C_0\cap C_1),\qquad
 E_i=B_i\cup C_i\cup U_i,
$$

where $U_i$ is the whole residue rectangle if the uniform exterior has colour $i$, and empty otherwise. The exterior is dead on wires and has colour $q$ for 131. Residue coordinates are always taken modulo $(W,H)$.

Suppose the pattern occurs with translate $(X,Y)$ and let $a$ denote its residue pair. The data cells occupy a single physical row, all at the same residue. This row belongs wholly to a block layer, a cap layer or the uniform exterior. The data have both colours, excluding the exterior. Therefore

$$
 a+(p,H-1)\in D,\qquad a+(x,y)\in E_b\quad\text{for every guard }(x,y,b).
$$

The guard tests allow unrelated histories and clocks, even in different types of blocks. This relaxation only adds candidates. The check enumerates all 5,234,264 residue and group cases over the 26 hosts. Only $(0,0)$ survives in each host, and 131 has no surviving odd case.

## Why the aligned data are genuine

At alignment, the read sites are bottom-row cells. The cap bottom and the exterior are constant across a row, so this must be a circuit layer $-k$ with $k\ge0$. The local clock $u=t-Gk$ is common to all its columns. Before activation the read colour is constant. For every triple the finite checks give the following complete table at admissible clocks. Here $a$ is the input bit of this block.

| Host | Read colour $v\oplus a$ | Colour at all other admissible clocks |
|---|---|---|
| 594, 1618 | $u=d,d+1$ | $v$ |
| Other 23 wire hosts | $u\ge d$ | $v$ |
| 131, even clocks only | $u\ge4$ | $0$ |

In particular a spent layer may still give correct data. A hit excludes a constant row, so every sampled position returns the source bit with its prescribed polarity. The block index at offset $\delta$ is $X/W-\delta$. Thus generation $k$ has the source pattern at $sk-X/W$. Neither $X$ nor $Y$ needs to be positive. Complementing the plane and the prescribed colours gives the result for each exchanged rule.

For the eight-site detector this gives **10 cells on wires and 12 in 131**. If the source is a contiguous word of length $N$, one may even use a full $NW\times2H$ rectangle. Reindex its offsets from 0 to $N-1$. The bottom block row contains those symbols in reverse order. At $d$ the entire block depends only on its own input, with the two pictures differing at one or two sites. The upper row contains $N$ untouched blocks. This rectangle contains the sparse test with its guards above the rightmost block. The forward implication prescribes the entire rectangle and the reverse follows by restriction.

## Reproduction and proof boundary

Run from the repository root with Python 3.10 or newer, assertions enabled and a C++17 compiler. The second command selects [Wolfram rules](../../papers/README.md#reading-a-rule-number) 131 and 594 using Lean identifiers `81` and `452`.

```sh
python3 -B data/check_circuit_occurrence.py
python3 -B data/check_circuit_occurrence.py 81 452
```

The [tower assembly](../../lean/Universal/Climb.lean) and [stripe assembly](../../lean/Universal/Stripe81/Assemble.lean) justify using single-block histories at every position. The Python check uses the wire [generator](../../lean/Rule54/Circuits/generate.py) to obtain candidate seams. It independently steps the framed blocks using all eight input triples and both caps, checks both lines of every seam and tests recurrence of the entire framed picture. The time-zero wire picture is fixed with its initial frame held constant. Wire seams become constant by $L$, with the picture repeating from $L$ after two steps. These checks therefore cover all $u\ge0$ as well as all waiting layers.

For 131 the checker uses the three-addition [binary-interface certificate](../../lean/Universal/Stripe81/Finite.lean). It repeats the two idle frames for negative clocks. It checks through clock 534, including equality of the framed pictures at 528 and 534. The [signed-clock construction](../../lean/Universal/Stripe81/Certificate.lean) gives the six-step repetition, preserving parity. The separate two-addition stripe is outside this argument.

The search for guards picked a live site of the idle layout, retained the possible displacements, then chose a second live site to eliminate the remainder. In 131 two dead sites also exclude the odd group. Removing those two sites makes the checker fail on odd clocks.

## Lean certificates

The kernel can check the sparse observer without trusting either the guard search or the mask calculation.

* [CircuitOccurrence](../../lean/Rule54/CircuitOccurrence.lean) proves the transfer for the eight-site detector. It derives the required orbit decomposition from the existing circuit certificates and finite hypotheses on the local histories.
* [CircuitMasks](../../lean/Rule54/CircuitMasks.lean) checks the residue exclusions by rotating the packed pictures. [CircuitCoverage](../../lean/Rule54/CircuitCoverage.lean) checks the masks against each finite history. For variation it suffices to compare each picture with one reference picture of its type and phase. If two pictures differ at a site, at least one differs there from that reference.
* [CircuitWire](../../lean/Rule54/CircuitWire.lean) and [CircuitStripe](../../lean/Rule54/CircuitStripe.lean) check the histories using the original Lean transition function. Each check covers the masks, readout and guard values. The wire proofs are generated separately for each host. The stripe proof includes the two phases of the exterior.
* [CircuitStamp](../../lean/Rule54/CircuitStamp.lean) expresses the initial plane by fixed substitution tables and handles exchanged colours. [SparsePattern](../../lean/Rule54/SparsePattern.lean) turns the test into a literal list of coloured offsets. In [UnrestrictedCensus](../../lean/Rule54/UnrestrictedCensus.lean), `CA.Weak.CircuitOccurrence.unrestricted` gives a uniform bound of 12 cells for both polarities of every entry in `rulesD`.

The 25 wire proofs scan eight block histories and two cap histories each. The stripe also scans its exterior. Across 261 histories this amounts to 362,204 framed pictures for coverage and readout, separate from the 5,234,264 alignment cases. The scan uses whole-picture Boolean operations and retains no list of intermediate pictures.

For the complete replay with a trusted retained kernel build at `$BUILD`, run the following command. The [checker](../../lean/Rule54/check.py) regenerates the 25 wire proofs, checks the stripe, builds the census and audits the axioms. For a fresh build, replace `--reuse` with `--keep` and choose a new directory. Use `--jobs 1` to reduce peak memory.

```sh
python3 -B lean/Rule54/check.py --reuse "$BUILD" --occurrence
```

With an absolute path to such a retained build, one can also regenerate and check an individual wire proof.

```sh
export ELAN_TOOLCHAIN="$(cat "$BUILD/upstream/lean-toolchain")"
export LEAN_PATH="$BUILD/main/.lake/build/lib/lean:$BUILD/proofs:$BUILD/proofs/replay:$BUILD/upstream/.verify"
scratch="$(mktemp -d)"
python3 -B data/check_circuit_occurrence.py 452 --wire-proofs "$scratch/WireOccurrence"
(cd "$scratch" && lean -s262144 -j1 WireOccurrence/R452.lean)
```

Omit `452` to generate all 25 wire proofs. The lighter option `--lean "$scratch/AlignmentChecks.lean"` generates only the residue tests for the chosen hosts, including 131 if selected. Those tests take the masks as inputs. The stronger wire and stripe certificates prove the required coverage as well. The arbitrary-source-pattern generalization and full rectangle are written arguments with finite Python checks.
