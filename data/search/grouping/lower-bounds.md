# Lower bounds under grouping: programs

Theorem 3.14 of [the intrinsic simulation paper](../../../papers/intrinsic/intrinsic.pdf#page=12)
gives rules $\hat f_q$, chosen before the simulator, for which every simulation of every
grouping by a planar automaton $F$ has $D_q\le C_F\min\{w^2,g^2\}$. Here $w$ is the block
side, $g$ the slowdown and $D_q=q^5\lfloor\log_2q\rfloor$. The bound on $g$ also holds if the $g$
steps simulate any number of steps of the grouping. The proof is in Section 3.4 of the
paper and is checked in Lean.

| Step | Lean |
|---|---|
| a simulation seen from a corner of four blocks | `CA.Readout.CornerSim` in [Readout.lean](../../../lean/Universal/Readout.lean) |
| the family, facts (a) to (e) | [ReadoutFamily.lean](../../../lean/Universal/ReadoutFamily.lean) |
| Lemma 3.17, Lemma 3.18(i) | `shift_short`, `se_same`, `ne_same`, `sw_same`, `rigid` in [SlowdownLower.lean](../../../lean/Universal/SlowdownLower.lean) |
| Lemma 3.18(ii), both counts, one member for both costs | `rigid_orbit`, `few_small`, `few_fast`, `hard_member`, `hard_costs` in [GroupedLower.lean](../../../lean/Universal/GroupedLower.lean) |
| every finite-alphabet simulator | `CA.Grouped.costs_survive_grouping` in [GroupedHosts.lean](../../../lean/GroupedHosts.lean) |
| together with the upper bounds | `CA.Grouped.grouped_costs_optimal` in [MeshHosts.lean](../../../lean/MeshHosts.lean) |

## Programs

They do not replace the proof. Run them from this directory. In the programs `m` is the number
$q_1$ of values.

| Command | Checks |
|---|---|
| `python3 -B family.py` | facts (a) to (e), the fixed points and the additional first step with $i_2$, $\mathrm N_2$, $\mathrm W_2$, for $q_1=2,3$, three random tables each and $T=1,2,3,4,7$; for $q_1=2$ also that the 13 states are closed under the rule |
| `python3 -B family.py --negative` | without any one of ten clauses of the rule some of these facts fail |
| `uv run --no-project --with numpy python -B deduction.py` | Lemmas 3.17 and 3.18(i) in small cases (30 s) |
| `python3 -B counting.py` | the inequalities in the proof of Theorem 3.14, with $q\le7q_1$ and $D_q\le67{,}228\,D_{q_1}$ for $13\le q<20{,}000$ |

`deduction.py` treats the simulator and the encodings as unknown. Each cell of the encoding of a
quadrant is a separate term, and two terms are identified only if locality or the recorded
configurations force it. It finds the following.

- For $Rg=1$ and $Rg=2$ exactly the shifts with $|d_x|,|d_y|<Rg$ are not refuted, and the encodings
  differ only in the regions of Lemma 3.17.
- For $q_1=2,3,4$ with $Rg=1$, and for $q_1=2$ with $Rg=2$ and each of the nine shifts, agreement
  within distance $8Rg$ of the corner forces equal encodings of $\mathrm{SE}_0(v)$ and
  $\mathrm{SE}_0(v')$, as the proof says. Nothing is forced for two equal members or without
  recorded configurations.
- For $Rg=1$ distance 4 already suffices. Without the movers the least distance is 4, 5 and 6 for
  $q_1=2,3,4$. If no change can come from the west, it is 14, the whole part of the quadrant that
  the program keeps.

[`draw.py`](../../../papers/intrinsic/figures/draw.py) runs `family.py` to draw Figure 3.

## Open

The rules are chosen for the purpose. Whether the bounds hold for almost all rules is open, and so
is the time per simulated step if several steps are simulated together, for which the theorem gives
only $\Omega(\sqrt{D_q}/T)$.
