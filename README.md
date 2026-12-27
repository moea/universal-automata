# Thirty-Five Universal Cellular Automata with Two States and Four Neighbours

This repository contains the paper, its proofs in Lean 4, and the patterns it uses.

| | |
|---|---|
| [`paper/paper.pdf`](paper/paper.pdf) | the paper, typeset from [`paper/paper.tex`](paper/paper.tex) (`cd paper && make`) |
| [`lean/`](lean) | the proofs |
| [`data/`](data/README.md) | the patterns as text, for reading and for use in other programs |

## What is proved

| result | statement in Lean | in the file |
|---|---|---|
| **Theorem A**: ten rules, and their exchanges of live and dead, are intrinsically universal | `CA.theorem_A` | [`lean/TheoremA.lean`](lean/TheoremA.lean) |
| **Lemmas 1 and 2**: which rules carry the two signals | `CA.banks_signal_rules`, `CA.wide_signal_rules`, `CA.two_phase_rules` | [`lean/Universal/Signals.lean`](lean/Universal/Signals.lean) |
| **Theorem B**, part 1: in the twelve rules that carry one of them and have B2a on, wires cannot bend | `CA.theorem_B` | [`lean/Universal/Signals.lean`](lean/Universal/Signals.lean) |
| **Theorem B**, part 2: separate pieces do not influence one another | `CA.theorem_B_independent` | [`lean/Universal/Signals.lean`](lean/Universal/Signals.lean) |
| **Proposition 2**: four of the rules of Theorem D, and their exchanges, are not intrinsically universal, even with rectangular blocks and a shift | `CA.proposition_2`, `CA.proposition_2_definition_1` | [`lean/Universal/Freezing.lean`](lean/Universal/Freezing.lean) |
| **Theorem C**: the street automaton U is intrinsically universal | `CA.planar_universal` | [`lean/Universal/Crossing.lean`](lean/Universal/Crossing.lean) |
| **Theorem D**: 25 further rules, and their exchanges, run Rule 110 forever | `CA.theorem_D`; with the numbers of the table in Section 9: `CA.table_D` | [`lean/TheoremD.lean`](lean/TheoremD.lean) |

The two parts of Theorem B share the [local observation in Bend.lean](lean/Universal/Bend.lean). `CA.Piece.rectangle` gives the geometry of each connected component. `CA.stays_inside` proves that no live cell can appear outside their union.

That Rule 110 is computationally universal is Cook's theorem. It is quoted, not proved here.

## The two constructions in Section 6

[The clock construction](lean/Universal/Clock.lean) and [the two-wave construction](lean/Universal/Crossing.lean) share [the 13 by 13 blocks](lean/Universal/CrossingBlocks.lean). Both are included in the default build.

- [CA.Clock.Compiled.bound](lean/Universal/Clock/Bound.lean) gives the exact simulation for a circuit with a valid schedule. Section 6 constructs such a schedule from an arbitrary local rule on paper. The Lean files check the routing, reset and cost, along with [parts of the circuit argument](lean/Universal/Clock/Logic.lean).
- The complete Lean proof of Theorem C uses the more economical two-wave construction. `CA.planar_vn_exact` gives its costs for any nonempty finite alphabet with the von Neumann neighbourhood. For two states, `CA.planar_binary_exact` gives side 1,274 and time 8,232 in U.

## Checking the proofs

Install Lean with [elan](https://github.com/leanprover/elan). It fetches the right version by itself (see `lean/lean-toolchain`). No other library is used, not even Mathlib. Then:

```
cd lean
lake build              # the general theory, with Theorems B and C
lake build TheoremA
lake build TheoremD
```

| command | time | memory |
|---|---|---|
| `lake build` and `lake build TheoremA` together | 1 to 2 minutes | about 12 GB |
| `lake build TheoremD` | about 12 minutes | about 6 GB |

(Measured on a computer with 18 cores.) Each theorem prints the axioms it uses. These should be `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms of Lean, and nothing else; `sorryAx` in such a list would mean a gap.

## What to read

Lean guarantees the proofs, not that the statements mean what the paper says. To check that for Theorem A, read:

1. [`Universal/Basic.lean`](lean/Universal/Basic.lean): cellular automata, `Simulates` and `IntrinsicallyUniversal` (Definition 1);
2. [`Universal/Rules.lean`](lean/Universal/Rules.lean): the 4,096 rules, their numbers, and the exchange of live and dead;
3. [`TheoremA.lean`](lean/TheoremA.lean): the statement.

For Theorem D read `RunsRule110With` in [`Universal/Rule110.lean`](lean/Universal/Rule110.lean), and the statement in `TheoremD.lean`. Section 10 of the paper lists the file for every lemma.

## Licence

- **The paper**, that is, everything in `paper/` including the figures: © 2026 Moe Aboulkheir, licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](paper/LICENSE).
- **Everything else**, including the proofs in `lean/` and the patterns in `data/`: dedicated to the public domain under [CC0 1.0 Universal](LICENSE).
