# Computability of cellular automaton observations

The text uses [Wolfram numbers](../../papers/README.md#reading-a-rule-number). In Lean, `453`, `461`, `1739` and `1227` denote the same four rules as 595, 603, 1087 and 1055 in the articles.

The [finite-start theorem](Reductions.lean) proves completeness for the
computably enumerable sets under computable many-one reductions. It covers
rules 595 and 603, their exchanges 1087 and 1055, and both schedules.
Its inputs are **arbitrary finite lists** of signed coordinate pairs.
In particular the theorem has no promise that an input encodes a machine.
The [serialized encoder](Strong.lean) is primitive recursive in the whole
bit string, including a variable transition table.

```lean
import Computability.Strong
open CA CA.Gate CA.Strong CA.Effective

example : CEComplete (fun s : List (ℤ × ℤ) =>
    ∃ t : ℕ, iter (Rule.ofNat 453).ca.step t (draw s) 0 0 = true) := rule453_complete

example : CEComplete (fun s : Sites => ∃ t, run 1227 (2*t) (neg (draw s)) 0 0 = false) :=
  (complete_for .r461).2.2.1

example : Primrec (binarySites .serial .r453) := binarySites_prim .serial .r453
```

With `import Computability.Marker`, [`CA.Effective.marker_complete`](Marker.lean)
allows the observer to search the entire plane at all times, including
time zero. For every sufficiently large odd integer `L`, the horizontal
pattern **1001** at offsets `0, L, 2L, 3L` gives a complete problem for
595 and 603 on either uniform background. Use **0110** for 1087 and 1055.
Only these four sites are prescribed. The same threshold works in all
eight cases.

## The fixed interpreter for pattern occurrence

[`CA.Effective.fixed_interpreter`](Interpreter.lean) gives one finite
binary machine and start state for the entire [halting language](Language.lean).
It halts exactly on valid descriptions of halting instances. On input
`xs`, the printer emits `pre ++ xs.flatMap block`. Two fixed blocks encode
a marked separator and a leading one. One block per input bit follows in
the original order. All blocks have the same positive width. Malformed
inputs use the same encoding and make the interpreter run forever.

In [TheoremL.lean](TheoremL.lean), `CA.Weak.Literal.OnTapes.uniform`
composes this encoding with the [planar printer](../Rule54/PlanarPrinter.lean).
The resulting `CA.Weak.Literal.theorem_L` fixes one logspace printer per
host across 335 classes. It prints at most five tiled rectangles in linear
output length. The grid test, the sparse pattern and the fully specified
square pattern all use the same plane. In 82 classes a second printer gives
a bitmap of changes to a fixed reference plane chosen for each rule.

## Run the checks

Use Python 3.10 or later, Git and elan from the repository root. The
supplement uses [Mathlib 37df177a](https://github.com/leanprover-community/mathlib4/tree/37df177aaa770670452312393d4e84aaad56e7b6)
with unchanged tracked files. The physical proofs have no Mathlib dependency.

```sh
elan toolchain install leanprover/lean4:v4.23.0
D="$(mktemp -d)"
MATHLIB="$D/mathlib"
git clone --depth 1 --branch v4.23.0 https://github.com/leanprover-community/mathlib4 "$MATHLIB"
(
  cd "$MATHLIB" && lake exe cache get Mathlib/Computability/Halting.lean \
    Mathlib/Computability/Reduce.lean Mathlib/Data/Finite/Prod.lean \
    Mathlib/Computability/TMToPartrec.lean
)
```

If the cache is unavailable, run `lake build Mathlib.Computability.Halting Mathlib.Computability.Reduce Mathlib.Data.Finite.Prod Mathlib.Computability.TMToPartrec` in that checkout.

For the finite-start results use the [combined Strong library](../Strong/README.md#one-import-for-both-layouts).
Skip the expensive `library.py` command if you have retained that library.
Both output directories must be new when building into them.

```sh
LIB="$PWD/lean/Strong/.lake/build/lib/lean"
EFFECTIVE="$PWD/lean/Computability/.lake/build/lib/lean"
python3 -B lean/Strong/library.py --keep "$LIB"
python3 -B lean/Computability/check.py --mathlib "$MATHLIB" --strong "$LIB" --keep "$EFFECTIVE"
```

The final command prints the `LEAN_PATH` to export with
`ELAN_TOOLCHAIN=leanprover/lean4:v4.23.0` for a client. The 19 [basic](Audit.lean)
and 13 [combined](Strong.lean) audit entries and the eight
[marker entries](Marker.lean) allow only `propext`,
`Classical.choice` and `Quot.sound`. The checks trust the compiled dependencies.
For membership and the abstract completeness of K alone, run
`python3 -B lean/Computability/check.py --mathlib "$MATHLIB"` without building Strong.

For [Theorem 7.2 of the census](../../papers/census/census.pdf#page=25),
use [printed.py](../Rule54/printed.py) with the same Mathlib checkout
and a retained Rule 54 build. If `$JOINT` already contains both
the occurrence and planar proofs, run only the last command.

```sh
JOINT="$D/joint"
python3 -B lean/Rule54/check.py --occurrence --keep "$JOINT"
python3 -B lean/Rule54/variants.py planar --reuse "$JOINT" --keep "$JOINT/planar"
python3 -B lean/Rule54/printed.py --joint "$JOINT" --mathlib "$MATHLIB"
```

## How the proofs fit together

All public names below are in `CA.Effective`.

1. [Cone](Cone.lean), [Occurrence](Occurrence.lean) and [FiniteStart](FiniteStart.lean)
   evaluate backward cones by primitive recursion and enumerate witnesses,
   including tick zero. The empty list distinguishes the two schedules on a
   blinking background. Their equivalence is specific to encoded starts.
2. [Complete](Complete.lean) proves `K_complete` for the indices of partial
   recursive functions defined at zero. [Machine](Machine.lean) translates a
   recognizer through Mathlib's stack, single-tape and binary Post machines.
   [Post](Post.lean) numbers the reachable states and implements a stationary
   write by moving right and back. [Source](Source.lean) gives one fixed
   binary machine and a primitive recursive input word for K.
3. [Compiler](Compiler.lean) and [Packets](Packets.lean) turn that word into
   the two U15 tape numbers and the exact physical list. The fixed circuit
   is a constant. In [Reductions](Reductions.lean), `site_reduction` gives one
   primitive recursive map per layout and host, with both schedules, colour
   exchanges and the first-hit guarantee. `complete_for` uses the one-diagonal
   construction. Neither theorem assumes a source or an encoder.
4. For arbitrary serialized machines, [Serialization](Serialization.lean)
   handles the length fields. [Raw](Raw.lean) and [Language](Language.lean)
   enumerate tables and finite accepting runs, proving membership for the
   exact [binary language](../Rule54/InstanceBinary.lean).
   [Bounded](Bounded.lean) and [Parse](Parse.lean) recover a description by
   bounded search and prove agreement with the executable parser, including
   the nonhalting fallback. [Entries](Entries.lean), [Program](Program.lean)
   and [Queue](Queue.lean) handle both U15 tape numbers for variable tables.
   [Strong](Strong.lean) proves `haltingCode_complete`, `binarySites_prim`
   and `serialized_reduction`. These concern the actual ordered lists,
   including their order and multiplicities.
5. [Marker](Marker.lean) proves `marker_reduction` for the serial list
   prefixed by 13 fixed sites, both for arbitrary binary strings and for K.
   To switch backgrounds, `Marker.nextSites` lists exceptions after one
   tick. The list is primitive recursive and at most five times as long.
   The marked start has no match at time zero, so this shift preserves
   the answer. The input to `marker_complete` can be any finite list.

Primitive recursiveness gives no logarithmic space bound. The search used
for the parser proof can be much more expensive than the implementation.
[Finite-Start Computation](../../papers/finite-start/finite-start.pdf) gives the space analysis separately. The [periodic background
theorem](Periodic.lean) proves membership for finite patterns on finite
changes to a fixed periodic plane. General membership proofs for
piecewise-periodic starts and affine grids, and the effectiveness of the
confinement decision algorithm, remain outside this supplement.
