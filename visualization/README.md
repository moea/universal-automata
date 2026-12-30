# Automata

Three interactive companions to the papers in this repository. From this directory run

```sh
bun start
```

Open the local URL Vite prints, usually [127.0.0.1:5173](http://127.0.0.1:5173). A fresh checkout needs `bun install --frozen-lockfile` once, using Bun 1.3.14. The browser needs WebGL 2. Fonts, scripts, simulation data and PDFs are served locally. No Lean build is needed to explore.

## Rule numbers

The visualization and the papers use [Wolfram’s numbering](https://wolframscience.com/nks/notes-5-2--symmetric-5-neighbor-2d-cellular-automaton-rules/) of the 4,096 planar rules. From the least significant bit to the most significant, the transitions are **B0, S0, B1, B2o, S1, S2o, B2a, B3, B4, S2a, S3, S4**. B and S stand for birth and survival. With two live neighbours, a marks an adjacent pair and o an opposite pair. For example, toggling B2o adds or removes 8, taking rule 595 to 603 and back. Elementary Rule 54 keeps its usual numbering.

Open the Atlas field notes with **?** to see the sum for the selected rule and its identifier in Lean. The [converter](src/numbering.ts) translates at the interface. Simulations and certificate files use Lean’s `Rule.ofNat` identifiers, which group all births before all survivals. The [command-line converter](../papers/wolfram.py) translates between the two conventions.

## Where to start

**[Atlas](http://127.0.0.1:5173/#atlas)** opens first. All 4,096 rules evolve from a common editable seed on separate periodic 64 × 64 grids. The matrix uses Gray code on each axis, with births across and survivals down. Height and colour show the mean fraction of unlike neighbour pairs over ticks 12–17. Lit points show departures from the evolving blank grid. The inspector shows actual live cells.

- Try **One bit away** at tick 18. Each panel compares the current rule with a rule that differs by one bit, in order from the lowest bit to the highest. Click any panel to continue from that rule. A match at one tick says nothing about other seeds or times.
- Click **Spacetime** or the rule preview to play from tick zero at the selected speed. Click again to restart. Drag **Depth** to cut into the last 64 ticks. Rotate by dragging. Choose live cells, changes, or departures from blank.
- **Explore** offers colour exchange, activity and construction families. The exchange map shows the smaller Wolfram number in each class. The catalogue distinguishes 335 proved classes from the conditional Cook case. An unclassified rule lies outside these constructions.
- In [296 worlds](http://127.0.0.1:5173/#transfer), edit the periodic 24-bit row and compare each independently evolved host with elementary Rule 54. The 296 direct classes account for 572 rule numbers including exchange. The other 39 proved classes use circuits or intrinsic simulations.
- In [Eight probes](http://127.0.0.1:5173/#detector), compare phases 98 and 92 at the crossing. Only the program marker distinguishes them. The shorter construction opens first. The four windows omit the long intervening gaps. [Band cut](http://127.0.0.1:5173/#detector?wolfram=2142) lets you move a boundary through the five-row encodings for 2142 and 1953.

**[Machine](http://127.0.0.1:5173/#machine)** runs one command of the 15-state interpreter on a five-bit tape. Toggle +2 and watch the echo from slot 621 change the read at 1133. Select **Cancellation** for the two returns at 593. **Follow echo** is the only camera tracking sequence and runs on request. **Local ticks** evolves physical contacts under 595 or 603. The overview computes at slot boundaries and skips the full physical routing between devices.

**[Universe](http://127.0.0.1:5173/#intrinsic)** takes any of the 4,096 rules as a target. Descend from the two waves through an operation to one physical tile in any of thirteen hosts. Re-encode a pixel using its actual neighbourhood. Each descent replays a local update with recorded boundary data. See the [microscope notes](src/intrinsic/README.md) for the precise scope.

## Controls

- Drag to pan or orbit according to the hint under the timeline. Use the wheel or pinch to zoom. In Atlas, double-click a rule to centre it.
- Space toggles playback, arrow keys step the clock and R rewinds. I opens the inspector, 0 recentres, + and − zoom, F toggles fullscreen and ? opens field notes.
- The inspector starts closed on narrow screens. Reduced motion starts playback paused.
- Copy the URL after selecting a rule. Examples include `#atlas?wolfram=2142`, `#intrinsic?wolfram=3474&host=3506`, `#machine?wolfram=603`, `#transfer?wolfram=604` and `#detector?wolfram=1953`. These links save rule choices only. Older links using `?rule=` still open the same simulations and are rewritten with `?wolfram=`.

## Verification

```sh
bun run check
bun test
bun run build
```

The build emits `dist/` with relative links so the site can be served from a subdirectory. For the browser checks, leave `bun start` running and use a second terminal in this directory. Set `BASE_URL` if Vite chose another port.

```sh
bunx playwright install chromium
node tests/browser.mjs
node tests/gpu.mjs
```

The unit tests reconstruct Wolfram’s bit order from the 32 crosses and check both simulation paths, number conversions and old links for every rule. The GPU check reads back every rule at ticks 1, 3 and 2 and samples longer forward and backward seeks, including a seed change. It compares the packed WebGL output with the scalar torus implementation. The interaction test visits all five scenes, checks rule selections and links, verifies the two marker spans and opens the manuscripts.

The browser uses the [Lean catalogue](../lean/Rule54/aliases.csv) directly. To check the physical witnesses and regenerate the direct codes after a proof change, run

```sh
python3 -B src/intrinsic/extract.py --check
python3 -B src/transfer/extract.py
```

The interactive experiments illustrate finite instances. Field notes link to the papers and formal sources for the statements about all configurations and times.

## GitHub Pages

GitHub Pages publishes the root of the `gh-pages` branch. The source lives on `main`. From this directory in a fresh clone, set up the separate worktree once.

```sh
git fetch origin gh-pages
git worktree add --track -b gh-pages ../pages origin/gh-pages
```

To publish an update, commit the source changes on `main` first. Check that `../pages` is the clean publishing worktree. The build replaces its contents, including copies of the three manuscripts and the [intrinsic](../papers/intrinsic/optimisations.pdf) and [circuit](../papers/census/supplement.pdf) supplements.

```sh
git -C ../pages status -sb
bun run build:pages
git -C ../pages add -A
git -C ../pages diff --cached --stat
git -C ../pages commit -m "Publish Automata from $(git rev-parse --short HEAD)"
git -C ../pages push origin gh-pages
```

After GitHub finishes deploying, run the browser check against the published URL.

```sh
BASE_URL=$(gh api repos/moea/universal-automata/pages --jq .html_url) node tests/browser.mjs
```
