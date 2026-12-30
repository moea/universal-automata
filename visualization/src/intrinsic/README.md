# Intrinsic universality microscope

Playback continues as you move between scales, re-encode a cell or return to its parent. Click a cell to select it. Pause to hold a particular instant while you explore. A new **Two waves** block starts at tick zero and keeps the current play or pause setting.

**Two waves.** Change any of the five inputs, or select a target by Wolfram number from 0 to 4095. Open **Examples and timing**, choose **Opposite pair**, then switch between 3474 and 3506. Only 3506 keeps the live centre. The difference is bit 5, survival with two opposite neighbours. Table B marks crossings with dots and vetoes with crosses. Click its inset to try the input triple of a column and the east and south inputs of a row. The inset can be hidden to select the underlying operations.

The [model](model.ts) updates a periodic 3 × 3 array of simulated cells. The four corners start in state zero. The central block receives every incoming bit from an adjacent block. The displayed paths trace places where a signal actually appears at some tick during the round. The bright moving beads show the current signals. At tick 200, only the two bits at the new storage site remain.

**Operation.** Click a location and open its tick, or double-click to descend. By default the microscope looks for an active instant, preferring two inputs at once. Under **Display and guide**, clear **Pick an active step** to inspect the exact current instant. The 13 × 13 operation uses a literal triple of masks. All outgoing bits at its 26 boundaries and both final masks are checked. Open **Operation cases** to try operations outside the nine used by the layout.

**Host tile.** Select a pass or gate, then choose any of the thirteen representatives. The [physical replay](host.ts) supplies one exterior line from each recorded seam. It checks the adjoining interior line at every step and the entire tile at reset. Differences are measured relative to the empty plane, the alternating plane for 595 and 603, or the four-phase background for 474. **Raw · still** reveals the actual cells on a paused frame.

**Re-encode.** Select a pixel and a new host. Its current bit and its four actual neighbours form a new target input. At an edge these include the recorded exterior values. At the final frame the last available transition is used. The new block predicts the selected physical cell's next state. It replays a single local update, with the other four corners again set to zero. The **Full-plane costs** section multiplies the factors from Theorems 2 and 4. Returning to the parent regenerates its former tile, position and clock.

## Checking the data

From the repository root run

```sh
python3 -B visualization/src/intrinsic/extract.py --check
cd visualization
bun test src/intrinsic
```

[The exporter](extract.py) reads the masks and recorded seams from the Lean sources using the independent Python replays. Omit `--check` to regenerate `witnesses.json`. The browser checks the displayed instance. The test suite exercises 832 logical cases and 128 physical cases in each of 13 rules, plus the routing and recursive sampling examples. The [formal results](../../../lean/Universal/README.md) cover the all-configuration simulations.
