import CircuitRectangles
import UnrestrictedCensus

/-! Unrestricted observation in the 26 Rule 54 circuit layouts.
One finite input table and one chart work for every starting row and
every query. The guard counts describe these witnesses, with no
optimality claim. The circuit identifiers here use Lean numbering. -/
namespace CA.Weak.CircuitOccurrence

/-- The stripe (Wolfram rule 131) also has two guards for clock parity. -/
def guardCount (n : Nat) : Nat := if n = 81 then 4 else 2

/-- Recovery of complete rows and tests for contiguous words on one
encoding. The sparse test and its exact size follow from these fields. -/
structure PatternTransfer (c : Chart) (r : Rule) (s : Stamp) (g : Nat) : Prop where
  width : 0 < c.W
  height : 0 < c.H
  guards : c.GuardsValid
  count : c.guards.length = g
  rows : GuardedRows c r s.paint
  words : WordReads c r s.paint

variable {c : Chart} {r : Rule} {s : Stamp} {g : Nat}

/-- Offsets need not be consecutive, nonnegative or include zero. -/
theorem PatternTransfer.sparse (h : PatternTransfer c r s g)
    (l : List (Int × Bool)) (mixed : Mixed l) (unique : (l.map Prod.fst).Nodup) :
    (c.probes l).length = l.length + g ∧
    ((c.probes l).map fun p => (p.1,p.2.1)).Nodup ∧
    ∀ a, Occurs l a ↔ PlaneOccurs (c.probes l) r (s.paint a) :=
  ⟨by rw [c.probes_length,h.count], c.probes_nodup h.width h.guards l unique,
    h.rows.transfer_mixed l mixed⟩

theorem PatternTransfer.flip (h : PatternTransfer c r s g) :
    PatternTransfer c.flip r.exch s.flip g :=
  ⟨h.width,h.height,c.flip_guardsValid h.guards,
    by simpa only [Chart.flip,List.length_map] using h.count,
    h.rows.flip,h.words.flip⟩

private def Realised (n : Nat) : Prop :=
  ∃ (s : Stamp) (c : Chart), PatternTransfer c (Rule.ofNat n) s (guardCount n)

private theorem ofBrick {W H n : Nat} {m : Masks} (hw : 0 < W) (hh : 0 < H)
    (rest : Config Bool) (seed : Bool → Config Bool)
    (model : Model c m (Rule.ofNat n) (brick W H rest seed)) (ok : Aligned c m)
    (pic : UniformPictures c (Rule.ofNat n) (brick W H rest seed))
    (px : c.px < c.W) (guards : c.GuardsValid) (count : c.guards.length = guardCount n) :
    Realised n := by
  obtain ⟨u,e⟩ := painted hw hh rest seed
  refine ⟨u,c,model.width,model.height,guards,count,?_,?_⟩
  · rw [funext e]
    exact guarded_rows model ok
  · rw [funext e]
    exact wordReads model ok pic px guards

private theorem stripePatterns : Realised 81 := by
  obtain ⟨m,model,ok⟩ := Stripe81.verifiedChart
  exact ofBrick (W:=64) (H:=128) (by decide) (by decide)
    (CA.Stripe.valid .r54).rest (CA.Stripe.valid .r54).seed
    model ok Stripe81.uniformPictures (by decide) (by unfold Chart.GuardsValid; decide) rfl

private theorem wirePatterns {n : Nat} {T : Tower} {m : Masks}
    (valid : T.Valid (Rule.ofNat n) local54)
    (model : Model c m (Rule.ofNat n) T.plane) (ok : Aligned c m)
    (shape : c = Wire.chart T c.guards)
    (checks : T.later = [0,1] ∧ T.d < T.G ∧ c.px < c.W ∧
      c.guards.length = guardCount n ∧ c.GuardsValid)
    (pic : Wire.single T (Rule.ofNat n) = true) : Realised n := by
  obtain ⟨hw,hh⟩ := T.b.ok_pos valid.shape
  obtain ⟨later,early,px,count,guards⟩ := checks
  refine ofBrick hw hh (T.b.cell T.rest) (fun b => T.b.cell (T.cap b))
    model ok ?_ px guards count
  rw [shape]
  exact Wire.uniformPictures valid later early pic

-- The two finite checks use the published chart and the tower's own
-- transition function. The second compares complete interiors at d.
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def certifiedPatterns : List {n : Nat // Realised n} :=
  [⟨81,stripePatterns⟩,
   ⟨452,wirePatterns Host452.valid Host452.model Host452.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨1476,wirePatterns Host1476.valid Host1476.model Host1476.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨1736,wirePatterns Host1736.valid Host1736.model Host1736.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨1808,wirePatterns Host1808.valid Host1808.model Host1808.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨1816,wirePatterns Host1816.valid Host1816.model Host1816.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨1872,wirePatterns Host1872.valid Host1872.model Host1872.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨1880,wirePatterns Host1880.valid Host1880.model Host1880.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨1988,wirePatterns Host1988.valid Host1988.model Host1988.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3200,wirePatterns Host3200.valid Host3200.model Host3200.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3208,wirePatterns Host3208.valid Host3208.model Host3208.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3216,wirePatterns Host3216.valid Host3216.model Host3216.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3232,wirePatterns Host3232.valid Host3232.model Host3232.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3240,wirePatterns Host3240.valid Host3240.model Host3240.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3248,wirePatterns Host3248.valid Host3248.model Host3248.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3264,wirePatterns Host3264.valid Host3264.model Host3264.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3272,wirePatterns Host3272.valid Host3272.model Host3272.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3280,wirePatterns Host3280.valid Host3280.model Host3280.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3296,wirePatterns Host3296.valid Host3296.model Host3296.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3304,wirePatterns Host3304.valid Host3304.model Host3304.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3712,wirePatterns Host3712.valid Host3712.model Host3712.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3720,wirePatterns Host3720.valid Host3720.model Host3720.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3744,wirePatterns Host3744.valid Host3744.model Host3744.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3776,wirePatterns Host3776.valid Host3776.model Host3776.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3784,wirePatterns Host3784.valid Host3784.model Host3784.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩,
   ⟨3808,wirePatterns Host3808.valid Host3808.model Host3808.aligned rfl
      (by unfold Chart.GuardsValid; decide) (by decide +kernel)⟩]

/-- A single stamp and chart per class, complemented under exchange.
Use `PatternTransfer.sparse` for N+2 or N+4 distinct sites and `.words`
for filled rectangles and squares. -/
theorem cataloguePatterns {n : Nat} (hn : n ∈ rulesD) :
    ∃ (s : Stamp) (c : Chart),
      PatternTransfer c (Rule.ofNat n) s (guardCount n) ∧
      PatternTransfer c.flip (Rule.ofNat n).exch s.flip (guardCount n) := by
  have index : certifiedPatterns.map Subtype.val = rulesD := rfl
  rw [← index,List.mem_map] at hn
  obtain ⟨w,_,rfl⟩ := hn
  obtain ⟨s,c,h⟩ := w.property
  exact ⟨s,c,h,h.flip⟩

end CA.Weak.CircuitOccurrence
