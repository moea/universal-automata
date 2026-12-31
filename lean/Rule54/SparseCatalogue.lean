import SparseTables
import SparseBand
import SparseOccurrence
import BandCount

/-! Choose one stamp and one unrestricted observer per direct class.
Use the single-band certificate wherever a fixed exterior is claimed.
Keep the chosen lengths so that the frequency table refers to the very
patterns used in the reductions. -/
namespace CA.Weak.Occurrence.Sparse
open Detector Staggered PlanarRows

private def periodicSizes : List (Nat × Nat) :=
  ((translated ++ cert).map (fun z => (z.1,(singleProbes z.2).length))) ++
  (Pairs.cert.map (fun z => (z.1,(pairProbes z.1).length))) ++
  (Double.cert.map (fun z => (z.1,(spacerProbes z.1).length)))

/-- One pair (representative, number of specified cells) per direct class. -/
def sizes : List (Nat × Nat) :=
  periodicSizes.filter (fun z => !(Counts.bandStarts.contains z.1)) ++
  ((seams.map Prod.fst ++ Counts.additions).map (fun n => (n,(bandProbes n).length)))

private theorem singleSize {z : Nat × Staggered.Code} (hz : z ∈ translated ++ cert) :
    (z.1,(singleProbes z.2).length) ∈ periodicSizes :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨z,hz,rfl⟩))

private theorem pairSize {z : Nat × PairTile.Tile} (hz : z ∈ Pairs.cert) :
    (z.1,(pairProbes z.1).length) ∈ periodicSizes :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨z,hz,rfl⟩))

private theorem spacerSize {z : Nat × Double.Tile} (hz : z ∈ Double.cert) :
    (z.1,(spacerProbes z.1).length) ∈ periodicSizes :=
  List.mem_append_right _ (List.mem_map.mpr ⟨z,hz,rfl⟩)

private theorem bandSize {n : Nat} (h : n ∈ seams.map Prod.fst ∨ n ∈ Counts.additions) :
    (n,(bandProbes n).length) ∈ sizes :=
  List.mem_append_right _ (List.mem_map.mpr ⟨n,List.mem_append.mpr h,rfl⟩)

private theorem periodicSize {n k : Nat} (mem : (n,k) ∈ periodicSizes)
    (hb : n ∉ Counts.bandStarts) : (n,k) ∈ sizes :=
  List.mem_append_left _ (List.mem_filter.mpr ⟨mem,by simp [hb]⟩)

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem histogram :
    sizes.length = 296 ∧ (sizes.map Prod.fst).Nodup ∧
    (∀ z ∈ sizes, z.1 ∈ extra ∧ 8 ≤ z.2 ∧ z.2 ≤ 10) ∧
    ([8,9,10,11,12].map fun k => (sizes.filter fun z => z.2 == k).length) =
      [243,23,30,0,0] := by decide +kernel

private theorem sources : ∀ n ∈ extra,
    n ∈ (translated ++ cert).map Prod.fst ∨ n ∈ Pairs.cert.map Prod.fst ∨
      n ∈ Double.cert.map Prod.fst := by decide +kernel

private theorem splices : ∀ n ∈ extra, n ∈ Counts.bandStarts →
    n ∈ seams.map Prod.fst ∨ n ∈ Counts.additions := by decide +kernel

/-- One vertical placement of the square contains every probe, including
the negative offsets at a cut. -/
private theorem probe_rows :
    (∀ z ∈ translated ++ cert, ∀ q ∈ singleProbes z.2, -8 ≤ q.y ∧ q.y < 8) ∧
    (∀ z ∈ Pairs.cert, ∀ q ∈ pairProbes z.1, -8 ≤ q.y ∧ q.y < 8) ∧
    (∀ z ∈ Double.cert, ∀ q ∈ spacerProbes z.1, -8 ≤ q.y ∧ q.y < 8) ∧
    (∀ n ∈ seams.map Prod.fst ++ Counts.additions, ∀ q ∈ bandProbes n, -8 ≤ q.y ∧ q.y < 8) := by
  decide +kernel
end

/-- The same vertical period works on every source row. -/
def Repeats (w : WindowStamp) : Prop :=
  w.interval = none ∧ ∃ h : Nat, 0 < h ∧
    ∀ a x y, w.paint a x (y+h) = w.paint a x y

/-- For both full and spliced columns the output row at the sampling
times is the same. Only the second residue may be complemented. -/
private theorem unitGrid {s : Staggered.Code} {n : Nat}
    (g : good s n) {f : Rule54.Row → Config Bool}
    (eq : ∀ a k i, iter (Rule.ofNat n).ca.step (4*k) (f a) i 0 =
      iter (Rule.ofNat n).ca.step (4*k) (paint s false a) i 0) :
    GridRead (Rule.ofNat n) f := by
  apply rescale (m:=1) (x:=0) (y:=0) (sx:=0) (sy:=0) (g:=4) (d:=0)
    (b:=false) (c:=target s false) (by decide) (by decide)
  intro a k i odd
  simp only [Nat.add_zero,Int.one_mul,Int.zero_add,Int.zero_mul,Int.add_zero,eq]
  split
  · rename_i first
    have e := (Staggered.sample g a k (i/4)).1
    rw [show 4*(i/4)+3=i by omega] at e
    rw [e]
  · rename_i second
    have e := (Staggered.sample g a k (i/4)).2
    rw [show 4*(i/4)+1=i by omega] at e
    rw [e]
    unfold target
    cases s.mixed <;> cases Rule54.steps (4*k) a i <;> decide

private theorem seamGrid {z : Nat × Staggered.Code × Nat} (hz : z ∈ seams) :
    GridRead (Rule.ofNat z.1) (splice z.2.2 z.2.1.h (paint z.2.1) false) := by
  apply unitGrid (seam_good z hz)
  intro a k i
  have bounds : ∀ z ∈ seams, z.2.2 < z.2.1.h := by decide +kernel
  have middle : (z.2.2:Int)+1-z.2.1.h ≤ 0 ∧ (0:Int) ≤ z.2.2 := by
    have := bounds z hz
    omega
  have run := View.rounds_of_advance (v:=single z.2.1)
    (r:=Rule.ofNat z.1) (seam_models hz).advance a (4*k)
  change iter _ (1*(4*k)) _ = _ at run
  rw [Nat.one_mul,show ((4*k)%2 == 1) = false by simp; omega] at run
  rw [run,show 4*k = 2*(2*k) by omega, even_steps (seam_good z hz),Detector.same]
  simp only [splice,Band.splice,if_pos middle]

private theorem pairGrid {z : Nat × PairTile.Tile} (hz : z ∈ Pairs.cert) :
    GridRead (Rule.ofNat z.1) (PairTile.layout z.2) := by
  apply rescale (m:=2) (x:=0) (y:=0) (sx:=0) (sy:=0) (g:=8) (d:=0)
    (b:=true) (c:=true) (by decide) (by decide)
  intro a k i _
  simp only [Nat.add_zero,Int.zero_add,Int.zero_mul,Int.add_zero,ite_self,
    Pairs.sample (Pairs.valid z hz),Bool.not_eq_true']

private theorem spacerGrid {s : Double.Tile} {n : Nat} (g : Double.good s n) :
    GridRead (Rule.ofNat n) (Double.paint s false) := by
  apply rescale (m:=2) (x:=0) (y:=s.sampleY) (sx:=0) (sy:=0) (g:=8) (d:=0)
    (b:=s.invert) (c:=s.invert) (by decide) (by decide)
  intro a k i odd
  simp only [Nat.add_zero,Int.zero_add,Int.zero_mul,Int.add_zero,ite_self,
    Double.sample g a k i odd]
  cases s.invert <;> cases Rule54.steps (4*k) a i <;> decide

private theorem bandGrid {c : Band.Code} {n : Nat} (hc : Band.good c) (hn : n ∈ c.hosts) :
    GridRead (Rule.ofNat n) (Band.band c false) := by
  have w := hc.1
  apply rescale (m:=c.width) (x:=0) (y:=0) (sx:=0) (sy:=0) (g:=c.width*4) (d:=0)
    (b:=c.inverted) (c:=c.inverted) (by omega) (by omega)
  intro a k i odd
  simp only [Nat.add_zero,Int.zero_add,Int.zero_mul,Int.add_zero,ite_self,
    Nat.mul_assoc,Band.readout hc hn a k i odd,Detector.same]
  cases c.inverted <;> cases Rule54.steps (4*k) a i <;> decide

private theorem wrap {v : View} {r : Rule} {E : Bool → Rule54.Row → Config Bool}
    {ps : List Probe} (m : v.Models r E) (layout : QueueRealizes r (E false))
    (grid : GridRead r (E false)) (ok : valid v none ps)
    (rows : ∀ q ∈ ps, -8 ≤ q.y ∧ q.y < 8) :
    ∃ w : WindowStamp, Repeats w ∧ ps.length ≤ 10 ∧
      GridRead r w.paint ∧ RowReadsAt r w.paint ps.length ∧
      ∀ b, PlanarSource.Valid b → SquareReads b r w.paint := by
  obtain ⟨s,_,eq,_⟩ := layout
  refine ⟨⟨s,none⟩,⟨rfl,v.h,m.height,?_⟩,ok.1.1,?_⟩
  · intro a x y
    obtain ⟨hj,ej⟩ := View.reduce x m.width
    have read (k : Int) := m.read false a 0 0 (x % v.g).toNat m.width m.width
      (List.mem_range.mp hj) (x / v.g) k
    simp only [Nat.zero_add,ej,Int.ediv_add_emod,iter] at read
    change s.paint a x (y+v.h) = s.paint a x y
    rw [eq,read,read]
    exact m.eq_cell _ _ rfl (Int.add_emod_right _ _) _ _ _ _
  change GridRead r s.paint ∧ RowReadsAt r s.paint _ ∧ ∀ b, PlanarSource.Valid b → SquareReads b r s.paint
  rw [funext eq]
  exact ⟨grid,rowTransfer (periodic m) ok,squareTransfer (periodic m) ok rows⟩

/-- All 296 periodic implementations, even those for which we also
give a single-band code. -/
private theorem full {n : Nat} (hn : n ∈ extra) :
    ∃ w : WindowStamp, ∃ k, (n,k) ∈ periodicSizes ∧ Repeats w ∧ k ≤ 10 ∧
      GridRead (Rule.ofNat n) w.paint ∧ RowReadsAt (Rule.ofNat n) w.paint k ∧
      ∀ b, PlanarSource.Valid b → SquareReads b (Rule.ofNat n) w.paint := by
  rcases sources n hn with h|h|h
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    have g : good z.2 z.1 := by
      rcases List.mem_append.mp hz with h|h
      · exact all_good z h
      · exact Staggered.valid z h
    obtain ⟨w,hw,len,p⟩ := wrap (single_models g (Occurrence.singles z hz).1) (realizes g)
      (unitGrid g (fun _ _ _ => rfl)) (singles z hz) (probe_rows.1 z hz)
    exact ⟨w,_,singleSize hz,hw,len,p⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    obtain ⟨w,hw,len,p⟩ := wrap (pair_models (Pairs.valid z hz)) (pair_realizes z hz)
      (pairGrid hz) (pairs z hz) (probe_rows.2.1 z hz)
    exact ⟨w,_,pairSize hz,hw,len,p⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    have g := Double.valid z hz
    obtain ⟨w,hw,len,p⟩ := wrap (spacer_models g) (Double.realizes g)
      (spacerGrid g) (spacers z hz) (probe_rows.2.2.1 z hz)
    exact ⟨w,_,spacerSize hz,hw,len,p⟩

theorem allPeriodic {n : Nat} (hn : n ∈ extra) :
    ∃ w : WindowStamp, Repeats w ∧ Reads (Rule.ofNat n) w.paint := by
  obtain ⟨w,k,_,eq,len,_,h,_⟩ := full hn
  exact ⟨w,eq,h.queue.bounded len⟩

/-- A single stamp for all three tests in each of the 296 classes.
The 43 spliced codes retain their original cut and their grid row. -/
theorem catalogueRowsSquare (v : Rule54.Row) (hv : PlanarSource.Valid v)
    {n : Nat} (hn : n ∈ extra) :
    ∃ w : WindowStamp, ∃ k, (n,k) ∈ sizes ∧ GridRead (Rule.ofNat n) w.paint ∧
      RowReadsAt (Rule.ofNat n) w.paint k ∧ SquareReads v (Rule.ofNat n) w.paint ∧
      (n ∈ Counts.bandStarts ↔ w.interval ≠ none) := by
  by_cases hb : n ∈ Counts.bandStarts
  · have h := splices n hn hb
    have mem := bandSize h
    have rows := probe_rows.2.2.2 n (List.mem_append.mpr h)
    rcases h with h|h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      obtain ⟨w,ne,eq⟩ := seam_window hz
      refine ⟨w,_,mem,?_⟩
      rw [eq]
      exact ⟨seamGrid hz,rowTransfer (seam_models hz) (oldBands z hz),
        squareTransfer (seam_models hz) (oldBands z hz) rows v hv,fun _ => ne,fun _ => hb⟩
    · obtain ⟨c,hc,hn⟩ := List.mem_flatMap.mp h
      have g := Band.all_cases c hc
      obtain ⟨w,ne,eq⟩ := band_window g
      refine ⟨w,_,mem,?_⟩
      rw [eq]
      exact ⟨bandGrid g hn,rowTransfer (band_models g hn) (newBands c hc n hn),
        squareTransfer (band_models g hn) (newBands c hc n hn) rows v hv,fun _ => ne,fun _ => hb⟩
  · obtain ⟨w,k,mem,eq,_,grid,h,square⟩ := full hn
    exact ⟨w,k,periodicSize mem hb,grid,h,square v hv,by simp [hb,eq.1]⟩

theorem catalogueRows {n : Nat} (hn : n ∈ extra) :
    ∃ w : WindowStamp, ∃ k, (n,k) ∈ sizes ∧ GridRead (Rule.ofNat n) w.paint ∧
      RowReadsAt (Rule.ofNat n) w.paint k ∧
      (n ∈ Counts.bandStarts ↔ w.interval ≠ none) := by
  obtain ⟨w,k,mem,grid,obs,_,eq⟩ := catalogueRowsSquare Unrestricted.word word_bit hn
  exact ⟨w,k,mem,grid,obs,eq⟩

theorem catalogueExact {n : Nat} (hn : n ∈ extra) :
    ∃ w : WindowStamp, ∃ k, (n,k) ∈ sizes ∧ ReadsAt (Rule.ofNat n) w.paint k ∧
      (n ∈ Counts.bandStarts ↔ w.interval ≠ none) := by
  obtain ⟨w,k,mem,_,h,eq⟩ := catalogueRows hn
  exact ⟨w,k,mem,h.queue,eq⟩

theorem catalogue {n : Nat} (hn : n ∈ extra) :
    ∃ w : WindowStamp, Reads (Rule.ofNat n) w.paint ∧
      (n ∈ Counts.bandStarts → w.interval ≠ none) := by
  obtain ⟨w,k,mem,h,eq⟩ := catalogueExact hn
  exact ⟨w,h.bounded (histogram.2.2.1 _ mem).2.2,eq.mp⟩

/-- Outside the bands, retain the period of the very stamp which
carries all three observers. The rectangle writer needs this period. -/
theorem periodicRowsSquare (v : Rule54.Row) (hv : PlanarSource.Valid v)
    {n : Nat} (hn : n ∈ extra) (hb : n ∉ Counts.bandStarts) :
    ∃ w : WindowStamp, ∃ k, (n,k) ∈ sizes ∧ Repeats w ∧ GridRead (Rule.ofNat n) w.paint ∧
      RowReadsAt (Rule.ofNat n) w.paint k ∧ SquareReads v (Rule.ofNat n) w.paint := by
  obtain ⟨w,k,mem,period,_,grid,h,square⟩ := full hn
  exact ⟨w,k,periodicSize mem hb,period,grid,h,square v hv⟩

end CA.Weak.Occurrence.Sparse
