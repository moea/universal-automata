import SparseTables
import SparseBand
import SparseOccurrence
import BandCount

/-! Choose one stamp and one unrestricted observer per direct class.
Use the single-band certificate wherever a fixed exterior is claimed.
Keep the chosen lengths so that the frequency table refers to the very
patterns used in the reductions. -/
namespace CA.Weak.Occurrence.Sparse
open Detector Staggered

private def periodicSizes : List (Nat × Nat) :=
  ((translated ++ cert).map (fun z => (z.1,(singleProbes z.2).length))) ++
  (Pairs.cert.map (fun z => (z.1,(pairProbes z.1).length))) ++
  (Double.cert.map (fun z => (z.1,(spacerProbes z.1).length)))

/-- One pair (representative, number of specified cells) per direct class. -/
def sizes : List (Nat × Nat) :=
  periodicSizes.filter (fun z => !(Counts.bandStarts.contains z.1)) ++
  ((seams.map Prod.fst ++ Counts.additions).map (fun n => (n,(bandProbes n).length)))

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem histogram :
    sizes.length = 296 ∧ (sizes.map Prod.fst).Nodup ∧
    (∀ z ∈ sizes, z.1 ∈ extra ∧ 8 ≤ z.2 ∧ z.2 ≤ 12) ∧
    ([8,9,10,11,12].map fun k => (sizes.filter fun z => z.2 == k).length) =
      [243,18,25,5,5] := by decide +kernel

private theorem sources : ∀ n ∈ extra,
    n ∈ (translated ++ cert).map Prod.fst ∨ n ∈ Pairs.cert.map Prod.fst ∨
      n ∈ Double.cert.map Prod.fst := by decide +kernel

private theorem splices : ∀ n ∈ extra, n ∈ Counts.bandStarts →
    n ∈ seams.map Prod.fst ∨ n ∈ Counts.additions := by decide +kernel
end

/-- The same vertical period works on every source row. -/
def Repeats (w : WindowStamp) : Prop :=
  w.interval = none ∧ ∃ h : Nat, 0 < h ∧
    ∀ a x y, w.paint a x (y+h) = w.paint a x y

private theorem wrap {v : View} {r : Rule} {E : Bool → Rule54.Row → Config Bool}
    {ps : List Probe} (m : v.Models r E) (layout : QueueRealizes r (E false))
    (ok : valid v none ps) :
    ∃ w : WindowStamp, Repeats w ∧ ps.length ≤ 12 ∧ ReadsAt r w.paint ps.length := by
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
  change ReadsAt r s.paint _
  rw [funext eq]
  exact transferExact (periodic m) ok

/-- All 296 periodic implementations, even those for which we also
give a single-band code. -/
private theorem full {n : Nat} (hn : n ∈ extra) :
    ∃ w : WindowStamp, ∃ k, (n,k) ∈ periodicSizes ∧ Repeats w ∧ k ≤ 12 ∧
      ReadsAt (Rule.ofNat n) w.paint k := by
  rcases sources n hn with h|h|h
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    have g : good z.2 z.1 := by
      rcases List.mem_append.mp hz with h|h
      · exact all_good z h
      · exact Staggered.valid z h
    obtain ⟨w,hw,len,p⟩ := wrap (single_models g (Occurrence.singles z hz).1) (realizes g) (singles z hz)
    exact ⟨w,_,List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
      (List.mem_map.mpr ⟨z,hz,rfl⟩)))),hw,len,p⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    obtain ⟨w,hw,len,p⟩ := wrap (pair_models (Pairs.valid z hz)) (pair_realizes z hz) (pairs z hz)
    exact ⟨w,_,List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨z,hz,rfl⟩)))),hw,len,p⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    have g := Double.valid z hz
    obtain ⟨w,hw,len,p⟩ := wrap (spacer_models g) (Double.realizes g) (spacers z hz)
    exact ⟨w,_,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨z,hz,rfl⟩)),hw,len,p⟩

theorem allPeriodic {n : Nat} (hn : n ∈ extra) :
    ∃ w : WindowStamp, Repeats w ∧ Reads (Rule.ofNat n) w.paint := by
  obtain ⟨w,k,_,eq,len,h⟩ := full hn
  exact ⟨w,eq,h.bounded len⟩

theorem catalogueExact {n : Nat} (hn : n ∈ extra) :
    ∃ w : WindowStamp, ∃ k, (n,k) ∈ sizes ∧ ReadsAt (Rule.ofNat n) w.paint k ∧
      (n ∈ Counts.bandStarts ↔ w.interval ≠ none) := by
  by_cases hb : n ∈ Counts.bandStarts
  · have h := splices n hn hb
    have mem : (n,(bandProbes n).length) ∈ sizes :=
      List.mem_append.mpr (.inr (List.mem_map.mpr ⟨n,List.mem_append.mpr h,rfl⟩))
    rcases h with h|h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      obtain ⟨w,ne,eq⟩ := seam_window hz
      refine ⟨w,_,mem,?_,⟨fun _ => ne,fun _ => hb⟩⟩
      rw [eq]
      exact transferExact (seam_models hz) (oldBands z hz)
    · obtain ⟨c,hc,hn⟩ := List.mem_flatMap.mp h
      have g := Band.all_cases c hc
      obtain ⟨w,ne,eq⟩ := band_window g
      refine ⟨w,_,mem,?_,⟨fun _ => ne,fun _ => hb⟩⟩
      rw [eq]
      exact transferExact (band_models g hn) (newBands c hc n hn)
  · obtain ⟨w,k,mem,eq,_,h⟩ := full hn
    exact ⟨w,k,List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨mem,by simp [hb]⟩)),
      h,by simp [hb,eq.1]⟩

theorem catalogue {n : Nat} (hn : n ∈ extra) :
    ∃ w : WindowStamp, Reads (Rule.ofNat n) w.paint ∧
      (n ∈ Counts.bandStarts → w.interval ≠ none) := by
  obtain ⟨w,k,mem,h,eq⟩ := catalogueExact hn
  exact ⟨w,h.bounded (histogram.2.2.1 _ mem).2.2,eq.mp⟩

end CA.Weak.Occurrence.Sparse
