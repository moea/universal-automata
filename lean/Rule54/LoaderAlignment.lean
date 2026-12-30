import LoaderGrid
import Variant.UnrestrictedWords
import Variant.ShortDetector
import Variant.TuringLogspace
import PlanarPacket
import SquareTest

/-! Fit the actual compact packet to both planar observers. These proofs
use the long marker. The phase and the program offsets are part of
the contract, so an arbitrary eight-site reduction would not suffice. -/
namespace Compact
open Rule54 _root_.Rule54Lean _root_.Detector _root_.Detector.Loader
open _root_.CA.Weak (Words)
open _root_.CA.Weak.PlanarSource (bit required available Correct)
open Rule54Lean Detector Detector.Unrestricted Detector.Program
open SourceMachine U15Universal Detector.Loader

namespace Alignment

private theorem mask : ∀ q ∈ Short.probes, q.2 = bit q.1 := by decide +kernel
private theorem extent : ∀ i ∈ available, lo ≤ i ∧ i ≤ hi := by decide +kernel

theorem valid : CA.Weak.PlanarSource.Valid Compact.Detector.Unrestricted.word := by
  intro i h
  rcases List.mem_append.mp h with hp|hp
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (show i ∈ Short.probes.map Prod.fst from hp)
    exact (Short.supported q hq).trans (mask q hq)
  have e := front_bits
  simp only [Prod.mk.injEq] at e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact e.1
  · exact e.2.1
  · exact e.2.2.1
  · exact e.2.2.2

private theorem atSlot (x : BRow) (j : Int) :
    test shortGap x j ↔
    let a := 4*origin j+3
    ungroup x a = false ∧ ungroup x (a+644346) = false ∧
      ungroup x (a+684330) = false := by
  have cell (i : Int) (k : Int) (hl : 0 ≤ k) (hh : k < 4) :
      ungroup x (4*i+k) = (x i).getLsbD (3-k.toNat) := by
    rw [ungroup, show (4*i+k)/4=i by omega, show (4*i+k)%4=k by omega]
  dsimp only
  rw [show 4*origin j+3+644346 = 4*probe shortGap j+1 by unfold probe shortGap; dsimp; omega,
      show 4*origin j+3+684330 = 4*(probe shortGap j+9996)+1 by unfold probe shortGap; dsimp; omega,
      cell _ _ (by decide) (by decide),cell _ _ (by decide) (by decide),
      cell _ _ (by decide) (by decide)]
  rfl

/-- The row is prescribed throughout the interval, including the two
bits needed by a reflected tower at its outer edge. -/
theorem display {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    CA.Weak.PlanarSource.Display Compact.Detector.Unrestricted.word (encoded M z).read
      (∃ k, Tag.StopsIn (sourceStep M) k z) := by
  rw [read_encoded, loaded_iff, Compact.Rule54Lean.Stations.bit, ←Compact.Detector.same_cycle]
  intro stops
  obtain ⟨t,X,h⟩ := Compact.Detector.Unrestricted.displays_padded (Compact.Detector.full_geometry M z) stops
  refine ⟨t,X,?_⟩
  rw [Layout.bit,steps_ungroup]
  exact h

theorem source {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    Correct (encoded M z).read (∃ k, Tag.StopsIn (sourceStep M) k z) := by
  rw [read_encoded, loaded_iff, Compact.Rule54Lean.Stations.bit, ←Compact.Detector.same_cycle]
  have g := Compact.Detector.full_geometry M z
  refine ⟨?_,?_,?_⟩
  · rw [Bank.detect _ shortGap g]
    unfold CA.Weak.PlanarSource.Grid
    refine exists_congr fun t => exists_congr fun j => ?_
    rw [atSlot,Layout.bit,steps_ungroup]
    dsimp only
    rw [coordinate]
    rfl
  · intro stops
    obtain ⟨t,X,h⟩ := Unrestricted.complete g stops
    refine ⟨t,X,fun i hi => ?_⟩
    obtain ⟨l,u⟩ := extent i hi
    exact (h i (by omega) (by omega)).trans (valid i hi)
  · rintro ⟨t,X,h⟩
    apply Short.sound g (t:=t) (X:=X)
    apply Short.hit_iff.mpr
    intro q hq
    exact (h q.1 (List.mem_map_of_mem (f:=Prod.fst) hq)).trans (mask q hq).symm

variable {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n)

private theorem linear (a : List Bool → Words) (c : Nat)
    (l r : List Bool)
    (ends : ∀ v, (a v).spatial.1 = l ∧ (a v).spatial.2.2 = r)
    (mid : ∀ v, (a v).m ≤ 67108864*(76032*v.length+c+1)) :
    ∃ B : Nat, ∀ v, (packet (a v).spatial).length ≤ B*(v.length+1) ∧
      4+(a v).m ≤ B*(v.length+1) := by
  let B := 2*(l.length+r.length+67108864*(c+76033))+7
  refine ⟨B,fun v => ?_⟩
  have slope := Nat.mul_le_mul_right v.length
    (show 2*67108864*76032 ≤ B by unfold B; omega)
  have form (b : Words) : (packet b.spatial).length =
      2*(b.spatial.1.length+b.m+b.spatial.2.2.length)+3 := by
    simp only [Words.spatial,packet_length,List.length_ofFn]
  rw [form,(ends v).1,(ends v).2,Nat.mul_succ]
  have := mid v
  unfold B at *
  omega

/-- Only the middle grows. In particular this bounds the length of the
*serialized* output including both periods and the three terminators. -/
private theorem sizes :
    ∃ B : Nat, ∀ v : List Bool,
      let a := encoded M (i,inputTape v)
      (packet a.spatial).length ≤ B*(v.length+1) ∧ 4+a.m ≤ B*(v.length+1) := by
  let c := 396 * bits (machineLeft M) + 760320*n + 123552
  obtain ⟨l,_,r,_,_,layout⟩ := CA.Weak.PrintLayout.decomposition
  refine linear (fun v => encoded M (i,inputTape v)) c l r ?_ ?_
  · intro v
    change (CA.Weak.queueWords (inputSeed M i v)).spatial.1 = l ∧
      (CA.Weak.queueWords (inputSeed M i v)).spatial.2.2 = r
    cases e : inputSeed M i v with
    | nil => exact False.elim (seed_nonempty M i v e)
    | cons b bs =>
      exact ⟨congrArg Prod.fst (layout b bs), congrArg (fun x => x.2.2) (layout b bs)⟩
  intro v
  rw [middle_length]
  have h := compact_linear M (i,inputTape v)
  simp only [inputTape,List.length_nil,List.length_tail] at h
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.le_trans h (Nat.add_le_add_right
      (Nat.mul_le_mul_left 76032 (show 0+(v.length-1) ≤ v.length by omega)) c)) 1))

/-- The right period starts at the same absolute phase for every seed.
Matching period words alone would not establish this. -/
private theorem tails (u v : List Bool) (x : Int)
    (outside : x ≤ 3 ∨ (4+(CA.Weak.queueWords u).m ≤ x ∧ 4+(CA.Weak.queueWords v).m ≤ x)) :
    (CA.Weak.queueWords u).read x = (CA.Weak.queueWords v).read x := by
  rw [CA.Weak.queue_read, CA.Weak.queue_read]
  unfold Layout.bit ungroup
  rcases outside with left | right
  · rw [Layout.left_agrees _ u _ (by omega), Layout.left_agrees _ v _ (by omega)]
  · simp only [CA.Weak.queueWords] at right
    rw [Layout.right_agrees _ u _ (by omega), Layout.right_agrees _ v _ (by omega)]

/-- The same transcript supports both detectors, and agrees with the
empty input outside a linearly bounded interval on the source row. -/
theorem printed_display :
    ∃ f, _root_.Detector.TM.TuringLogspace f ∧ ∃ B : Nat, ∀ v : List Bool,
      let a := (Words.restore (unpack (f v))).read
      let b := (Words.restore (unpack (f []))).read
      (f v).length ≤ B*(v.length+1) ∧
      Correct a (∃ k, Tag.StopsIn (sourceStep M) k (i,inputTape v)) ∧
      CA.Weak.PlanarSource.Display Compact.Detector.Unrestricted.word a
        (∃ k, Tag.StopsIn (sourceStep M) k (i,inputTape v)) ∧
      ∀ x : Int, x ≤ 3 ∨ (B:Int)*(v.length+1) ≤ x → a x = b x := by
  obtain ⟨B,len⟩ := sizes M i
  refine ⟨fun v => packet (encoded M (i,inputTape v)).spatial,
    (tape_compact M i).2.2.2,B,fun v => ?_⟩
  simp only [unpack_packet,Words.restore_spatial]
  refine ⟨(len v).1,source M _,display M _,fun x hx => tails _ _ x ?_⟩
  have hv := (len v).2
  have he := (len []).2
  have mono := Nat.mul_le_mul_left B (show ([] : List Bool).length+1 ≤ v.length+1 by simp)
  simp only [encoded] at hv he
  rw [← Int.natCast_one, ← Int.natCast_add, ← Int.natCast_mul] at hx
  omega

theorem printed :
    ∃ f, _root_.Detector.TM.TuringLogspace f ∧ ∃ B : Nat, ∀ v : List Bool,
      let a := (Words.restore (unpack (f v))).read
      let b := (Words.restore (unpack (f []))).read
      (f v).length ≤ B*(v.length+1) ∧
      Correct a (∃ k, Tag.StopsIn (sourceStep M) k (i,inputTape v)) ∧
      ∀ x : Int, x ≤ 3 ∨ (B:Int)*(v.length+1) ≤ x → a x = b x := by
  obtain ⟨f,space,B,h⟩ := printed_display M i
  exact ⟨f,space,B,fun v => ⟨(h v).1,(h v).2.1,(h v).2.2.2⟩⟩

end Alignment
end Compact
