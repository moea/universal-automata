import SparseBandView
import SparseModel
import WindowStamp

/-! A spliced orbit at every physical time. A full-period encoding and its
zero-source counterpart are independent away from the two seams. Matching
the rows on both sides of the seams keeps the two continuations valid,
including at an intermediate time in a two-tick encoding. -/
namespace CA.Weak.Occurrence.Sparse
open Strip54

def splice (cut : Int) (h : Nat) (E : Bool → Rule54.Row → Config Bool)
    (p : Bool) (a : Rule54.Row) : Config Bool :=
  Band.splice (cut+1-h) cut (E p a) (E p (fun _ => false))

/-- It suffices to check the seam up to (but excluding) the end of a round.
At the next round, the same hypothesis applies with the opposite phase. -/
theorem splice_models {v : View} {r : Rule} {E : Bool → Rule54.Row → Config Bool}
    (cut : Int) (m : v.Models r E)
    (edge : ∀ p a u, u < v.g →
      Band.matchRows (cut+1-v.h) cut (iter r.ca.step u (E p a))
        (iter r.ca.step u (E p (fun _ => false)))) :
    Models v (some cut) r (splice cut v.h E) := by
  have live (p a u) (hu : u ≤ v.g) :
      iter r.ca.step u (splice cut v.h E p a) =
        Band.splice (cut+1-v.h) cut (iter r.ca.step u (E p a))
          (iter r.ca.step u (E p (fun _ => false))) := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [iter_add _ u 1, iter_add _ u 1, iter_add _ u 1, ih (by omega)]
      exact Band.step _ _ r _ _ (edge p a u hu)
  refine ⟨m.horizontal,m.divides,m.width,m.height,?_,?_,m.period⟩
  · intro p a
    rw [live _ _ _ (Nat.le_refl _),m.advance,m.advance]
    rfl
  · intro p a u d j hu hd hj x y
    rw [live _ _ _ (Nat.le_of_lt hu)]
    simp only [Band.splice,m.read _ _ _ _ _ hu hd hj,sample]

/-- The same pair of residue rows appears at both ends of the band. -/
private theorem edge_rows {cut h : Nat} (bound : cut+1 < h) (y : Int)
    (hy : y = (cut:Int)+1-h-1 ∨ y = (cut:Int)+1-h ∨ y = cut ∨ y = (cut:Int)+1) :
    (y%h).toNat ∈ [cut,cut+1] := by
  have e : ((cut:Int) % h) = cut := Int.emod_eq_of_lt (by omega) (by omega)
  have d : ((cut:Int)+1)%h = cut+1 := Int.emod_eq_of_lt (by omega) (by omega)
  rcases hy with h1|h1|h1|h1
  · rw [show y = cut-(h:Int) by omega,Int.sub_emod_right,e]; simp
  · rw [h1,Int.sub_emod_right,d]; simp
  · rw [h1,e]; simp
  · rw [h1,d]; simp

section
open Staggered

/-- In the one-tick family, checking the initial edge rows in both phases
covers all physical times. Check all eight source triples even for 3156. -/
private def clean (s : Staggered.Code) (c : Nat) : Prop :=
  c+1 < s.h ∧ (s.w:Int) ∣ 4 ∧
  ∀ p : Bool, ∀ i ∈ List.range s.w, ∀ k ∈ [c,c+1], ∀ l a b : Bool,
    pixel s p i k l a b = pixel s p i k false false false

private instance (s : Staggered.Code) (c : Nat) : Decidable (clean s c) := by
  unfold clean
  infer_instance

set_option maxHeartbeats 0 in
theorem seam_good : ∀ z ∈ seams, good z.2.1 z.1 := by decide +kernel

private theorem seam_clean : ∀ z ∈ seams, clean z.2.1 z.2.2 := by decide +kernel

theorem seam_models {z : Nat × Staggered.Code × Nat} (hz : z ∈ seams) :
    Models (single z.2.1) (some z.2.2) (Rule.ofNat z.1)
      (splice z.2.2 z.2.1.h (paint z.2.1)) := by
  obtain ⟨hc,hd,edge⟩ := seam_clean z hz
  have h := seam_good z hz
  apply splice_models _ (single_models h hd)
  intro p a u hu x y hy
  change u < 1 at hu
  rw [show u=0 by omega]
  obtain ⟨hi,ei⟩ := Band.reduce x h.1
  have ey := (Band.reduce y h.2.1).2
  have e := edge p _ hi _ (edge_rows hc y hy) (a (x-1)) (a x) (a (x+1))
  simp only [ei,ey,pixel,Int.emod_emod] at e
  exact e

theorem seam_window {z : Nat × Staggered.Code × Nat} (hz : z ∈ seams) :
    ∃ w : WindowStamp, w.interval ≠ none ∧
      w.paint = splice z.2.2 z.2.1.h (paint z.2.1) false := by
  obtain ⟨s,_,layout,_⟩ := realizes (seam_good z hz)
  refine ⟨⟨s,some ((z.2.2:Int)+1-z.2.1.h,z.2.2)⟩,by simp,?_⟩
  funext a
  simp only [WindowStamp.paint,layout,splice]

end

variable {c : Band.Code} {n : Nat}

/-- At a displaced probe the cone is contained in the triple's columns.
In the width-two case the rightmost probe may be at relative column 2.
Its east neighbour (column 3) still belongs to the same triple. -/
private theorem band_periodic (hc : Band.good c) (hn : n ∈ c.hosts) :
    (bandView c n).Models (Rule.ofNat n) (Band.paint c) := by
  have cw := hc.1
  have cp := hc.2.1
  have ch := hc.2.2.1
  refine ⟨show 0 < c.period by omega,?_,show 0 < c.width by omega,
    show 0 < c.height by omega,?_,?_,?_⟩
  · change (c.period:Int) ∣ 4
    rcases cp with e|e|e <;> rw [e] <;> decide
  · intro p a
    exact funext fun x => funext fun y => (Band.transition hc hn p a x y).1
  · intro p a u d j hu hd hj x y
    change u < c.width at hu
    change d < c.width at hd
    change j < c.width at hj
    simp only [bandView]
    conv => lhs; arg 5; rw [← Int.sub_add_cancel y (y%c.height)]
    apply Band.localize
    intro i k lo hi
    have vx : ((c.width:Int)*x+i)/c.width = x+i/c.width := by
      rcases cw with e|e <;> rw [e] <;> simp <;> omega
    have ux : ((c.width:Int)*x+i)%c.width = i%c.width := by
      rw [Int.add_emod,Int.mul_emod_right,Int.zero_add,Int.emod_emod]
    have uy : (y-y%c.height+k)%c.height = k%c.height := by
      rw [Int.add_emod,Int.sub_emod,Int.emod_emod,Int.sub_self,Int.zero_emod,Int.zero_add,Int.emod_emod]
    simp only [Band.paint,vx,ux,uy,Int.emod_add_emod]
    congr 1
    split <;> try split
    all_goals congr 1; rcases cw with e|e <;> simp [e] at * <;> omega
  · intro p u x y l a b j
    simp only [bandView,Int.emod_emod]

theorem band_models (hc : Band.good c) (hn : n ∈ c.hosts) :
    Models (bandView c n) (some c.cut) (Rule.ofNat n) (Band.band c) := by
  apply splice_models c.cut (band_periodic hc hn)
  intro p a u hu x y hy
  change u < c.width at hu
  have edge := (Band.transition hc hn p a x y).2 (edge_rows hc.2.2.1 y hy)
  have cw := hc.1
  rcases show u = 0 ∨ u = 1 by omega with rfl|rfl
  · exact edge.1
  · exact edge.2.resolve_left (by omega)

def bandStamp (c : Band.Code) (hc : Band.good c) : Stamp :=
  ⟨c.width,c.height,by have := hc.1; omega,by have := hc.2.2.1; omega,
    false,.repeatAll,c.period,by have := hc.2.1; omega,
    fun _ a _ i j y => c.atPixel false i.val.toNat a j.val.toNat y.val.toNat⟩

theorem bandPaint (c : Band.Code) (hc : Band.good c) :
    (bandStamp c hc).paint = Band.paint c false := by rfl

theorem band_window (hc : Band.good c) :
    ∃ w : WindowStamp, w.interval ≠ none ∧ w.paint = Band.band c false :=
  ⟨⟨bandStamp c hc,some ((c.cut:Int)+1-c.height,c.cut)⟩,by simp,rfl⟩

end CA.Weak.Occurrence.Sparse

namespace CA.Weak.WindowStamp
open Detector

/-- Queue rows share both infinite tails at the same phase. A stamp may
reflect the row or consult its two neighbouring bits. Both effects fit in
the symmetric bound below. No assumption on the vertical period is needed. -/
private theorem local_agreement (w : WindowStamp) (h : w.interval ≠ none)
    (a b : Rule54.Row) (R : Int) (tails : ∀ i, i ≤ 3 ∨ R ≤ i → a i = b i) :
    ∃ B : Int, ∀ x y : Int, x < -B ∨ B < x ∨ y < -B ∨ B < y →
      w.paint a x y = w.paint b x y := by
  obtain ⟨⟨lo,hi⟩,e⟩ := Option.ne_none_iff_exists'.mp h
  let k := max R 0 + 2
  refine ⟨max (k*w.s.w) (max (-lo) hi), ?_⟩
  intro x y out
  simp only [paint,e,Band.splice]
  split
  · have ext : x / w.s.w < -k ∨ k ≤ x / w.s.w := by
      rcases show x < -(k*w.s.w) ∨ k*w.s.w < x by omega with left|right
      · left
        apply Int.ediv_lt_of_lt_mul w.s.hw
        rwa [Int.neg_mul]
      · exact .inr (Int.le_ediv_of_mul_le w.s.hw (by omega))
    have far : (if w.s.mirror then -(x/w.s.w) else x/w.s.w) ≤ -k ∨
        k ≤ (if w.s.mirror then -(x/w.s.w) else x/w.s.w) := by
      split <;> omega
    simp only [Stamp.paint]
    congr 1 <;> apply tails <;> unfold k at far <;> omega
  · rfl

theorem agrees (w : WindowStamp) (h : w.interval ≠ none) (z v : Instance) :
    ∃ B : Int, ∀ x y : Int, x < -B ∨ B < x ∨ y < -B ∨ B < y →
      w.start z x y = w.start v x y :=
  local_agreement w h _ _ _ (queue_agrees _ _)

end CA.Weak.WindowStamp
