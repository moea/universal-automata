import MarkerOrbit

/-! Detection anywhere in the plane. Before nominal entry the two
terminals miss each other in receiver coordinates. After entry we only
need the next ten physical ticks. -/
namespace CA.SerialLine.Planar
open Gate Gate.Node Gate.Node.System AnyTick MarkerGeometry
open Rule54Lean Tag SourceMachine U15Universal
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

namespace Marked
variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

def seen (L : Int) (t : Nat) : Prop :=
  ∃ x y, Match L (run hostRule t (seedWith M z L)) x y

variable {B L : Int} (cfg : Clearance B L)
include cfg

theorem origin_same (t : Nat) (ok : safeThrough M z (t/2)) :
    run hostRule t (seedWith M z L) 0 0 = run hostRule t (draw (anySites M z)) 0 0 := by
  have h := layered M z cfg (t/2) ok
  unfold computer at h
  have e : t = 2*(t/2)+t%2 := by omega
  unfold run at h ⊢
  rw [e, iter_add, iter_add, h]
  apply cone
  intro x y near
  have off : localMark (t/2) (x-3*L) (y-0) = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have small := (mark_small _ _ _ live).1
    have := cfg.gap
    have := cfg.big
    simp only [Close] at near
    omega
  simp only [Overlay,Assembly.join,shift,off,Bool.or_false]

theorem idle_miss (k : Nat) (pre : before (station (row M z)) k) :
    ¬ seen M z L (2*k) := by
  have ok : safeThrough M z k := fun i on => Nat.le_trans (by omega : k-5 ≤ k) (pre i on)
  rintro ⟨x,y,hit⟩
  obtain ⟨live,mem⟩ := (aligned M z cfg k ok x y).mp hit
  simp only [localMark,shift,Int.sub_neg,draw,decide_eq_true_eq] at mem
  obtain ⟨win,_,dark⟩ := Marker.before k _ mem
  rw [computer_eq,through _ _ _ (unpatched M z (pins M z)) k pre,patch,if_pos win,dark] at live
  contradiction

/-- The only overlap in the six even frames is at the final one. -/
theorem collision (q : Nat) (on : (station (row M z)).a q = true)
    (pre : before (station (row M z)) (atSlot (station (row M z)) q))
    (j : Nat) (hj : j ≤ 5) :
    seen M z L (2*(atSlot (station (row M z)) q + j)) ↔ j = 5 := by
  let e := atSlot (station (row M z)) q
  have he : e%2 = 0 := by
    change (2^176*q+31916*2^160+16)%2 = 0
    omega
  have ok : safeThrough M z (e+j) :=
    fun i a => Nat.le_trans (by omega : e+j-5 ≤ e) (pre i a)
  have mem (x y : Int) : localMark (e+j) x y = true ↔ (x+aim.1,y+aim.2) ∈ Marker.mark j := by
    simp only [localMark,shift,Int.sub_neg,draw,decide_eq_true_eq,Marker.same_phase e he]
  have view (x y : Int) (p : (x+aim.1,y+aim.2) ∈ Marker.mark j) :
      computer M z (e+j) x y = decide (j=5 ∧ (x+aim.1,y+aim.2)=Marker.target) := by
    have table := Marker.overlaps j hj _ p
    dsimp only at table
    rw [computer_eq, Nat.mul_add, show run hostRule (2*e+2*j)
      (AnyTick.start (row M z) (memory M z) (word M z).train) =
      run hostRule (2*j) (run hostRule (2*e)
        (AnyTick.start (row M z) (memory M z) (word M z).train)) from iter_add _ _ _ _,
      through _ _ _ (unpatched M z (pins M z)) e pre, ← table]
    apply cone
    intro u v near
    apply patch_at _ _ _ q on
    have bound := (Marker.before j _ p).2.1
    simp only [Close] at bound near ⊢
    omega
  constructor
  · rintro ⟨x,y,hit⟩
    obtain ⟨live,m⟩ := (aligned M z cfg (e+j) ok x y).mp hit
    rw [view x y ((mem x y).mp m)] at live
    exact (of_decide_eq_true live).1
  · intro last
    have eq : (Marker.q.1+aim.1,Marker.q.2+aim.2) = Marker.target := by
      simp [Marker.target,Int.add_comm]
    have p : (Marker.q.1+aim.1,Marker.q.2+aim.2) ∈ Marker.mark j := by
      rw [eq,last]
      exact Marker.target_mem
    refine ⟨Marker.q.1,Marker.q.2,(aligned M z cfg (e+j) ok _ _).mpr ⟨?_, (mem _ _).mpr p⟩⟩
    rw [view _ _ p,decide_eq_true_eq]
    exact ⟨last,eq⟩

theorem silent (never : ¬ ∃ k, StopsIn (sourceStep M) k z) (t : Nat) :
    ¬ seen M z L t ∧ run hostRule t (seedWith M z L) 0 0 = false := by
  have pre (k : Nat) : before (station (row M z)) k := by
    intro i on
    rw [alarm_wire M z (pins M z)] at on
    exact (never ((alarm_iff M z).mpr ⟨i,on⟩)).elim
  constructor
  · rcases Nat.mod_two_eq_zero_or_one t with a | a
    · rw [show t=2*(t/2) by omega]
      exact idle_miss M z cfg _ (pre _)
    · rw [show t=2*(t/2)+1 by omega]
      rintro ⟨x,y,hit⟩
      exact no_odd M z cfg _ (pre _) x y hit
  · rw [origin_same M z cfg t (pre _)]
    exact Bool.eq_false_iff.mpr (fun hit => never ((any_tick M z).mpr ⟨t,hit⟩))

/-- The first occurrence and the origin hit have the original, exact
physical time, even though the marker is present from time zero. -/
theorem first (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z)) :
    let t := time M z n
    seen M z L t ∧ run hostRule t (seedWith M z L) 0 0 = true ∧
    ∀ j, j < t → ¬ seen M z L j ∧ run hostRule j (seedWith M z L) 0 0 = false := by
  let a := row M z
  let q := edge (delay M z) n
  let e := atSlot (station a) q
  have on : (station a).a q = true := by
    rw [alarm_wire M z (pins M z),alarm_slot]
    exact ⟨n,stops,rfl⟩
  have pre : before (station a) e := by
    intro i yes
    rw [alarm_wire M z (pins M z),alarm_slot] at yes
    obtain ⟨j,hj,rfl⟩ := yes
    rw [stop_unique hj stops]
    exact Nat.le_refl _
  have safe (k : Nat) (hk : k ≤ e+5) : safeThrough M z k :=
    fun i yes => Nat.le_trans (by omega : k-5 ≤ e) (pre i yes)
  have orig := first_time M z n stops
  have timing : time M z n = 2*e+10 := rfl
  intro t
  have ht : t = 2*e+10 := timing
  refine ⟨?_,?_,?_⟩
  · rw [show t=2*(e+5) by omega]
    exact (collision M z cfg q on pre 5 (by decide)).mpr rfl
  · rw [origin_same M z cfg _ (safe _ (by omega))]
    exact orig.1
  · intro j lt
    have ok := safe (j/2) (by omega)
    refine ⟨?_,(origin_same M z cfg j ok).trans (orig.2 j lt)⟩
    rcases Nat.mod_two_eq_zero_or_one j with b | b
    · by_cases early : j/2 ≤ e
      · rw [show j=2*(j/2) by omega]
        exact idle_miss M z cfg _ (fun i yes => Nat.le_trans early (pre i yes))
      · rw [show j=2*(e+(j/2-e)) by omega]
        intro hit
        have := (collision M z cfg q on pre (j/2-e) (by omega)).mp hit
        omega
    · rw [show j=2*(j/2)+1 by omega]
      rintro ⟨x,y,hit⟩
      exact no_odd M z cfg _ ok x y hit

end Marked

open Marked

/-- A single spacing and marker work for all machines and inputs.
The gaps are unconstrained. The time and translation searches are unrestricted. -/
theorem marker_family :
    ∃ D : Int, ∀ L : Int, D < L → L%2 = 1 → ∃ m : Sites, m.length = 13 ∧
    ∀ {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape),
      let h := ∃ k, StopsIn (sourceStep M) k z
      let c := draw (m ++ anySites M z)
      let hit := fun t => ∃ x y, Match L (run hostRule t c) x y
      (h ↔ ∃ t, hit t) ∧ ¬ hit 0 ∧ (h ↔ ∃ t, run hostRule t c 0 0 = true) ∧
      (h → ∃ t, hit (2*t) ∧ run hostRule (2*t) c 0 0 = true ∧
        ∀ j, j < 2*t → ¬ hit j ∧ run hostRule j c 0 0 = false) := by
  obtain ⟨D,available'⟩ := available
  refine ⟨D,?_⟩
  intro L gap oddL
  obtain ⟨B,cfg⟩ := available' L gap oddL
  refine ⟨markerSites L,marker_size L,?_⟩
  intro N M z h c hit
  have yes (hs : h) : ∃ t, hit (2*t) ∧ run hostRule (2*t) c 0 0 = true ∧
      ∀ j, j < 2*t → ¬ hit j ∧ run hostRule j c 0 0 = false := by
    obtain ⟨n,stops⟩ := (universal_simulation M z 0).mp hs
    refine ⟨time M z n / 2,?_⟩
    rw [show 2*(time M z n/2) = time M z n by unfold time; omega]
    exact Marked.first M z cfg n stops
  refine ⟨⟨?_,?_⟩,idle_miss M z cfg 0 (fun _ _ => Nat.zero_le _),⟨?_,?_⟩,yes⟩
  · intro hs
    obtain ⟨t,found,_⟩ := yes hs
    exact ⟨2*t,found⟩
  · rintro ⟨t,found⟩
    exact Classical.byContradiction fun no => (silent M z cfg no t).1 found
  · intro hs
    obtain ⟨t,_,live,_⟩ := yes hs
    exact ⟨2*t,live⟩
  · rintro ⟨t,live⟩
    exact Classical.byContradiction fun no => Bool.noConfusion
      (live.symm.trans (silent M z cfg no t).2)

end CA.SerialLine.Planar
