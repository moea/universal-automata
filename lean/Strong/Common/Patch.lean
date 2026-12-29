import Interior
import Beacon

/-! Splice the new terminal into the certified orbit up to and including
    nominal entry. No assumption on the circuit after this event is needed. -/
namespace CA.AnyTick
open Gate Gate.Node Gate.Node.System Fabric
open Echo.Port.Cross.Layout (Traffic)
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def localView (c : Scene) := shift (-observeOrigin.1) (-observeOrigin.2) c
def patch (t : Nat) (c : Scene) : Scene :=
  fun x y => if window 0 x y then idle t x y else c x y

def atSlot (n : Station) (q : Nat) := Node.Q*q+n.offset+16
def before (n : Station) (t : Nat) := ∀ q, n.a q=true → t ≤ atSlot n q

def old (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train) (t : Nat) :=
  localView (layer (fabric a d w) t)

theorem local_at (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train)
    (t : Nat) (x y : Int) (close : Close 42 (0,0) (x,y)) :
    old a d w t x y = (station a).startAt t (x+observeOrigin.1) (y+observeOrigin.2) := by
  simp only [old,localView,shift,Int.sub_neg]
  exact terminal_only a d w t _ _ (by simp only [near,Close] at close ⊢; omega)

theorem normal (n : Station) (kind : n.c = .veto) (pos : n.p = observeOrigin)
    (hi : n.offset + 256 < Node.Q) (noB : ∀ q, n.b q=false)
    (r : Int) (t : Nat) (time : before n t)
    (zone : r=2 ∨ (r=4 ∧ before n (t+1))) (x y : Int) (inside : window r x y)
    (out : ¬window 0 x y) :
    n.startAt t (x+observeOrigin.1) (y+observeOrigin.2) = false := by
  have clear (j : Nat) : (x,y) ∉ (gate n.c).idle j := by
    rw [kind]
    exact fun h => out ((tiny j).2 _ h)
  have off (j : Nat) : n.body j (x+observeOrigin.1) (y+observeOrigin.2) = false := by
    rw [Station.body,draw_pose,pos]
    simp only [shift,orient,Frame.inv,Frame.act,Int.add_sub_cancel,draw]
    exact decide_eq_false (clear _)
  rw [n.left]
  split
  · rename_i active
    cases bit : n.a (n.epoch t) with
    | false =>
      rw [n.no_input _ bit (noB _)]
      exact off _
    | true =>
      have e := n.identify t hi (by omega)
      have l := time _ bit
      unfold atSlot at l
      have early : n.phase t ≤ 128 := by omega
      let j := 128-n.phase t
      have h : (n.window (n.epoch t)).frame (n.phase t) =
          draw (pose n.p .eye ((gate n.c).inSites (n.a (n.epoch t)) (n.b (n.epoch t)) j)) :=
        Movie.gate_before _ _ _ _ _ _ _ _ _ _ _ (by unfold j; omega)
      rw [h,bit,noB,draw_pose,pos]
      simp only [shift,orient,Frame.inv,Frame.act,Int.add_sub_cancel,draw]
      apply decide_eq_false
      rw [Plan.inSites,stage,List.mem_append,List.mem_append]
      rintro ((hit|hit)|hit)
      · exact clear _ hit
      · rw [kind] at hit
        obtain ⟨a,b⟩ := packet_off j (x,y) hit
        rcases zone with rfl | ⟨rfl,later⟩
        · exact a inside
        · have u := later _ bit
          unfold atSlot at u
          exact b (by unfold j; omega) inside
      · rw [kind] at hit
        exact List.not_mem_nil hit
  · exact off _

theorem clear (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train)
    (r : Int) (t : Nat) (time : before (station a) t)
    (zone : r=2 ∨ (r=4 ∧ before (station a) (t+1))) (x y : Int) (inside : window r x y) :
    patch t (old a d w t) x y = idle t x y := by
  unfold patch
  split
  · rfl
  · rename_i out
    have rle : r≤4 := by rcases zone with e|⟨e,_⟩ <;> omega
    have close := inside.1
    rw [local_at a d w t _ _ (by simp only [Close] at close ⊢; omega)]
    have z : idle t x y = false := decide_eq_false (fun h => out ((tiny t).1 (x,y) h))
    rw [z]
    exact normal (station a) rfl (centered 1) (Row.valid 1).1
      (fun q => a.zero q) r t time zone x y inside out

theorem arrival (n : Station) (kind : n.c = .veto) (pos : n.p = observeOrigin)
    (even : n.offset%2=0) (noB : ∀ q, n.b q=false) (q : Nat) (yes : n.a q=true)
    (x y : Int) :
    patch (atSlot n q) (localView (n.startAt (atSlot n q))) x y = impact x y := by
  obtain ⟨p,e⟩ := n.time (atSlot n q) q 128 (by decide) (by unfold atSlot; omega)
  have h : (n.window q).frame 128 =
      draw (pose n.p .eye ((gate n.c).inSites (n.a q) (n.b q) 0)) :=
    Movie.gate_before _ _ _ _ _ _ _ _ _ _ _ rfl
  have z : (atSlot n q)%2 = 0 := by unfold atSlot Node.Q; omega
  have same : idle (atSlot n q)=idle 0 := by unfold idle rest; rw [z]
  rw [patch,n.left,p,e,if_pos (by decide : 128 < 256),h,yes,noB,draw_pose,pos,kind,same]
  simp only [localView,shift,orient,Frame.inv,Frame.act,Int.sub_neg,Int.add_sub_cancel]
  simp only [impact,Plan.inSites,stage]
  change (if window 0 x y then draw (rest 0) x y else
    draw ((gate .veto).idle 0 ++ incoming 0) x y) = draw (rest 0 ++ incoming 0) x y
  split
  · rename_i inside
    have miss : (x,y) ∉ incoming 0 := fun h => (packet_off _ _ h).1 (by
      unfold window Close at inside ⊢; split at inside <;> split <;> omega)
    simp [draw,miss]
  · rename_i outside
    have no : (x,y) ∉ rest 0 := fun h => outside ((tiny 0).1 _ h)
    have no' : (x,y) ∉ (gate .veto).idle 0 := fun h => outside ((tiny 0).2 _ h)
    simp [draw,no,no']

theorem patch_at (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train)
    (q : Nat) (yes : (station a).a q=true) (x y : Int) (close : Close 42 (0,0) (x,y)) :
    let t := atSlot (station a) q
    patch t (old a d w t) x y = impact x y := by
  intro t
  have e := arrival (station a) rfl (centered 1)
    (by change (Row.cell 1).d % 2=0; decide +kernel) (fun q => a.zero q) q yes x y
  unfold patch at e ⊢
  simp only [localView,shift,Int.sub_neg] at e
  rw [local_at _ _ _ _ _ _ close]
  exact e

#print axioms patch_at
#print axioms clear
end CA.AnyTick
