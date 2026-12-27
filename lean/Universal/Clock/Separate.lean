/- A cable meets a station only at an endpoint. Parallel runs share no interior tiles. -/
import Universal.Clock.Collision
namespace CA.Clock
set_option maxHeartbeats 3000000
variable {n t s : Int} {e f : Cable} {i j : Nat} {p q : Pt}
theorem endlen (_h : Fits n e) (a : On n e 11 t p) :
    e.recv=false ∧ len n e 11 = 4 := by
  have k := a.active
  cases r : e.recv <;> simp [len, pt, par, vert, dir, xs, r] at k ⊢ <;> omega

theorem source4 (a : On n e 0 t p) : e.send=true ∧ len n e 0 = 4 := by
  have k := a.active
  cases r : e.send <;> simp [len, pt, par, vert, dir, ys, r] at k ⊢ <;> omega

theorem along_start (a : On n e i t p)
    (hi : i=0 ∨ i=1 ∧ e.send=false) :
    0 ≤ t ∧ t ≤ len n e i ∧
    par (vert i) p = par (vert i) (station n e.src) + t := by
  have hh : tm n e i = 0 := by
    rcases hi with rfl|⟨rfl,h⟩ <;> simp_all [tm,len,dir,vert,pt,par,ys]
  have ha := a.lo; have hb := a.hi; have hc := a.atPos
  rw [tm,hh] at hb; rw [hh] at ha hc
  refine ⟨ha,by omega,?_⟩
  rcases hi with rfl|⟨rfl,h⟩ <;> simpa [dir,pt,par,station,vert,xs,ys] using hc

theorem along_end (he : Fits n e) (a : On n e i t p)
    (hi : i=11 ∨ i=10 ∧ e.recv=true) :
    t ≤ delay n ∧ delay n - t ≤ len n e i ∧
    par (vert i) p = par (vert i) (station n e.dst) +
       move n (if vert i then e.dy else e.dx) - (delay n - t) := by
  have hh : tm n e (i+1) = delay n := by
    rcases hi with rfl|⟨rfl,h⟩
    · exact he.total
    · have ht := he.total
      change tm n e 11 = _
      rw [tm] at ht
      simpa [len,dir,pt,par,vert,xs,h] using ht
  have ha := a.lo; have hb := a.hi; have hc := a.atPos
  rw [hh] at hb; rw [tm] at hh
  refine ⟨hb,by omega,?_⟩
  rcases hi with rfl|⟨rfl,h⟩ <;>
    simp [len,dir,pt,par,station,vert,xs,ys] at hc hh ⊢ <;> omega

theorem cancel_move (h : EqL n a (b + move n d - r)) : EqL n a (b-r) := by
  have k : side n ∣ move n d := by unfold move; (repeat' first | split) <;> simp
  unfold EqL at *
  rw [show a-(b-r) = a-(b+move n d-r)+move n d by omega]
  exact Int.dvd_add h k

theorem atEnds (he : Fits n e) (hf : Fits n f) (a : On n e i t p) (b : On n f j s q)
    (h : Same n p q) (hv : vert i = vert j)
    (m : e.src=f.dst ∧ ((i=0 ∧ j=10 ∧ f.recv=true) ∨ (i=1 ∧ j=11 ∧ e.send=false))) :
    t=0 ∧ s=delay n := by
  obtain ⟨a1,a2,a3⟩ := along_start a (by grind)
  obtain ⟨b1,b2,b3⟩ := along_end hf b (by grind)
  have k := h.parEq (vert j)
  rw [← hv,a3,hv,b3,m.1] at k
  have la := (he.leg i a.ix).2.2.2.1
  have lb := (hf.leg j b.ix).2.2.2.1
  have l : len n e i = 4 ∨ len n f j = 4 := by
    rcases m.2 with ⟨rfl,-⟩|⟨-,rfl,-⟩
    · exact .inl (source4 a).2
    · exact .inr (endlen hf b).2
  have := (cancel_move k).small he.pos (by omega) (by omega)
  omega

theorem separation (he : Fits n e) (hf : Fits n f) (ok : Compatible e f)
    (a : On n e i t p) (b : On n f j s q)
    (h : Same n p q) (hv : vert i = vert j) :
    (e=f ∧ i=j ∧ t=s ∧ p=q) ∨ (t=0 ∧ s=delay n) ∨ (t=delay n ∧ s=0) := by
  rcases classified he hf ok a b h hv with ⟨rfl,rfl⟩|k|k
  · exact .inl ⟨rfl,rfl,same_leg he a b h⟩
  · exact .inr (.inl (atEnds he hf a b h hv k))
  · have := atEnds hf he b a ⟨h.1.symm,h.2.symm⟩ hv.symm (by grind)
    exact .inr (.inr this.symm)

-- No intermediate point can occupy any station.
theorem station_free (he : Fits n e) (a : On n e i t p)
    {z : Int} (hz : 0 ≤ z ∧ z < n) (h : Same n p (station n z)) :
    (t=0 ∧ e.src=z) ∨ (t=delay n ∧ e.dst=z) := by
  have k := h.perpEq (vert i)
  rw [a.track] at k
  have st : stamp n (perp (vert i) (station n z)) (if vert i then z else -z) 0 := by
    unfold stamp; refine ⟨50,?_⟩; cases r : vert i <;> simp [station,perp,anchor,pitch] <;> omega
  obtain ⟨r,d⟩ := stamp_match (line_stamp n e i a.ix) st k
    (by rcases cases12 i a.ix with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [tag] <;> split <;> decide) (by decide)
  have ch : ((i=0 ∨ i=1 ∧ e.send=false) ∧ e.src=z) ∨
            ((i=11 ∨ i=10 ∧ e.recv=true) ∧ e.dst=z) := by
    have a1 := close_ids he.start hz; have a2 := neg_ids he.start hz
    have b1 := close_ids he.stop hz; have b2 := neg_ids he.stop hz
    rcases cases12 i a.ix with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [tag, key, vert] at r d ⊢ <;> grind
  have b := h.parEq (vert i)
  have l := (he.leg i a.ix).2.2.2.1
  rcases ch with ⟨hi,rfl⟩|⟨hi,rfl⟩
  · obtain ⟨u,w,v⟩ := along_start a hi
    have := b.small he.pos (by omega) (by omega)
    exact .inl ⟨by omega,rfl⟩
  · obtain ⟨u,w,v⟩ := along_end he a hi
    have k := b.symm
    rw [v] at k
    have := (cancel_move k).small he.pos (by omega) (by omega)
    exact .inr ⟨by omega,rfl⟩
end CA.Clock
