/- Classify contacts between two parallel closed runs, modulo translation. -/
import Universal.Clock.Tracks
namespace CA.Clock
set_option maxHeartbeats 4000000

variable {n t s : Int} {e f : Cable} {i j : Nat} {p q : Pt}
def Same (n : Int) (p q : Pt) := EqL n p.1 q.1 ∧ EqL n p.2 q.2
theorem Same.parEq (h : Same n p q) (b : Bool) : EqL n (par b p) (par b q) := by
  cases b; exact h.1; exact h.2
theorem Same.perpEq (h : Same n p q) (b : Bool) : EqL n (perp b p) (perp b q) := by
  cases b; exact h.2; exact h.1

structure On (n : Int) (e : Cable) (i : Nat) (t : Int) (p : Pt) : Prop where
  ix : i < 12
  active : 0 < len n e i
  lo : tm n e i ≤ t
  hi : t ≤ tm n e (i+1)
  track : perp (vert i) p = line n e i
  atPos : par (vert i) p = par (vert i) (pt n e i) + dir i * (t - tm n e i)

structure Compatible (e f : Cable) : Prop where
  ids : e.num = f.num → e = f
  sends : e.src = f.src → e.send = f.send → e = f
  recvs : e.dst = f.dst → e.recv = f.recv → e = f

theorem equal_tracks (a : On n e i t p) (b : On n f j s q)
    (h : Same n p q) (hv : vert i = vert j) :
    EqL n (line n e i) (line n f j) := by
  rw [← a.track, ← b.track,hv]
  exact h.perpEq _

theorem neg_ids {x y : Int} (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n)
    (h : n ∣ -x - -y) : x=y := by
  rw [show -x - -y = y-x by omega] at h
  exact (close_ids hy hx h).symm

theorem classified (he : Fits n e) (hf : Fits n f) (ok : Compatible e f)
    (a : On n e i t p) (b : On n f j s q)
    (h : Same n p q) (hv : vert i = vert j) :
    (e=f ∧ i=j) ∨
    (e.src=f.dst ∧ ((i=0 ∧ j=10 ∧ f.recv=true) ∨ (i=1 ∧ j=11 ∧ e.send=false))) ∨
    (e.dst=f.src ∧ ((i=10 ∧ j=0 ∧ e.recv=true) ∨ (i=11 ∧ j=1 ∧ f.send=false))) := by
  have ai := a.ix
  have bj := b.ix
  have aa := a.active
  have bb := b.active
  obtain ⟨r,d⟩ := identifies he hf ai bj hv (equal_tracks a b h hv)
  have az : i = 0 → e.send = true := by
    intro hi; subst i; cases hh : e.send <;> simp [len, pt, dir, par, vert, ys, hh] at aa ⊢
  have bz : j = 0 → f.send = true := by
    intro hj; subst j; cases hh : f.send <;> simp [len, pt, dir, par, vert, ys, hh] at bb ⊢
  have ae : i = 11 → e.recv = false := by
    intro hi; subst i; cases hh : e.recv <;> simp [len, pt, dir, par, vert, xs, hh] at aa ⊢
  have be : j = 11 → f.recv = false := by
    intro hj; subst j; cases hh : f.recv <;> simp [len, pt, dir, par, vert, xs, hh] at bb ⊢
  have N := ok.ids
  have A := ok.sends
  have B := ok.recvs
  have aa' := close_ids he.start hf.start
  have aa'' := neg_ids he.start hf.start
  have bb' := close_ids he.stop hf.stop
  have bb'' := neg_ids he.stop hf.stop
  have ab' := close_ids he.start hf.stop
  have ab'' := neg_ids he.start hf.stop
  have ba' := close_ids he.stop hf.start
  have ba'' := neg_ids he.stop hf.start
  have nn := close_ids he.id hf.id
  clear a b he hf h ok aa bb
  rcases cases12 i ai with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases cases12 j bj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [key,vert,tag] at hv r d ⊢ <;> grind

theorem same_leg (he : Fits n e) (a : On n e i t p) (b : On n e i s q)
    (h : Same n p q) : t=s ∧ p=q := by
  have l := (he.leg i a.ix).2.2.2.1
  have aa := a.atPos
  have bb := b.atPos
  have ca := a.hi
  have cb := b.hi
  rw [tm] at ca cb
  have da := a.lo
  have db := b.lo
  have k := h.parEq (vert i)
  have y : perp (vert i) p = perp (vert i) q := a.track.trans b.track.symm
  have x : par (vert i) p = par (vert i) q := by
    apply EqL.small he.pos k <;> unfold dir at aa bb <;> split at aa <;> split at bb <;> first | omega | contradiction
  constructor
  · unfold dir at aa bb; split at aa <;> split at bb <;> first | omega | contradiction
  · apply Prod.ext <;> cases h' : vert i <;> simp [par,perp,h'] at x y <;> assumption

end CA.Clock
