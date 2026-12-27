/- Program turns once for every periodic copy. The circuit specifies only station gates. -/
import Universal.Clock.Shield
namespace CA.Clock
set_option maxHeartbeats 2000000
variable {n t s : Int} {e f : Cable} {i j : Nat} {p q : Pt} {a b d u : Bool}

structure Net (n : Int) where
  has : Cable → Prop
  fits : ∀ {e}, has e → Fits n e
  compatible : ∀ {e f}, has e → has f → Compatible e f
variable {N : Net n}

def Inlet (n : Int) (e : Cable) (t : Int) (p : Pt) (b : Bool) :=
  ∃ i, On n e i t p ∧ tm n e i < t ∧ vert i = b
def Outlet (n : Int) (e : Cable) (t : Int) (p : Pt) (b : Bool) :=
  ∃ i, On n e i t p ∧ t < tm n e (i+1) ∧ vert i = b

theorem in_eq (he : Fits n e) (h : Inlet n e t p a) (k : Inlet n e t q b) : a=b := by
  obtain ⟨i,x,y,rfl⟩ := h; obtain ⟨j,w,z,rfl⟩ := k
  have := x.hi; have := w.hi
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := monotone he (show i+1 ≤ j from l) (Nat.le_of_lt w.ix); omega
  · rw [l]
  · have := monotone he (show j+1 ≤ i from l) (Nat.le_of_lt x.ix); omega

theorem out_eq (he : Fits n e) (h : Outlet n e t p a) (k : Outlet n e t q b) : a=b := by
  obtain ⟨i,x,y,rfl⟩ := h; obtain ⟨j,w,z,rfl⟩ := k
  have := x.lo; have := w.lo
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := monotone he (show i+1 ≤ j from l) (Nat.le_of_lt w.ix); omega
  · rw [l]
  · have := monotone he (show j+1 ≤ i from l) (Nat.le_of_lt x.ix); omega

theorem through (he : Fits n e) (ht : 0 ≤ t) (lt : t < delay n) :
    ∃ p b, Outlet n e t p b ∧ Inlet n e (t+1) (go p b) b := by
  obtain ⟨i,p,w,x⟩ := span he ht lt
  have := w.lo; have := x.hi
  exact ⟨p,vert i,⟨i,w,by omega,rfl⟩,i,x,by omega,rfl⟩

structure Visit (N : Net n) (e : Cable) (t : Int) (p : Pt) (a b : Bool) : Prop where
  has : N.has e
  lo : 0 < t
  hi : t < delay n
  arrive : Inlet n e t p a
  leave : Outlet n e t p b

theorem visit_in (k : N.has e) (ht : 0 < t) (lt : t < delay n)
    (h : Inlet n e t p a) : ∃ b, Visit N e t p a b := by
  obtain ⟨q,b,hq,_⟩ := through (N.fits k) (by omega : 0 ≤ t) lt
  obtain ⟨i,x,_⟩ := id h; obtain ⟨j,y,_⟩ := id hq
  have eq := On.unique (N.fits k) x y; subst q
  exact ⟨b,k,ht,lt,h,hq⟩

theorem visit_out (k : N.has e) (ht : 0 < t) (lt : t < delay n)
    (h : Outlet n e t p b) : ∃ a, Visit N e t p a b := by
  obtain ⟨q,a,_,hq⟩ := through (N.fits k) (by omega : 0 ≤ t-1) (by omega)
  rw [show t-1+1 = t by omega] at hq
  obtain ⟨i,x,_⟩ := id h; obtain ⟨j,y,_⟩ := id hq
  have eq := On.unique (N.fits k) x y
  rw [← eq] at hq
  exact ⟨a,k,ht,lt,hq,h⟩

theorem collision (v1 : Visit N e t p a b) (v2 : Visit N f s q d u)
    (ne : a ≠ b) (same : Same n p q) : d=a ∧ u=b := by
  have he := N.fits v1.has
  have hf := N.fits v2.has
  have ok := N.compatible v1.has v2.has
  have l := v1.lo; have r := v1.hi
  have eq : e=f ∧ t=s := by
    obtain ⟨i,x,_,ix⟩ := v1.arrive
    obtain ⟨j,y,_,iy⟩ := v1.leave
    obtain ⟨k,z,_,iz⟩ := v2.arrive
    rcases (show vert i = vert k ∨ vert j = vert k by rw [ix,iy,iz]; cases a <;> cases b <;> cases d <;> simp_all) with c|c
    · have := separation he hf ok x z same c; grind
    · have := separation he hf ok y z same c; grind
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨in_eq he v2.arrive v1.arrive,out_eq he v2.leave v1.leave⟩

theorem EqL.trans {x y z : Int} (h : EqL n x y) (g : EqL n y z) : EqL n x z := by
  unfold EqL at *
  rw [show x-z=x-y+(y-z) by omega]; exact Int.dvd_add h g

theorem Same.symm (h : Same n p q) : Same n q p := ⟨h.1.symm,h.2.symm⟩
theorem Same.trans {r : Pt} (h : Same n p q) (k : Same n q r) : Same n p r :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

def Turn (N : Net n) (r : Pt) (a : Bool) : Prop :=
  ∃ e t p b, Visit N e t p a b ∧ a ≠ b ∧ Same n p r
def Node (n : Int) (r : Pt) : Prop :=
  ∃ z, (0 ≤ z ∧ z < n) ∧ Same n (station n z) r

theorem Visit.free {r : Pt} (h : Visit N e t p a b) (eq : Same n p r) : ¬ Node n r := by
  rintro ⟨z,hz,hh⟩
  obtain ⟨i,x,_⟩ := h.arrive
  have := station_free (N.fits h.has) x hz (eq.trans hh.symm)
  have := h.lo; have := h.hi; omega

theorem EqL.mod64 {x y : Int} (h : EqL n x y) : x%64=y%64 := by
  obtain ⟨k,hk⟩ := h
  unfold side at hk
  rw [Int.mul_assoc] at hk
  omega

theorem Turn.lanes {r : Pt} (h : Turn N r a) : lane r.1 ∧ lane r.2 := by
  obtain ⟨e,t,p,b,v,ne,hh⟩ := h
  obtain ⟨i,hi,_,ix⟩ := v.arrive
  obtain ⟨j,hj,_,jx⟩ := v.leave
  have k := lane_leg hi
  have l := lane_leg hj
  rw [ix] at k; rw [jx] at l
  unfold lane; rw [← hh.1.mod64, ← hh.2.mod64]
  cases a <;> cases b <;> first | contradiction | exact ⟨k,l⟩ | exact ⟨l,k⟩

theorem Node.lanes {r : Pt} (h : Node n r) : lane r.1 ∧ lane r.2 := by
  obtain ⟨z,_,hh⟩ := h
  unfold lane; rw [← hh.1.mod64, ← hh.2.mod64]
  simp [station,anchor,pitch]; omega

def curve (m a : Bool) : Gate := if a == !m then .bend else .join
open Classical in
noncomputable def program (N : Net n) (g : Plan) : Plan := fun x y =>
  if Node n (x,y) then g x y
  else if Turn N (x,y) false then curve (even x y) false
  else if Turn N (x,y) true then curve (even x y) true else .cross

theorem sparse (N : Net n) (g : Plan) : Sparse (program N g) := by
  intro x y h
  unfold program at h
  split at h
  next k => exact k.lanes
  split at h
  next k => exact k.lanes
  split at h
  next k => exact k.lanes
  contradiction

#print axioms collision
#print axioms sparse
end CA.Clock
