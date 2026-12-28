import HCompiler
/-! Physical bounding boxes for the compiled route descriptors. Coordinates
are the doubled diagonal projections x+y and x−y. -/
namespace CA.Fabric.Path
open Gate
set_option maxHeartbeats 3000000

structure Rect where
  x0 : Int
  x1 : Int
  y0 : Int
  y1 : Int
  deriving DecidableEq

def Rect.contains (b : Rect) (p : Point) : Prop :=
  b.x0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ b.x1 ∧ b.y0 ≤ p.1-p.2 ∧ p.1-p.2 ≤ b.y1

def Rect.apart (a b : Rect) : Bool :=
  decide (a.x1+4 < b.x0 ∨ b.x1+4 < a.x0 ∨ a.y1+4 < b.y0 ∨ b.y1+4 < a.y0 ∨
    a.x1<a.x0 ∨ b.x1<b.x0 ∨ a.y1<a.y0 ∨ b.y1<b.y0)

theorem Rect.separates {a b : Rect} (h : a.apart b = true) :
    Far a.contains b.contains := by
  intro p hp q hq hc
  simp only [apart,decide_eq_true_eq] at h
  unfold contains at hp hq
  unfold Close at hc
  omega

def localBox (a : Anchor) (l r b t : Int) : Rect :=
  let x := a.p.1+a.p.2
  let y := a.p.1-a.p.2
  match a.m with
  | .eye => ⟨x+l,x+r,y+b,y+t⟩
  | .swap => ⟨x+l,x+r,y-t,y-b⟩
  | .ccw => ⟨x-t,x-b,y+l,y+r⟩
  | .cw => ⟨x+b,x+t,y-r,y-l⟩
  | .X => ⟨x-t,x-b,y-r,y-l⟩
  | .Y => ⟨x+b,x+t,y+l,y+r⟩
  | .half => ⟨x-r,x-l,y-t,y-b⟩
  | .anti => ⟨x-r,x-l,y+b,y+t⟩

theorem local_spec (a : Anchor) (l r b t : Int) (p : Point) :
    (localBox a l r b t).contains p ↔ l ≤ ahead a.jack p ∧ ahead a.jack p ≤ r ∧
      b ≤ across a.jack p ∧ across a.jack p ≤ t := by
  cases a with
  | mk z m g =>
    cases m <;> simp only [Rect.contains,localBox,ahead,across,Anchor.jack,
      input,forward,lateral,Frame.act,Frame.inv] <;> omega

structure Leg where
  a : Anchor
  c : Code

/-- Use the false/false case for any occupied site. The true/true case
encloses permanent hardware, including each device's active interval.
The straight segment has no permanent hardware. -/
def Leg.box (l : Leg) (head tail : Bool) : Rect :=
  match l.c with
  | .line n =>
    if head && tail then ⟨1,0,1,0⟩ else
    localBox l.a (if head then 16 else -11) (2*n + if tail then -16 else 11) (-11) 11
  | .turn s t =>
    let before := if head then Wire.edgeMin s t + 512 else -11
    let after := if tail then Wire.edgeMax s t else 523
    localBox l.a before (if t then 538 else 736)
      (if s then -48 else -after) (if s then after else 48)
  | .pack _ =>
    localBox l.a (if head then 16 else -11) (2*packedSpan + if tail then -16 else 11)
      (-(4*(Trunk.count:Int)+127)) 127

def Leg.runs (l : Leg) (w : Trip) : Prop :=
  ∃ (bits : Nat → Bool) (h : l.c.ok=true), w = make l.a bits l.c h

theorem Leg.runs.initial {l : Leg} {w : Trip} (h : l.runs w) :
    w.src = l.a.jack ∧ w.g = l.a.g ∧ w.n = l.c.duration := by
  obtain ⟨bs,hc,rfl⟩ := h
  have b := built l.a bs l.c hc
  exact ⟨b.start,b.birth,b.time⟩

theorem Leg.runs.bounds {l : Leg} {w : Trip} (h : l.runs w)
    (p : Point) (hp : w.l.fixed p ∨ uses w p) :
    (l.box false false).contains p := by
  rcases l with ⟨a,c⟩
  cases c with
  | line n =>
    obtain ⟨bs,hc,rfl⟩ := h
    exact (local_spec _ _ _ _ _ _).mpr
      ((straight_bounds a.p a.m a.g bs n (short_line hc).1 (short_line hc).2).in_box p hp)
  | turn s t =>
    obtain ⟨bs,hc,rfl⟩ := h
    exact (local_spec _ _ _ _ _ _).mpr ((corner_box a.p a.m a.g bs s t).in_box p hp)
  | pack d =>
    obtain ⟨bs,hc,rfl⟩ := h
    exact (local_spec _ _ _ _ _ _).mpr
      ((packed_box a.p a.m a.g bs d (budget hc)).in_box p hp)

theorem Leg.runs.fixed {l : Leg} {w : Trip} (h : l.runs w)
    (p : Point) (hp : w.l.fixed p) : (l.box true true).contains p := by
  rcases l with ⟨a,c⟩
  cases c with
  | line n =>
    obtain ⟨bs,hc,rfl⟩ := h
    exact False.elim hp
  | turn s t =>
    obtain ⟨bs,hc,rfl⟩ := h
    have v := corner_fixed a.p a.m a.g bs s t p hp
    simp only [box,ite_true,local_spec]
    cases s <;> cases t <;>
      simp only [side,Anchor.jack,Bool.false_eq_true,ite_true,ite_false] at v ⊢ <;> omega
  | pack d =>
    obtain ⟨bs,hc,rfl⟩ := h
    have v := (packed_clip a.p a.m a.g bs d (budget hc)).fixed p hp
    have u := (packed_box a.p a.m a.g bs d (budget hc)).in_box p (.inl hp)
    simp only [box,ite_true,local_spec]
    change 16 ≤ ahead a.jack p ∧ ahead (input (alongLine a.p a.m packedSpan) a.m) p ≤ -16 at v
    rw [straight_exit] at v
    exact ⟨v.1,by unfold Anchor.jack at v ⊢; omega,u.2.2⟩

theorem Leg.runs.inside {l : Leg} {w : Trip} (h : l.runs w) (t : Nat)
    (p : Point) (hp : front w.part t p.1 p.2 = true) :
    (l.box false false).contains p := by
  apply h.bounds
  rcases w.bounds t p hp with s|⟨t,u⟩
  · exact .inl s
  · exact .inr ⟨_,t,u⟩

theorem Leg.runs.apart {l r : Leg} {a b : Trip} (ha : l.runs a) (hb : r.runs b)
    (d : (l.box false false).apart (r.box false false) = true) : Apart a.part b.part := by
  intro t x y z u v p
  exact Rect.separates d (x,y) (ha.inside t _ z) (u,v) (hb.inside t _ p)

theorem Leg.runs.timed {l r : Leg} {a b : Trip} (ha : l.runs a) (hb : r.runs b)
    (d : (l.box false false).apart (r.box true true) = true)
    (e : (l.box true true).apart (r.box false false) = true)
    (time : ∀ t, age a.g t < a.n → age b.g t < b.n → False) : Apart a.part b.part := by
  intro t x y z u v p
  rcases a.bounds t (x,y) z with hx|⟨hx,_⟩
  · exact Rect.separates e _ (ha.fixed _ hx) _ (hb.inside t (u,v) p)
  rcases b.bounds t (u,v) p with hy|⟨hy,_⟩
  · exact Rect.separates d _ (ha.inside t (x,y) z) _ (hb.fixed _ hy)
  exact False.elim (time _ hx hy)

theorem Leg.runs.interleaved {l r : Leg} {a b : Trip} (ha : l.runs a) (hb : r.runs b)
    (d : (l.box false false).apart (r.box true true) = true)
    (e : (l.box true true).apart (r.box false false) = true)
    (u v : Trunk.Route) (start : Nat) (hu : u.good=true) (hv : v.good=true)
    (ne : u.phase ≠ v.phase) (ta : fits a u start) (tb : fits b v start) : Apart a.part b.part :=
  Fabric.interleaved a b u v start hu hv ne ta tb
    (fun x hx y hy => Rect.separates d x (ha.bounds x (.inl hx)) y (hb.fixed y hy))
    (fun x hx y hy => Rect.separates d x (ha.bounds x (.inr hx)) y (hb.fixed y hy))
    (fun x hx y hy => Rect.separates e x (ha.fixed x hx) y (hb.bounds y (.inr hy)))

def ledger (a : Anchor) : List Code → List Leg
  | [] => []
  | c::cs => ⟨a,c⟩::ledger (advance a c) cs

def Span.legs (s : Span) := ledger s.start s.code

inductive Aligned : List Leg → List Trip → Prop
  | nil : Aligned [] []
  | cons {l t ls ts} : Leg.runs l t → Aligned ls ts → Aligned (l::ls) (t::ts)

theorem Aligned.exists_left {ls ts} (h : Aligned ls ts) {t} (ht : t ∈ ts) :
    ∃ l ∈ ls, l.runs t := by
  induction h with
  | nil => contradiction
  | @cons l u ls ts g _ ih =>
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨l,by simp,g⟩
    · obtain ⟨a,ha,k⟩ := ih ht
      exact ⟨a,by simp [ha],k⟩

theorem compile_legs (a : Anchor) (bits : Nat → Bool) (r : Nat)
    (cs : List Code) (h : admissible r cs=true) :
    Aligned (ledger a cs) (compile a bits r cs h) := by
  induction cs generalizing a r with
  | nil => exact .nil
  | cons c cs ih => exact .cons ⟨bits,(current h).1,rfl⟩ (ih _ _ (current h).2.2)

theorem Span.member (s : Span) (h : s.check=true) (bits : Nat → Bool)
    (t : Trip) (ht : t ∈ s.trips h bits) : ∃ l ∈ s.legs, l.runs t := by
  have f := compile_legs s.start bits _ _ (s.ready h).1
  exact f.exists_left ht

end CA.Fabric.Path
