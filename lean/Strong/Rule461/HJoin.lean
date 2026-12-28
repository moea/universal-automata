import HMovie
/-! Butt joints between unbounded physical routes. There is an exact shared
H packet at the joint. Fixed hardware stays clear on each side. -/
namespace CA.Wire
open Gate Stage
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

def east (p : Point) : Int := p.1+p.2
def west (p : Point) : Int := -p.1-p.2
def north (p : Point) : Int := p.1-p.2
def south (p : Point) : Int := -p.1+p.2

structure Fence (a : Link) (proj : Point → Int) (c : Int) : Prop where
  fixed : ∀ p, a.fixed p → proj p + 16 ≤ c
  moving : ∀ i p, a.moving i p → proj p ≤ c + 11

theorem Fence.chain {a b : Link} {proj : Point → Int} {c : Int}
    (u : Fence a proj c) (v : Fence b proj c) : Fence (chain a b) proj c := by
  constructor
  · intro p h
    exact Or.elim h (u.fixed p) (v.fixed p)
  · intro i p h
    exact Or.elim h (u.moving i p) (v.moving _ p)

theorem turn_fence (x y : Int) (m : Frame) (a : Box) (proj : Point → Int) (c : Int)
    (h : ∀ p, Close 48 ((Rigid.mk (x,y) m).atPoint a.center) p → proj p + 16 ≤ c) :
    Fence (turn x y m a).wire proj c := ⟨h,fun _ _ z => False.elim z⟩

theorem move_fence (x y : Int) (m : Frame) (l : Bool) (n : Nat) (proj : Point → Int) (c : Int)
    (h : ∀ i p, 0 ≤ i → i ≤ (n:Int) → Close 11 (alongLine (x,y) m i) p → proj p ≤ c+11) :
    Fence (move x y m l n).wire proj c :=
  ⟨fun _ z => False.elim z,fun i p hz => h i p hz.1 hz.2.1 hz.2.2⟩

macro "close_fence" : tactic => `(tactic| (
  simp only [Staged,List.map_cons,List.map_nil,series]
  repeat' apply Fence.chain
  all_goals first | apply move_fence | apply turn_fence
  all_goals simp [Close,Rigid.atPoint,Frame.act,alongLine,h,u,d,adapter,east,west,north,south]
  all_goals intros; omega))

theorem even_fences (l r a k b : Int)
    (hl : 36 ≤ l) (hr : 36 ≤ r) (_ha : 64 ≤ a) (hk : 139 ≤ k) (_hb : 64 ≤ b) :
    Fence (evenPath l r a k b) west (2*(l+14)) ∧
    Fence (evenPath l r a k b) east (2*(k+36+r)) := by
  unfold evenPath
  constructor <;> close_fence

theorem odd_fences (l r a k b : Int)
    (hl : 36 ≤ l) (hr : 36 ≤ r) (_ha : 64 ≤ a) (hk : 64 ≤ k) (_hb : 64 ≤ b) :
    Fence (oddPath l r a k b) west (2*(l+14)) ∧
    Fence (oddPath l r a k b) east (2*(k+111+r)) := by
  unfold oddPath
  constructor <;> close_fence

theorem elbow_fences (s t : Bool) (l r : Int) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    Fence (elbow s t l r) west (2*(l+256)) ∧
    Fence (elbow s t l r) (if s then north else south) (2*(r+256)) := by
  cases s <;> cases t <;> simp only [elbow,Bool.false_eq_true,ite_false,ite_true]
  all_goals constructor <;> close_fence

theorem delay_fences (l r x s z : Int)
    (hl : 36 ≤ l) (hr : 36 ≤ r) (hx : 175 ≤ x) (hu : 351+s ≤ z) (hd : 351-s ≤ z) :
    Fence (delay l r x s z) west (2*(l+14)) ∧
    Fence (delay l r x s z) east (2*(x+r)) := by
  unfold delay
  split
  · have h := even_fences l r ((z-60-s)/2) (x-36) ((z-60+s)/2)
      hl hr (by omega) (by omega) (by omega)
    rwa [show x-36+36=x by omega] at h
  · dsimp only
    have h := odd_fences l r ((z-95-s)/2-64) (x-111) ((z-95-s)/2-64+68+s)
      hl hr (by omega) (by omega) (by omega)
    rwa [show x-111+111=x by omega] at h

theorem Fence.active {w : Link} {proj : Point → Int} {c : Int}
    (h : Fence w proj c) (v : Enclosed w) (p : Point) (hp : Busy w p) :
    proj p ≤ c+11 := by
  obtain ⟨k,hk,e⟩ := hp
  rcases v.active k hk p e with g|g
  · have := h.fixed _ g
    omega
  · exact h.moving _ _ g

theorem Fence.shift {w : Link} {c : Int} (h : Fence w west c) (p : Point) :
    Fence ((Rigid.mk p .eye).place w) west (c+west p) := by
  constructor
  · intro q hq
    have e := h.fixed ((Rigid.mk p .eye).pull q) hq
    simp only [west,Rigid.pull,Frame.act,Frame.inv] at e ⊢
    omega
  · intro i q hq
    have e := h.moving i ((Rigid.mk p .eye).pull q) hq
    simp only [west,Rigid.pull,Frame.act,Frame.inv] at e ⊢
    omega

theorem separate_halves {a b : Link} {c : Int}
    (va : Enclosed a) (vb : Enclosed b)
    (fa : Fence a east c) (fb : Fence b west (-c)) : Independent a b := by
  constructor
  · intro p hp q hq h
    have i := fa.fixed p (va.quiet _ hp)
    have j := fb.fixed q (vb.quiet _ hq)
    unfold east at i
    unfold west at j
    unfold Close at h
    omega
  · intro p hp q hq h
    have i := fa.active va _ hp
    have j := fb.fixed q (vb.quiet _ hq)
    unfold east at i
    unfold west at j
    unfold Close at h
    omega
  · intro p hp q hq h
    have i := fa.fixed p (va.quiet _ hp)
    have j := fb.active vb _ hq
    unfold east at i
    unfold west at j
    unfold Close at h
    omega

theorem Delivers.chain {a b : Link} {p q z : Jack} {n m : Nat}
    (ha : Delivers a p q n) (hb : Delivers b q z m) (g : Independent a b) :
    Delivers (chain a b) p z (n+m) := by
  have eq := ha.stop.trans hb.start.symm
  exact ⟨chain_works ha.checked hb.checked g eq,
    chain_enclosed ha.checked hb.checked g eq ha.enclosed hb.enclosed,
    ha.start,hb.stop,by simp only [Wire.chain,ha.clock,hb.clock]⟩

def offset (r x s : Int) : Rigid := ⟨(x+s+r+256,x-s+r+256),.eye⟩

def turnDelay (l r x s z : Int) (u v : Bool) (j : Int) :=
  chain (delay l r x s z) ((offset r x s).place (elbow u v 0 j))

theorem turnDelay_ok (l r x s z : Int) (u v : Bool) (j : Int)
    (hl : 36 ≤ l) (hr : 36 ≤ r) (hx : 175 ≤ x) (hu : 351+s ≤ z)
    (hd : 351-s ≤ z) (hj : 0 ≤ j) :
    Delivers (turnDelay l r x s z u v j)
      (port (-l-14) (-l-14) .eye)
      (port (x+s+r+256+(if u then j+256 else -j-256))
            (x-s+r+256+(if u then -j-256 else j+256)) (outFrame u v))
      (l+14+x+z+r+512+extra u v+j).toNat := by
  have a := delay_ok l r x s z (by omega) (by omega) hx hu hd
  have b := (elbow_ok u v 0 j (by decide) hj).move (offset r x s)
  have o := (delay_fences l r x s z hl hr hx hu hd).2
  have i := (elbow_fences u v 0 j (by decide) hj).1.shift (offset r x s).origin
  rw [show 2*(0+256)+west (offset r x s).origin = -(2*(x+r)) by
        simp only [west,offset]; omega] at i
  have g := separate_halves a.enclosed b.enclosed o i
  have eq : (offset r x s).socket (port (-0-256) (-0-256) .eye) =
      port (x+s+r) (x-s+r) .eye := by
    simp [offset,Rigid.socket,Rigid.atPoint,port,comp,Frame.act] <;> omega
  rw [eq] at b
  have h := a.chain b g
  have T : (l+14+x+z+r).toNat+(0+512+extra u v+j).toNat =
      (l+14+x+z+r+512+extra u v+j).toNat := by
    cases u <;> cases v <;> simp only [extra] <;> omega
  rw [T] at h
  have ex : comp .eye (outFrame u v) = outFrame u v := by cases u <;> cases v <;> rfl
  simpa only [offset,turnDelay,port,Rigid.socket,Rigid.atPoint,Frame.act,ex] using h

end CA.Wire
