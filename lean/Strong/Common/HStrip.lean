import HJoin
/-! Horizontal strips can be joined at their end cuts. The support bounds
grow only with the exterior endpoints and the largest transverse excursion. -/
namespace CA.Wire
open Gate
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000

def diag (x : Int) : Rigid := ⟨(x,x),.eye⟩
def westPort (x : Int) := port x x .eye

/-- The body lies in a strip from l to q with cuts p and q. Usually p=l.
The parity stage has a small left overhang. -/
structure Strip (a : Link) (B l p q d : Int) : Prop where
  delivery : Delivers a (westPort p) (westPort q) (q-p+d).toNat
  ordered : l ≤ p ∧ p ≤ q ∧ 0 ≤ d
  start : Fence a west (-2*l)
  stop : Fence a east (2*q)
  top : Fence a north 116
  bottom : Fence a south (2*B+116)

theorem Fence.weaken {a : Link} {f : Point → Int} {c d : Int}
    (h : Fence a f c) (u : c ≤ d) : Fence a f d := by
  constructor
  · intro p hp; have := h.fixed p hp; omega
  · intro i p hp; have := h.moving i p hp; omega

theorem Fence.translate {a : Link} {f : Point → Int} {c : Int} (h : Fence a f c)
    (x u : Int) (eq : ∀ p, f p = f ((diag x).pull p) + u) :
    Fence ((diag x).place a) f (c+u) := by
  constructor
  · intro p hp
    have := h.fixed ((diag x).pull p) hp
    rw [eq p]
    omega
  · intro i p hp
    have := h.moving i ((diag x).pull p) hp
    rw [eq p]
    omega

theorem shift_westPort (x y : Int) : (diag x).socket (westPort y) = westPort (x+y) := rfl

theorem Strip.translate {a : Link} {B l p q d : Int} (h : Strip a B l p q d) (x : Int) :
    Strip ((diag x).place a) B (x+l) (x+p) (x+q) d := by
  have v := h.delivery.move (diag x)
  rw [shift_westPort,shift_westPort] at v
  have o := h.ordered
  refine ⟨?_,by omega,?_,?_,?_,?_⟩
  · rw [show x+q-(x+p)+d=q-p+d by omega]
    exact v
  · exact (h.start.translate x (-2*x)
      (by intro z; simp only [west,diag,Rigid.pull,Frame.inv,Frame.act]; omega)).weaken (by omega)
  · exact (h.stop.translate x (2*x)
      (by intro z; simp only [east,diag,Rigid.pull,Frame.inv,Frame.act]; omega)).weaken (by omega)
  · exact (h.top.translate x 0
      (by intro z; simp only [north,diag,Rigid.pull,Frame.inv,Frame.act]; omega)).weaken (by omega)
  · exact (h.bottom.translate x 0
      (by intro z; simp only [south,diag,Rigid.pull,Frame.inv,Frame.act]; omega)).weaken (by omega)

theorem Strip.append {a b : Link} {B l p q r d t : Int}
    (ha : Strip a B l p q d) (hb : Strip b B q q r t) :
    Strip (chain a b) B l p r (d+t) := by
  have u := ha.ordered
  have v := hb.ordered
  have sep := separate_halves ha.delivery.enclosed hb.delivery.enclosed ha.stop
    (hb.start.weaken (by omega))
  refine ⟨?_,by omega,ha.start.chain (hb.start.weaken (by omega)),
    (ha.stop.weaken (by omega)).chain hb.stop,ha.top.chain hb.top,ha.bottom.chain hb.bottom⟩
  rw [show (r-p+(d+t)).toNat=(q-p+d).toNat+(r-q+t).toNat by omega]
  exact ha.delivery.chain hb.delivery sep

def ordinary (i r : Int) := (diag 128).place (evenPath (114-i) 128 r 220 r)

theorem ordinary_ok (B i r : Int) (lo : 128 ≤ r) (hi : r ≤ B) (il : 0 ≤ i) (iu : i ≤ 64) :
    Strip (ordinary i r) B i i 512 (60+2*r) := by
  have h : Strip (evenPath (114-i) 128 r 220 r) B (i-128) (i-128) 384 (60+2*r) := by
    obtain ⟨l,u⟩ := even_fences (114-i) 128 r 220 r (by omega) (by decide)
      (by omega) (by decide) (by omega)
    refine ⟨?_,by omega,l.weaken (by omega),u.weaken (by omega),?_,?_⟩
    · have h := evenPath_ok (114-i) 128 r 220 r (by omega) (by decide)
        (by omega) (by decide) (by omega)
      rw [show -(114-i)-14=i-128 by omega,show -r+220+r+128+36=384 by omega,
        show r+220-r+128+36=384 by omega,
        show 114-i+14+96+r+220+r+128=384-(i-128)+(60+2*r) by omega] at h
      exact h
    · unfold evenPath; close_fence
    · unfold evenPath; close_fence
  simpa only [ordinary,show 128+(i-128)=i by omega,show (128:Int)+384=512 by decide]
    using h.translate 128

def parityStart (D : Int) := delay 0 64 512 0 (if D%2=0 then 512 else 511)

theorem parity_ok (B D : Int) (hi : 256 ≤ B) :
    Strip (parityStart D) B (-58) (-14) 576 (if D%2=0 then 512 else 511) := by
  have h := delay_ok 0 64 512 0 (if D%2=0 then 512 else 511)
    (by decide) (by decide) (by decide) (by split <;> decide) (by split <;> decide)
  refine ⟨?_,by split <;> omega,?_,?_,?_,?_⟩
  · rw [show 576-(-14)+(if D%2=0 then 512 else 511 : Int) =
       0+14+512+(if D%2=0 then 512 else 511)+64 by omega]
    exact h
  all_goals unfold parityStart delay
  all_goals split <;> simp
  all_goals first | unfold evenPath; close_fence | unfold oddPath; close_fence

end CA.Wire
