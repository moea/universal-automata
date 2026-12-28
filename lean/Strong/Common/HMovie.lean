import Host
import HTurn
import GateClocked
/-! Timed interface to clocked components. Slices of a path may be scheduled
one pair of ticks at a time. -/
namespace CA.Wire
open Gate Gate.Assembly

theorem stays_finite {s : Scene} (h : Bounded s) (k : Nat) :
    Bounded (run hostRule (2*k) s) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨n,h⟩ := ih
    rw [Nat.mul_succ,show run hostRule (2*k+2) s = run hostRule 2 (run hostRule (2*k) s)
      from iter_add _ _ _ _]
    refine ⟨n+2,?_⟩
    intro x y hx
    rw [light2 _ _ empty _ _ (by
      intro i j ij
      apply h
      simp only [Close] at ij
      unfold dist at hx ⊢
      omega),diagonal_blank _ (by decide)]
    rfl

def Link.frame (a : Link) (b : Bool) (k : Nat) := run hostRule (2*k) (a.initial b)

def Link.slice (a : Link) (b : Bool) (k : Nat) : Movie hostRule 1 where
  first := a.frame b k
  last := a.frame b (k+1)
  finite := stays_finite (drawn _) k
  transition := by
    unfold Link.frame
    rw [Nat.mul_succ]
    exact (iter_add _ _ _ _).symm

variable {a : Link} {p q : Jack} {n : Nat}

def Delivers.movie (h : Delivers a p q n) (b : Bool) : Movie hostRule n where
  first := draw (a.idle 0 ++ onBit b (p.showAt 0))
  last := draw (a.idle n ++ onBit b (q.showAt 0))
  finite := drawn _
  transition := h.whole b

theorem Delivers.initial (h : Delivers a p q n) (b : Bool) :
    a.frame b 0 = draw (a.idle 0 ++ onBit b (p.showAt 0)) := by
  rw [←h.start]
  rfl

theorem Delivers.final (h : Delivers a p q n) (b : Bool) :
    a.frame b n = draw (a.idle n ++ onBit b (q.showAt 0)) := by
  unfold Link.frame Link.initial
  rw [h.start,h.whole]

theorem Delivers.inside (h : Delivers a p q n) (b : Bool) (k : Nat) (hk : k ≤ n)
    (z : Point) (hz : a.frame b k z.1 z.2 = true) : a.region k z :=
  h.enclosed.even h.checked b k (by rw [h.clock]; exact hk) z hz

theorem Delivers.all_ticks (h : Delivers a p q n) (b : Bool) (k : Nat) (hk : k ≤ 2*n)
    (z : Point) (hz : run hostRule k (a.initial b) z.1 z.2 ≠ decide (k%2=1)) :
    ∃ y, Close (k%2:Nat) z y ∧ a.region (k/2:Nat) y :=
  h.enclosed.all_ticks h.checked b k (by rw [h.clock]; exact hk) z hz

theorem Delivers.separate {a' : Link} {p' q' : Jack} {n' : Nat}
    (h : Delivers a p q n) (h' : Delivers a' p' q' n') (b b' : Bool)
    (k t : Nat) (hk : k ≤ n) (ht : t ≤ n')
    (gap : Far (a.region k) (a'.region t)) :
    SeparateAt 4 (a.frame b k) (a'.frame b' t) := by
  intro x y hx u v hu
  exact gap (x,y) (h.inside _ _ hk (x,y) hx) (u,v) (h'.inside _ _ ht (u,v) hu)

theorem Delivers.fixed (h : Delivers a p q n) (x : Point) (hx : Dormant a x) :
    a.fixed x := h.enclosed.quiet x hx

theorem Delivers.move (h : Delivers a p q n) (r : Rigid) :
    Delivers (r.place a) (r.socket p) (r.socket q) n := by
  refine ⟨place_works _ _ h.checked,⟨?_,?_⟩,?_,?_,h.clock⟩
  · intro z hz
    exact h.fixed _ ((place_dormant _ _ _).mp hz)
  · intro k hk z hz
    simp only [Link.active,Rigid.place,←mount_append] at hz
    simp only [Rigid.mount,draw_pose,run_shift,run_orient] at hz
    exact h.enclosed.active _ hk (r.pull z) hz
  · simp only [Rigid.place,h.start,socket_at]
  · simp only [Rigid.place,h.stop,socket_at]

/-- On a clock edge a wire can be matched directly to a Device socket. -/
theorem show_socket (x : Point) (f : Frame) (b : Bool) (i : Int) :
    onBit b ((Jack.mk x f false).showAt i) = (pulse x f b).atTime i := by
  cases b <;> simp [onBit,Jack.showAt,pulse,Socket.atTime,pose]

end CA.Wire
