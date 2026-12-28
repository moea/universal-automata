import GateLogic
/-! Rigid motion of any proved gate identity, and ballistic free wires. -/
namespace CA.Gate

def Frame.inv : Frame → Frame
  | .cw => .ccw
  | .ccw => .cw
  | m => m

def orient (m : Frame) (q : Scene) : Scene := fun x y =>
  let v := m.inv.act x y
  q v.1 v.2

private theorem reindex (m : Frame) (p z w : Point) :
    ((p.1 + (m.act z.1 z.2).1,p.2 + (m.act z.1 z.2).2) = w) ↔
      z = m.inv.act (w.1-p.1) (w.2-p.2) := by
  rcases p with ⟨a,b⟩
  rcases z with ⟨c,d⟩
  rcases w with ⟨e,f⟩
  cases m <;> simp [Frame.inv,Frame.act] <;> omega

theorem draw_pose (p : Point) (m : Frame) (s : Sites) :
    draw (pose p m s) = shift p.1 p.2 (orient m (draw s)) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [draw,shift,orient,pose,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨z,hz,e⟩
    have h := (reindex m p z (x,y)).mp e
    rw [h] at hz
    exact hz
  · intro h
    exact ⟨_,h,(reindex _ _ _ _).mpr rfl⟩

private theorem permute : ∀ u r d l : Bool,
    cls l d r u = cls u r d l ∧ cls r d l u = cls u r d l ∧
    cls l u r d = cls u r d l ∧ cls u l d r = cls u r d l ∧
    cls d r u l = cls u r d l ∧ cls d l u r = cls u r d l ∧
    cls r u l d = cls u r d l := by decide

theorem oriented (r : Nat) (m : Frame) (q : Scene) :
    (Rule.ofNat r).ca.step (orient m q) = orient m ((Rule.ofNat r).ca.step q) := by
  funext x y
  let p := m.inv.act x y
  have h := permute (q p.1 (p.2-1)) (q (p.1+1) p.2) (q p.1 (p.2+1)) (q (p.1-1) p.2)
  have f (a : Int) : -(a-1) = -a+1 := by omega
  have g (a : Int) : -(a+1) = -a-1 := by omega
  unfold p at h
  cases m <;> simp only [orient,Frame.inv,Frame.act,Rule.step_eq,Rule.next,f,g] at h ⊢
  all_goals try rfl
  all_goals rcases h with ⟨h1,h2,h3,h4,h5,h6,h7⟩
  · rw [h1] <;> rfl
  · rw [h2]
  · rw [h3]
  · rw [h4]
  · rw [h5]
  · rw [h6]
  · rw [h7]

theorem run_orient (r t : Nat) (m : Frame) (q : Scene) :
    run r t (orient m q) = orient m (run r t q) := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    unfold run
    rw [iter,iter,oriented]
    exact ih _

theorem transport {r t : Nat} {s z : Sites} (p : Point) (m : Frame)
    (h : run r t (draw s) = draw z) :
    run r t (draw (pose p m s)) = draw (pose p m z) := by
  rw [draw_pose,run_shift,run_orient,h,draw_pose]

def fly (p : Point) (m : Frame) (t : Nat) : Point :=
  (p.1 + (m.act t t).1, p.2 + (m.act t t).2)

theorem flight (r : Nat) (hr : r ∈ [453,461]) (p : Point) (m : Frame)
    (s : Sites) (hs : s = H ∨ s = J) (t : Nat) :
    run r (2*t) (draw (pose p m s)) = draw (pose (fly p m t) m s) := by
  have launch : run r 2 (draw (pose (0,0) m s)) =
      draw (pose (m.act 1 1) m s) := by
    rcases hs with rfl|rfl
    · exact freeH r hr m
    · exact freeJ r hr m
  have fromOrigin (a : Point) :
      draw (pose a m s) = shift a.1 a.2 (draw (pose (0,0) m s)) := by
    rw [draw_pose,draw_pose]
    funext x y
    simp [shift]
  induction t with
  | zero =>
    have e : fly p m 0 = p := by cases m <;> simp [fly,Frame.act]
    rw [e]; rfl
  | succ t ih =>
    rw [Nat.mul_succ,show run r (2*t+2) (draw (pose p m s)) =
        run r 2 (run r (2*t) (draw (pose p m s))) from iter_add _ _ _ _,ih,
      fromOrigin,run_shift,launch,draw_pose,draw_pose]
    funext x y
    simp only [shift,fly]
    congr 1 <;> cases m <;> simp [Frame.act] <;> omega

#print axioms transport
#print axioms flight
end CA.Gate
