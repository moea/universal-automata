import HChip
/-! Rotation, reflection and translation of physical stage trajectories. -/
namespace CA.Wire
open Gate
set_option maxHeartbeats 1500000

def comp (m n : Frame) : Frame :=
  let v := n.act 1 2
  match m.act v.1 v.2 with
  | (1,2) => .eye
  | (2,1) => .swap
  | (2,-1) => .ccw
  | (-2,1) => .cw
  | (-1,2) => .X
  | (1,-2) => .Y
  | (-1,-2) => .half
  | _ => .anti

theorem comp_act (m n : Frame) (x y : Int) :
    (comp m n).act x y = m.act (n.act x y).1 (n.act x y).2 := by
  cases m <;> cases n <;> simp [comp,Frame.act]

structure Rigid where
  origin : Point
  m : Frame

def Rigid.atPoint (r : Rigid) (p : Point) : Point :=
  (r.origin.1+(r.m.act p.1 p.2).1,r.origin.2+(r.m.act p.1 p.2).2)

def Rigid.pull (r : Rigid) (p : Point) :=
  r.m.inv.act (p.1-r.origin.1) (p.2-r.origin.2)

def Rigid.mount (r : Rigid) (s : Sites) := pose r.origin r.m s

def Rigid.socket (r : Rigid) (a : Jack) : Jack := ⟨r.atPoint a.p,comp r.m a.m,a.long⟩

theorem pull_close (r : Rigid) (p q : Point) (d : Int) :
    Close d (r.pull p) (r.pull q) ↔ Close d p q := by
  unfold Rigid.pull
  cases r.m <;> simp only [Close,Frame.inv,Frame.act] <;> omega

theorem pull_at (r : Rigid) (p : Point) : r.pull (r.atPoint p) = p := by
  unfold Rigid.pull Rigid.atPoint
  rcases p with ⟨u,v⟩; cases r.m <;> simp [Frame.inv,Frame.act] <;> omega

theorem socket_at (r : Rigid) (a : Jack) (d : Int) :
    (r.socket a).showAt d = r.mount (a.showAt d) := by
  unfold Rigid.socket Jack.showAt Rigid.mount
  simp only [pose,List.map_map,alongLine,Rigid.atPoint,comp_act]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply]
  cases r.m <;> simp [Frame.act] <;> omega

theorem pull_draw (r : Rigid) (s : Sites) (p : Point) :
    draw (r.mount s) p.1 p.2 = draw s (r.pull p).1 (r.pull p).2 := by
  rw [Rigid.mount,draw_pose]
  rfl

theorem pull_mem (r : Rigid) (s : Sites) (p : Point) :
    p ∈ r.mount s ↔ r.pull p ∈ s := by
  have h := pull_draw r s p
  simpa [draw] using h

def Rigid.place (r : Rigid) (a : Link) : Link :=
  ⟨r.mount a.source,r.mount a.target,a.duration,fun i => r.mount (a.idle i),
    fun p => a.fixed (r.pull p),fun i p => a.moving i (r.pull p)⟩

theorem mount_append (r : Rigid) (s t : Sites) :
    r.mount (s++t) = r.mount s ++ r.mount t := List.map_append

theorem place_works (r : Rigid) (a : Link) (h : Works a) : Works (r.place a) := by
  constructor
  · intro i
    exact transport _ _ (h.resting i)
  · intro i
    exact congrArg r.mount (h.period i)
  · simp only [Link.active,Rigid.place,←mount_append]
    exact transport _ _ h.transfer

theorem place_dormant (r : Rigid) (a : Link) (p : Point) :
    Dormant (r.place a) p ↔ Dormant a (r.pull p) := by
  simp only [Dormant,Link.quiet,Rigid.place,pull_draw]

theorem place_busy (r : Rigid) (a : Link) (p : Point) :
    Busy (r.place a) p ↔ Busy a (r.pull p) := by
  simp only [Busy,Link.active,Rigid.place,←mount_append]
  simp only [Rigid.mount,
    draw_pose,run_shift,run_orient]
  rfl

def Rigid.box (r : Rigid) (a : Box) : Box :=
  ⟨r.socket a.entry,r.socket a.exit,r.atPoint a.center,a.len,r.mount a.rest,r.mount a.alt⟩

theorem place_eq (r : Rigid) (a : Box) :
    (r.box a).wire = r.place a.wire := by
  simp only [Box.wire,Rigid.box,Rigid.place,socket_at]
  have b : Close 48 (r.atPoint a.center) = fun p => Close 48 a.center (r.pull p) := by
    funext p
    apply propext
    rw [←pull_close r (r.atPoint a.center) p,pull_at]
  rw [b]
  congr 1
  funext i
  split <;> rfl

theorem place_checked (r : Rigid) (a : Box) (h : Checked a) : Checked (r.box a) := by
  constructor
  · rw [place_eq]; exact place_works _ _ h.works
  · intro p hp
    rw [place_eq,place_dormant] at hp
    rw [←pull_close r]
    change Close 48 (r.pull (r.atPoint a.center)) _
    rw [pull_at]
    exact h.quiet _ hp
  · intro p hp
    rw [place_eq,place_busy] at hp
    rw [←pull_close r]
    change Close 48 (r.pull (r.atPoint a.center)) _
    rw [pull_at]
    exact h.active _ hp
  · intro i hi p hp q hq hc
    rw [place_eq,place_dormant] at hq
    change p ∈ (r.socket a.entry).showAt i at hp
    rw [socket_at,pull_mem] at hp
    exact h.before i hi _ hp _ hq ((pull_close _ _ _ _).mpr hc)
  · intro i hi p hp q hq hc
    rw [place_eq,place_dormant] at hq
    change p ∈ (r.socket a.exit).showAt i at hp
    rw [socket_at,pull_mem] at hp
    exact h.after i hi _ hp _ hq ((pull_close _ _ _ _).mpr hc)

end CA.Wire
