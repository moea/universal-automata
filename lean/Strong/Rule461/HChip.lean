import HWire
import HLanes
import GateArms
import GateLocal
/-! Moving and placing certified wire components.
A jack encodes a physical anchor, a signed frame and one of the two pulses. -/
namespace CA.Wire
open Gate Gate.Assembly
set_option maxHeartbeats 1500000

structure Jack where
  p : Point
  m : Frame
  long : Bool
  deriving DecidableEq

def Jack.showAt (a : Jack) (i : Int) : Sites :=
  pose (alongLine a.p a.m i) a.m (if a.long then J else H)

def Jack.next (a : Jack) (i : Int) : Jack := ⟨alongLine a.p a.m i,a.m,a.long⟩

theorem at_next (a : Jack) (i j : Int) :
    (a.next i).showAt j = a.showAt (i+j) := by
  unfold Jack.next Jack.showAt
  rw [along_add]

def ray (a : Jack) (n : Nat) : Link :=
  ⟨a.showAt 0,(a.next n).showAt 0,n,fun _ => [],fun _ => False,
    fun i p => 0 ≤ i ∧ i ≤ n ∧ Close 11 (alongLine a.p a.m i) p⟩

theorem ray_run (a : Jack) (n k : Nat) :
    (ray a n).active k = draw (a.showAt k) := by
  simp only [Link.active,ray,List.nil_append,Jack.showAt,along_zero]
  rw [flight _ (by decide) _ _ _ (by split <;> simp),as_move]

theorem ray_works (a : Jack) (n : Nat) : Works (ray a n) := by
  constructor
  · intro t
    funext x y
    exact blank2 461 (by decide) x y
  · exact fun _ => rfl
  · rw [ray_run]
    simp [ray,at_next]

theorem ray_sleep {a : Jack} {n : Nat} {p : Point} (h : Dormant (ray a n) p) : False := by
  obtain ⟨_,h⟩ := h
  exact Bool.false_ne_true h

theorem ray_travel {a : Jack} {n : Nat} {p : Point} (h : Busy (ray a n) p) :
    ∃ k : Nat, k ≤ n ∧ p ∈ a.showAt k := by
  obtain ⟨k,hk,h⟩ := h
  rw [ray_run] at h
  exact ⟨k,hk,of_decide_eq_true h⟩

theorem ray_bound (a : Jack) (d : Int) (p : Point) (h : p ∈ a.showAt d) :
    Close 11 (alongLine a.p a.m d) p := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  have hd := support _ (by split <;> simp) a.m z hz
  unfold bound at hd
  split at hd <;> simp only [Close] <;> omega

structure Box where
  entry : Jack
  exit : Jack
  center : Point
  len : Nat
  rest : Sites
  alt : Sites

def Box.wire (a : Box) : Link :=
  ⟨a.entry.showAt 0,a.exit.showAt 0,a.len,fun i => if i%2=0 then a.rest else a.alt,
    Close 48 a.center,fun _ _ => False⟩

structure Checked (a : Box) : Prop where
  works : Works a.wire
  quiet : ∀ p, Dormant a.wire p → Close 48 a.center p
  active : ∀ p, Busy a.wire p → Close 48 a.center p
  before : ∀ d : Int, d ≤ 0 → Far (fun p => p ∈ a.entry.showAt d) (Dormant a.wire)
  after : ∀ d : Int, 0 ≤ d → Far (fun p => p ∈ a.exit.showAt d) (Dormant a.wire)

theorem dormant_iff (a : Box) (p : Point) :
    Dormant a.wire p ↔ p ∈ a.rest ∨ p ∈ a.alt := by
  constructor
  · rintro ⟨t,h⟩
    simp only [Link.quiet,Box.wire,draw] at h
    split at h
    · exact .inl (of_decide_eq_true h)
    · exact .inr (of_decide_eq_true h)
  · rintro (h|h)
    · exact ⟨0,decide_eq_true h⟩
    · exact ⟨1,decide_eq_true h⟩

theorem box_works (a : Box) (even : a.len % 2 = 0)
    (first : run 461 2 (draw a.rest) = draw a.alt)
    (back : run 461 4 (draw a.rest) = draw a.rest)
    (pass : run 461 (2*a.len) (draw (a.rest ++ a.entry.showAt 0)) =
        draw (a.rest ++ a.exit.showAt 0)) : Works a.wire := by
  constructor
  · intro t
    simp only [Link.quiet,Box.wire]
    by_cases h : t%2 = 0
    · simpa [h,show (t+1)%2≠0 by omega] using first
    · simp only [h,ite_false,show (t+1)%2=0 by omega,ite_true]
      rw [←first]
      exact back
  · intro t
    simp only [Box.wire,show (t+2)%2=t%2 by omega]
  · simpa [Link.active,Box.wire,show (a.len:Int)%2=0 by omega] using pass

theorem localized_close (p : Point) (s : Sites) (k n : Nat) (hk : k ≤ n)
    (h : Localized 461 (2*n) p s) (q : Point) (g : run 461 (2*k) (draw s) q.1 q.2 = true) :
    Close 48 p q := by
  have d : dist (q.1-p.1) (q.2-p.2) ≤ 48 := by
    apply Nat.le_of_not_gt
    intro bad
    have h' := h (2*k) (by omega) q.1 q.2 (by omega)
    rw [g,decide_eq_false (by omega)] at h'
    contradiction
  simp only [Close]
  unfold dist at d
  omega

/-- Projection tests for the two unbounded incident rays. -/
def projects (a : Box) : Bool :=
  (a.rest ++ a.alt).all (fun q =>
    (a.entry.showAt 0).all (fun p => decide (forward a.entry.m p+4 < forward a.entry.m q)) &&
    (a.exit.showAt 0).all (fun p => decide (forward a.exit.m q+4 < forward a.exit.m p)))

theorem jack_proj (a : Jack) (d : Int) (p : Point) (h : p ∈ a.showAt d) :
    ∃ z ∈ a.showAt 0, forward a.m p = forward a.m z + 2*d := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  refine ⟨_,List.mem_map.mpr ⟨s,hs,rfl⟩,?_⟩
  cases a.m <;> simp only [forward,Frame.inv,Frame.act,alongLine] <;> omega

theorem box_checked (a : Box) (even : a.len % 2 = 0) (pos : 0 < a.len)
    (first : run 461 2 (draw a.rest) = draw a.alt)
    (back : run 461 4 (draw a.rest) = draw a.rest)
    (pass : run 461 (2*a.len) (draw (a.rest ++ a.entry.showAt 0)) =
        draw (a.rest ++ a.exit.showAt 0))
    (off : Localized 461 (2*a.len) a.center a.rest)
    (on : Localized 461 (2*a.len) a.center (a.rest ++ a.entry.showAt 0))
    (pr : projects a = true) : Checked a := by
  simp only [projects,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.mem_append] at pr
  refine ⟨box_works a even first back pass,?_,?_,?_,?_⟩
  · intro p hp
    rcases (dormant_iff a p).mp hp with h|h
    · exact localized_close _ _ 0 _ (Nat.zero_le _) off p (decide_eq_true h)
    · refine localized_close _ _ 1 _ pos off p ?_
      rw [show 2*1=2 by decide,first]
      exact decide_eq_true h
  · rintro p ⟨k,hk,h⟩
    exact localized_close _ _ k _ hk on p h
  · intro d hd p hp q hq hc
    obtain ⟨z,hz,e⟩ := jack_proj _ _ _ hp
    have := (pr q ((dormant_iff _ _).mp hq)).1 _ hz
    have g := close_frame a.entry.m p q hc
    omega
  · intro d hd p hp q hq hc
    obtain ⟨z,hz,e⟩ := jack_proj _ _ _ hp
    have := (pr q ((dormant_iff _ _).mp hq)).2 _ hz
    have g := close_frame a.exit.m p q hc
    omega

def h : Box := ⟨⟨(-10,-11),.eye,false⟩,⟨(10,-9),.Y,false⟩,(-10,-11),22,turnRest,h461Alt⟩
def u : Box := ⟨⟨(-13,-8),.eye,false⟩,⟨(-11,12),.cw,true⟩,(-13,-8),24,liftRest,u461Alt⟩
def d : Box := ⟨⟨(-14,-15),.eye,true⟩,⟨(8,-7),.Y,false⟩,(-14,-15),24,turnRest,d461Alt⟩
def adapter : Box := ⟨⟨(-24,-17),.eye,false⟩,⟨(-27,6),.X,false⟩,
  (0,0),48,adapterRest461,adapter461Alt⟩

theorem checkH : Checked h :=
  box_checked h (by decide) (by decide) h461Phase (turnRestIdle _ (by decide))
    (bendH _ (by decide) true) (bendH_local _ (by decide) false)
    (bendH_local _ (by decide) true) (by decide +kernel)

theorem checkU : Checked u :=
  box_checked u (by decide) (by decide) u461Phase (liftRestIdle _ (by decide))
    (bendU _ (by decide) true) (bendU_local _ (by decide) false)
    (bendU_local _ (by decide) true) (by decide +kernel)

theorem checkD : Checked d :=
  box_checked d (by decide) (by decide) d461Phase (turnRestIdle _ (by decide))
    (bendD _ (by decide) true) (bendD_local _ (by decide) false)
    (bendD_local _ (by decide) true) (by decide +kernel)

theorem checkAdapter : Checked adapter :=
  box_checked adapter (by decide) (by decide) adapter461Phase adapterIdle461
    (wideAdapter true) (wideAdapterLocal false) (wideAdapterLocal true) (by decide +kernel)

end CA.Wire
