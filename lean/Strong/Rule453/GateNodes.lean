import GateClocked

/-! Timed activation and wire handoff for the 453 graph of ../layout.py.
Time starts at virtual slot −16. Each station owns a 256-step interval
centred on its nominal entry at every event. Input and output packets
belong to the adjoining routes outside that interval. -/
namespace CA.Gate.Node
open Assembly

set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

inductive Kind where
  | veto
  | fork

private theorem switch_inputs (a b : Bool) (k : Nat) :
    draw (stage (specVeto453.idle k)
      (pulse (-10,6) .Y a,pulse (-12,-12) .eye b) (-(k:Int))) =
      specVeto453.atIn b a k := by
  change draw (stage _ _ _) = draw (stage _ (pulse (-12,-12) .eye b,pulse (-10,6) .Y a) _)
  funext x y
  simp [stage,draw,Bool.or_comm]

/-- Physical 453 VETO labels its positive input first. At the
controller boundary A is the inhibitor and B is the positive input. -/
def logicalVeto : Device where
  toPlan := { specVeto453 with
    inputs := fun a b => (pulse (-10,6) .Y a, pulse (-12,-12) .eye b)
    outputs := fun a b => (pulse (10,-16) .Y (b && !a),unused) }
  host := by decide
  positive := by decide
  even := by decide
  enter := fun a b d => (congrArg (run 453 2) (switch_inputs a b (d+1))).trans
      ((devVeto453.enter b a d).trans (switch_inputs a b d).symm)
  leave := fun a b d => devVeto453.leave b a d
  active := fun a b => (congrArg (run 453 48) (switch_inputs a b 0)).trans
       (devVeto453.active b a)
  narrow := by
    intro a b k hk x y far
    exact (congrFun (congrFun (congrArg (run 453 k) (switch_inputs a b 0)) x) y).trans
      (devVeto453.narrow b a k hk x y far)

def gate : Kind → Device
  | .veto => logicalVeto
  | .fork => devFork453

theorem host (c : Kind) : (gate c).r = 453 := by cases c <;> rfl
theorem short (c : Kind) : (gate c).len ≤ 128 := by cases c <;> decide +kernel
theorem center (c : Kind) : dist (gate c).center.1 (gate c).center.2 ≤ 40 := by
  cases c <;> decide +kernel

def tail (c : Kind) := 128-(gate c).len
theorem full (c : Kind) : 128+(gate c).len+tail c = 256 := by
  have := short c
  unfold tail
  omega

theorem quiet (c : Kind) (i j : Nat) (h : i%2 ≠ j%2) :
    run 453 2 (draw ((gate c).idle i)) = draw ((gate c).idle j) := by
  cases c
  · exact idle_step specVeto453 veto453Phase vetoIdle453 _ _ h
  · exact idle_step specFork453 fork453Phase forkIdle453 _ _ h

def Q : Nat := 2^176
def S : Nat := 2^132

/-- Place station 1 here to sample its incoming halt packet at the origin. -/
def observeOrigin : Point := (106,-101)

structure Station where
  c : Kind
  p : Point
  offset : Nat
  a : Nat → Bool
  b : Nat → Bool

namespace Station
variable (n : Station)

def count (t : Nat) := t+Q+112-n.offset
def phase (t : Nat) := n.count t % Q
def epoch (t : Nat) := n.count t / Q - 1

def window (q : Nat) : Movie 453 256 :=
  Movie.gate (gate n.c) (n.a q) (n.b q) 128 (tail n.c) n.p .eye
    (host n.c) (full n.c)

def body (j : Nat) : Scene := draw (pose n.p .eye ((gate n.c).idle j))

def pins (p : Pins) (k : Int) : Scene :=
  join (draw (pose n.p .eye (p.1.atTime k))) (draw (pose n.p .eye (p.2.atTime k)))

def entry (q : Nat) :=
  n.pins ((gate n.c).inputs (n.a q) (n.b q)) (-128)

def exitPins (q : Nat) :=
  n.pins ((gate n.c).outputs (n.a q) (n.b q)) (tail n.c)

def inAt (t : Nat) := if n.phase t = 0 then n.entry (n.epoch t) else empty

def outAt (t : Nat) := if n.phase t = 256 then n.exitPins (n.epoch t) else empty

def core (t : Nat) :=
  if 0 < n.phase t ∧ n.phase t < 256 then (n.window (n.epoch t)).frame (n.phase t)
  else n.body (n.phase t)

def startAt (t : Nat) := join (n.core t) (n.inAt t)

def endAt (t : Nat) := join (n.core t) (n.outAt t)

theorem expand (s : Sites) (p : Pins) (k : Int) :
    draw (pose n.p .eye (stage s p k)) =
      join (draw (pose n.p .eye s)) (n.pins p k) := by
  funext x y
  simp only [pins,join,draw_pose,shift,orient,Frame.inv,Frame.act]
  simp [draw,stage]

theorem entry_eq (q : Nat) :
    (n.window q).first = join (n.body 0) (n.entry q) := by
  exact n.expand ((gate n.c).idle 128) ((gate n.c).inputs (n.a q) (n.b q)) (-128)

theorem exit_eq (q : Nat) :
    (n.window q).last = join (n.body 256) (n.exitPins q) := by
  have parity : tail n.c % 2 = 0 := by
    have := (gate n.c).even
    unfold tail
    omega
  have eq : (gate n.c).idle (tail n.c) = (gate n.c).idle 256 := by
    simp [Plan.idle,parity]
  simp only [window,Movie.gate,Plan.outSites]
  rw [eq]
  exact n.expand _ _ _

theorem left (t : Nat) :
    n.startAt t = if n.phase t < 256 then (n.window (n.epoch t)).frame (n.phase t)
                  else n.body (n.phase t) := by
  unfold startAt core inAt
  by_cases z : n.phase t = 0
  · simp [z,entry_eq]
  by_cases h : n.phase t < 256
  · funext x y
    simp [z,h,show 0 < n.phase t by omega,join,empty]
  · funext x y
    simp [z,h,join,empty]

theorem right (t : Nat) :
    n.endAt t = if 0 < n.phase t ∧ n.phase t ≤ 256
                then (n.window (n.epoch t)).frame (n.phase t) else n.body (n.phase t) := by
  unfold endAt core outAt
  by_cases z : n.phase t = 256
  · simp [z,exit_eq]
  have h : n.phase t ≤ 256 ↔ n.phase t < 256 := by omega
  funext x y
  simp [z,h,join,empty]

theorem consecutive (t : Nat) (h : n.offset < Q) :
    (n.phase (t+1) = n.phase t+1 ∧ n.epoch (t+1) = n.epoch t)
    ∨ (n.phase t+1 = Q ∧ n.phase (t+1) = 0) := by
  have h' : n.count (t+1) = n.count t + 1 := by unfold count; omega
  simp only [phase,epoch,h',Q]
  omega

private theorem chooseLeft {α : Type} {p : Prop} [Decidable p] {a b : α}
    (h : p) : (if p then a else b) = a := by simp [h]

private theorem chooseRight {α : Type} {p : Prop} [Decidable p] {a b : α}
    (h : ¬ p) : (if p then a else b) = b := by simp [h]

theorem step (t : Nat) (h : n.offset < Q) :
    run 453 2 (n.startAt t) = n.endAt (t+1) := by
  rw [n.left,n.right]
  rcases n.consecutive t h with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h1,h2]
    by_cases k : n.phase t < 256
    · rw [chooseLeft k,chooseLeft (by omega)]
      exact Movie.advance _ _
    · rw [chooseRight k,chooseRight (by omega)]
      exact transport _ _ (quiet n.c _ _ (by omega))
  · unfold Q at h1
    rw [h2,chooseRight (by omega),chooseRight (by omega)]
    exact transport _ _ (quiet n.c _ _ (by omega))

end Station
end CA.Gate.Node

namespace CA.Gate.Node
open Assembly

set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

def small (s : Sites) : Prop := ∀ z ∈ s, dist z.1 z.2 ≤ 88

instance (s : Sites) : Decidable (small s) := by unfold small; infer_instance

theorem idle_limit (c : Kind) (i : Nat) : small ((gate c).idle i) := by
  unfold Plan.idle
  split <;> cases c <;> decide +kernel

def near (p : Pins) := small (p.1.atTime 0) ∧ small (p.2.atTime 0)
instance (p : Pins) : Decidable (near p) := by unfold near; infer_instance

theorem port_limits (c : Kind) (a b : Bool) :
    near ((gate c).inputs a b) ∧ near ((gate c).outputs a b) := by
  cases c <;> cases a <;> cases b <;> decide +kernel

theorem at_distance (s : Socket) (h : small (s.atTime 0)) (d : Int)
    (z : Point) (hz : z ∈ s.atTime d) : dist z.1 z.2 ≤ 88 + 2*d.natAbs := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  simp only [Socket.atTime,along_zero] at h
  have h0 := h _ (List.mem_map_of_mem (f:=fun v : Point =>
    (s.p.1+(s.m.act v.1 v.2).1,s.p.2+(s.m.act v.1 v.2).2)) hu)
  simp only [dist] at h0
  cases hm : s.m <;> simp only [dist,hm,alongLine,Frame.act] at h0 ⊢ <;> omega

theorem stage_limit (c : Kind) (i : Nat) (p : Pins) (h : near p) (d : Int)
    (hd : d.natAbs ≤ 128) (z : Point) (hz : z ∈ stage ((gate c).idle i) p d) :
    dist z.1 z.2 ≤ 344 := by
  simp only [stage,List.mem_append] at hz
  rcases hz with (hz|hz)|hz
  · have := idle_limit c i _ hz
    omega
  · have := at_distance p.1 h.1 d z hz
    omega
  · have := at_distance p.2 h.2 d z hz
    omega

theorem around (p : Point) (x y : Int) (k : Nat)
    (h : dist (x-p.1) (y-p.2) ≤ k) : Close k p (x,y) := by
  simp only [dist,Close] at *
  omega

namespace Station
variable (n : Station)

theorem body_small (j : Nat) (x y : Int) (h : n.body j x y = true) :
    Close 88 n.p (x,y) := by
  simp only [body, draw_pose, shift, orient, Frame.inv, Frame.act] at h
  exact around _ _ _ 88 (idle_limit n.c j (x-n.p.1,y-n.p.2) (of_decide_eq_true h))

theorem interaction (q j : Nat) (hj : j ≤ (gate n.c).len) (x y : Int)
    (h : (n.window q).frame (128+j) x y = true) :
    Close 88 n.p (x,y) := by
  have before : (n.window q).frame 128 =
      draw (pose n.p .eye ((gate n.c).inSites (n.a q) (n.b q) 0)) :=
    Movie.gate_before _ _ _ _ _ _ _ _ _ _ _ rfl
  have split : (n.window q).frame (128+j) =
      run 453 (2*j) ((n.window q).frame 128) := by
    unfold Movie.frame run
    rw [Nat.mul_add,iter_add]
  rw [split,before,draw_pose,run_shift] at h
  change run 453 (2*j) (draw ((gate n.c).inSites (n.a q) (n.b q) 0))
    (x-n.p.1) (y-n.p.2) = true at h
  apply around _ _ _ 88
  by_cases outside : 88 < dist (x-n.p.1) (y-n.p.2)
  · have v := (gate n.c).narrow (n.a q) (n.b q)
    unfold Localized at v
    rw [host] at v
    have small := center n.c
    have s := v (2*j) (by omega) (x-n.p.1) (y-n.p.2) (by
      unfold dist at outside small ⊢
      omega)
    rw [h,decide_eq_false (by omega)] at s
    contradiction
  · omega

theorem bound_window (q k : Nat) (hk : k ≤ 256) (x y : Int)
    (h : (n.window q).frame k x y = true) :
    Close 344 n.p (x,y) := by
  have hp := port_limits n.c (n.a q) (n.b q)
  by_cases early : k ≤ 128
  · have before : (n.window q).frame k =
        draw (pose n.p .eye ((gate n.c).inSites (n.a q) (n.b q) (128-k))) :=
      Movie.gate_before _ _ _ _ _ _ _ _ _ _ _ (by omega)
    rw [before,draw_pose] at h
    exact around _ _ _ 344 (stage_limit n.c (128-k) _ hp.1 (-((128-k:Nat):Int))
      (by omega) (x-n.p.1,y-n.p.2) (of_decide_eq_true h))
  by_cases late : 128 + (gate n.c).len ≤ k
  · let j := k-(128+(gate n.c).len)
    have after : (n.window q).frame (128+(gate n.c).len+j) =
        draw (pose n.p .eye ((gate n.c).outSites (n.a q) (n.b q) j)) :=
      Movie.gate_after _ _ _ _ _ _ _ _ _ _
    rw [show 128+(gate n.c).len+j = k by unfold j; omega] at after
    rw [after,draw_pose] at h
    exact around _ _ _ 344 (stage_limit n.c j _ hp.2 j
      (by unfold j; omega) (x-n.p.1,y-n.p.2) (of_decide_eq_true h))
  · have m := n.interaction q (k-128) (by omega) x y (by
      rw [show 128 + (k-128) = k by omega]
      exact h)
    simp only [Close] at *
    omega

theorem bound (t : Nat) (x y : Int) (h : n.startAt t x y = true) :
    Close 344 n.p (x,y) := by
  rw [n.left] at h
  split at h
  · exact n.bound_window _ _ (by omega) _ _ h
  · have := n.body_small _ _ _ h
    simp only [Close] at *
    omega

theorem finite (t : Nat) : Bounded (n.startAt t) := by
  refine ⟨344 + dist n.p.1 n.p.2,?_⟩
  intro x y far
  cases ht : n.startAt t x y with
  | false => rfl
  | true =>
    have := n.bound _ _ _ ht
    simp only [Close,dist] at *
    omega

def movie (t : Nat) (h : n.offset < Q) : Movie 453 1 where
  first := n.startAt t
  last := n.endAt (t+1)
  finite := n.finite _
  transition := n.step _ h

#print axioms step
#print axioms bound
#print axioms movie
end Station
end CA.Gate.Node
