import GateNodes

/-! The autonomous startup and detector at the exact offsets used by the
461 controller. The detector samples the point (-108,-111) in its own
physical frame. A present H passes through it 96 diagonal steps before
nominal entry and is absorbed. No absent input can trigger this point
at any even physical tick. -/
namespace CA.Gate.Node.Station
open Assembly

set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

variable (n : Station)

theorem time (t q j : Nat) (hj : j < Q)
    (eq : t + 112 = Q*q + n.offset + j) : n.phase t = j ∧ n.epoch t = q := by
  simp only [phase,epoch,count,Q] at *
  omega

/-- A controller event occurs at virtual time offset + qQ. The phase j
counts from 128 steps before that instant. This converse eliminates the
possible phantom activation of epoch 0 before the first actual window. -/
theorem identify (t : Nat) (ho : n.offset + 256 < Q) (hj : n.phase t ≤ 256) :
    t+112 = Q*(n.epoch t) + n.offset + n.phase t := by
  simp only [phase,epoch,count,Q] at *
  omega

theorem rest_start (lo : 256 ≤ n.offset) (hi : n.offset + 256 < Q)
    (he : n.offset%2 = 0) :
    n.startAt 0 = draw (pose n.p .eye (gate n.c).rest) := by
  have idle : ¬ n.phase 0 < 256 := by
    simp only [phase,count,Q] at *
    omega
  have parity : n.phase 0 % 2 = 0 := by
    simp only [phase,count,Q] at *
    omega
  rw [n.left]
  simp [idle,body,Plan.idle,parity]

theorem preload (when0 : n.offset = 0) :
    n.startAt 0 =
      draw (pose n.p .eye ((gate n.c).inSites (n.a 0) (n.b 0) 16)) := by
  obtain ⟨p,q⟩ := n.time 0 0 112 (by decide) (by omega)
  rw [n.left,p,q]
  simp only [show 112 < 256 by decide,ite_true]
  exact Movie.gate_before _ _ _ _ _ _ _ _ _ _ _ rfl

/-- The loaded clock generator has one H packet already in flight at
virtual t=-16. No other part needs to emit it. -/
theorem clock_start (hc : n.c = .fork) (when0 : n.offset = 0) (h : n.a 0 = true) :
    n.startAt 0 = draw (pose n.p .eye (forkRest461 ++ pose (-26,-19) .eye H)) := by
  rw [n.preload when0,hc,h]
  rfl

theorem clock_out (hc : n.c = .fork) (q : Nat) :
    n.exitPins q = n.pins (pulse (-13,-8) .X (n.a q),
      pulse (-10,11) .swap (n.a q)) 108 := by
  unfold exitPins
  rw [hc]
  rfl

theorem veto_out (hc : n.c = .veto) (q : Nat) :
    n.exitPins q = n.pins (pulse (11,-17) .ccw (n.b q && !(n.a q)), unused) 104 := by
  unfold exitPins
  rw [hc]
  rfl

theorem no_input (q : Nat) (ha : n.a q = false) (hb : n.b q = false) (j : Nat) :
    (n.window q).frame j = n.body j := by
  induction j with
  | zero =>
    rw [Movie.initial,entry_eq]
    have silence : n.entry q = empty := by
      unfold entry
      rw [ha,hb]
      cases n.c <;> rfl
    rw [silence]
    funext x y
    simp [join,empty]
  | succ j ih =>
    rw [←Movie.advance,ih]
    exact transport _ _ (quiet n.c _ _ (by omega))

def sample : Point := (n.p.1-108,n.p.2-111)

theorem body_off (j : Nat) :
    n.body j n.sample.1 n.sample.2 = false := by
  cases h : n.body j n.sample.1 n.sample.2 with
  | false => rfl
  | true =>
    have := n.body_small _ _ _ h
    simp only [Close,sample] at this
    omega

theorem sample_at (hc : n.c = .veto) (hb : ∀ q, n.b q = false) (q : Nat) :
    (n.window q).frame 32 n.sample.1 n.sample.2 = n.a q := by
  have before : (n.window q).frame 32 =
      draw (pose n.p .eye ((gate n.c).inSites (n.a q) (n.b q) 96)) :=
    Movie.gate_before _ _ _ _ _ _ _ _ _ _ _ rfl
  rw [before,draw_pose,hc,hb]
  simp only [shift,orient,sample,Frame.inv,Frame.act,
      show n.p.1-108-n.p.1 = -108 by omega,show n.p.2-111-n.p.2 = -111 by omega]
  cases n.a q <;> decide +kernel

theorem detector (hc : n.c = .veto) (hb : ∀ q, n.b q = false) (lo : 256 ≤ n.offset) :
    (∃ t, n.startAt t n.sample.1 n.sample.2 = true) ↔ (∃ q, n.a q = true) := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨n.epoch t,?_⟩
    cases ha : n.a (n.epoch t) with
    | true => rfl
    | false =>
      rw [n.left,n.no_input _ ha (hb _),ite_self,n.body_off] at h
      contradiction
  · rintro ⟨q,h⟩
    let t := Q*q+n.offset-80
    obtain ⟨p,e⟩ := n.time t q 32 (by decide) (by unfold t; omega)
    refine ⟨t,?_⟩
    rw [n.left,p,e]
    simp only [show 32 < 256 by decide,ite_true,n.sample_at hc hb,h]

theorem detector_no_out (hc : n.c = .veto) (hb : ∀ q, n.b q = false) (t : Nat) :
    n.outAt t = empty := by
  unfold outAt
  rw [n.veto_out hc,hb]
  split <;> rfl

#print axioms time
#print axioms identify
#print axioms rest_start
#print axioms clock_start
#print axioms detector
#print axioms detector_no_out
end CA.Gate.Node.Station
