import GateArms
import GateAssembly
import HTrain

/-! An isolated timed interaction has a common exterior API. All times
on this API count pairs of physical ticks. At the nominal cuts, the
external rays have offset zero, even on the compact 461 fork. -/
namespace CA.Gate

structure Socket where
  p : Point
  m : Frame
  z : Sites

def Socket.atTime (a : Socket) (k : Int) : Sites :=
  pose (alongLine a.p a.m k) a.m a.z

def Socket.valid (a : Socket) := a.z = [] ∨ a.z = H ∨ a.z = J
instance (a : Socket) : Decidable a.valid := by unfold Socket.valid; infer_instance

def unused : Socket := ⟨(0,0),.eye,[]⟩
def pulse (p : Point) (m : Frame) (b : Bool) : Socket := ⟨p,m,onBit b H⟩
def extended (p : Point) (m : Frame) (b : Bool) : Socket := ⟨p,m,onBit b J⟩

abbrev Pins := Socket × Socket

structure Plan where
  r : Nat
  len : Nat
  center : Point
  rest : Sites
  alt : Sites
  inputs : Bool → Bool → Pins
  outputs : Bool → Bool → Pins

def Plan.idle (g : Plan) (k : Nat) := if k%2=0 then g.rest else g.alt

def stage (idle : Sites) (ports : Pins) (t : Int) :=
  idle ++ ports.1.atTime t ++ ports.2.atTime t

def Plan.inSites (g : Plan) (a b : Bool) (k : Nat) :=
  stage (g.idle k) (g.inputs a b) (-(k:Int))
def Plan.outSites (g : Plan) (a b : Bool) (k : Nat) :=
  stage (g.idle k) (g.outputs a b) k
def Plan.atIn (g : Plan) (a b : Bool) (k : Nat) := draw (g.inSites a b k)
def Plan.atOut (g : Plan) (a b : Bool) (k : Nat) := draw (g.outSites a b k)

structure Device extends Plan where
  host : r ∈ [453,461]
  positive : 0 < len
  even : len % 2 = 0
  enter : ∀ a b d, run r 2 (toPlan.atIn a b (d+1)) = toPlan.atIn a b d
  leave : ∀ a b d, run r 2 (toPlan.atOut a b d) = toPlan.atOut a b (d+1)
  active : ∀ a b, run r (2*len) (toPlan.atIn a b 0) = toPlan.atOut a b 0
  narrow : ∀ a b, Localized r (2*len) center (toPlan.inSites a b 0)

theorem Device.approach (g : Device) (a b : Bool) (k d : Nat) :
    run g.r (2*k) (g.atIn a b (k+d)) = g.atIn a b d := by
  induction k with
  | zero => simp [run,iter]
  | succ k ih =>
    rw [Nat.succ_add,Nat.mul_succ,Nat.add_comm (2*k)]
    unfold run
    rw [iter_add]
    exact (congrArg (run g.r (2*k)) (g.enter a b (k+d))).trans ih

theorem Device.depart (g : Device) (a b : Bool) (k d : Nat) :
    run g.r (2*k) (g.atOut a b d) = g.atOut a b (d+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    unfold run
    rw [iter_add]
    exact (congrArg (run g.r 2) ih).trans (g.leave a b (d+k))

theorem Device.traverse (g : Device) (a b : Bool) (k d : Nat) :
    run g.r (2*(k+g.len+d)) (g.atIn a b k) = g.atOut a b d := by
  rw [Nat.mul_add,Nat.mul_add]
  unfold run
  rw [iter_add,iter_add]
  have i := g.approach a b k 0
  rw [Nat.add_zero] at i
  have o := g.depart a b d 0
  rw [Nat.zero_add] at o
  unfold run at i o
  rw [i]
  exact (congrArg (run g.r (2*d)) (g.active a b)).trans o

#print axioms Device.traverse
end CA.Gate
