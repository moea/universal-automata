import SerialFeedback

/-! A closed machine with a single physical diagonal and a finite controller.
    It uses the packet handovers of Epoch.lean. The controller and the two
    startup lanes are abstract here. No planar embedding is assumed or claimed. -/
namespace CA.SerialLine
open CA.Echo CA.Echo.Port CA.Together Stream15
open Rule54Lean Tag SourceMachine
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-- One enable wire and one data wire. Only the initial word and the initial
    width enter the loader. The clock mark at slot zero is handled by boot. -/
abbrev Train := List (Bool × Bool)
def train (m : Nat) (x : Frame) : Train :=
  (List.range (edge m 0)).map fun q => (decide (q=enable m), inputWrites m x q)

def head (l : Train) := l.getD 0 (false,false)

structure MachineState where
  memory : C
  control : Serial.Device
  loader : Train

def initial (r m : Nat) (x : Frame) : MachineState :=
  ⟨Port.boot r 176 (fun _ => true), (Serial.Device.initial (header x)).step false false,
   (train m x).tail⟩

def MachineState.write (s : MachineState) := (head s.loader).2 || s.control.issued
def encounter (r : Nat) (s : MachineState) := flight r 0 s.write s.control.query s.memory
def alarm (r : Nat) (s : MachineState) := s.control.alarm (sensor 0 (encounter r s))

/-- One full slot. Writes and probes are known before sampling the output.
    Removing the outgoing packet is the handover to the finite controller. -/
def step (r : Nat) (s : MachineState) : MachineState :=
  let a := encounter r s
  ⟨run r (2*(2^176-9)) (residual 0 a),
    s.control.step (head s.loader).1 (sensor 0 a),s.loader.tail⟩

/-- State at the input cut of slot n+1. There is no external clock or
    input stream after initialization. -/
def trajectory (r m : Nat) (x : Frame) : Nat → MachineState
  | 0 => initial r m x
  | n+1 => step r (trajectory r m x n)

def device (r m : Nat) (x : Frame) := Serial.runDevice (header x) (enable m) (reads r m x)
def expected (r m : Nat) (x : Frame) (n : Nat) : MachineState :=
  ⟨execute r 176 0 (writes m x) query n, device r m x (n+1), (train m x).drop (n+1)⟩

theorem start (r m : Nat) (x : Frame) :
    trajectory r m x 0 = expected r m x 0 := by
  have nz : 0 ≠ enable m := by have := Nat.two_pow_pos m; unfold enable; omega
  have h : device r m x 1 = (Serial.Device.initial (header x)).step false false := by
    rw [device,Serial.runDevice,Serial.runDevice,decide_eq_false nz]
    cases reads r m x 0 <;> rfl
  rw [trajectory,initial,expected,h,List.drop_add_one_eq_tail_drop, List.drop_zero]
  rfl

variable {m : Nat} {x : Frame} (big : max 114 (36*x.row.length+49)+1 ≤ 2^m)
include big

theorem supply (q : Nat) :
    head ((train m x).drop q) = (decide (q=enable m),inputWrites m x q) := by
  rw [head,List.getD_eq_getElem?_getD,List.getElem?_drop,Nat.add_zero,train,List.getElem?_map]
  rcases Nat.lt_or_ge q (edge m 0) with lt|le
  · rw [List.getElem?_range lt]; rfl
  · have h : q ≠ enable m := by
      unfold enable
      unfold edge Echo.start at le
      rw [Nat.add_zero] at le; omega
    rw [List.getElem?_eq_none (by rw [List.length_range]; exact le),loaded big q le,decide_eq_false h]
    rfl

variable (even : m%2=0) (r : Nat) (hr : r ∈ [453,461]) (pos : 0 < x.row.length)
include even hr pos

theorem pins (n : Nat) :
    (expected r m x n).write = writes m x (n+1) ∧
    (expected r m x n).control.query = query (n+1) ∧
    (expected r m x n).control.alarm (reads r m x (n+1)) = signal r m x (n+1) := by
  obtain ⟨a,b,c⟩ := Serial.compact (header x) (enable m) (reads r m x)
    (controller r m x) rfl (steps r m x) (phase big even r hr pos) (n+1)
  refine ⟨?_,a,c⟩
  simp only [MachineState.write,expected,supply big,device,b]
  exact outputs big even r hr pos (n+1)

theorem sense (n : Nat) :
    sensor 0 (encounter r (expected r m x n)) = reads r m x (n+1) := by
  have pin := pins big even r hr pos n
  rw [encounter,pin.1,pin.2.1]; rfl

theorem consistent (n : Nat) : trajectory r m x n = expected r m x n := by
  induction n with
  | zero => exact start r m x
  | succ n ih =>
    have pin := pins big even r hr pos n
    rw [trajectory,ih,step,sense big even r hr pos,encounter,pin.1,pin.2.1]
    simp only [expected,supply big]
    rw [List.drop_add_one_eq_tail_drop (i:=n+1)]
    rfl

theorem hit (n : Nat) :
    alarm r (trajectory r m x n) = signal r m x (n+1) := by
  rw [consistent big even r hr pos,alarm,sense big even r hr pos]
  exact (pins big even r hr pos n).2.2

theorem reduction : (∃ k, StopsIn advance k x) ↔ ∃ n, alarm r (trajectory r m x n) = true := by
  rw [detects big even r hr pos]
  constructor
  · rintro ⟨_|n,h⟩
    · have early : 0 < edge m 0 := by rw [power]; exact Nat.two_pow_pos _
      rw [((startup big even r hr).2 0 early).2] at h
      contradiction
    · exact ⟨n,(hit big even r hr pos n).trans h⟩
  · rintro ⟨n,h⟩
    exact ⟨n+1,(hit big even r hr pos n).symm.trans h⟩

omit big even pos in
/-- Halting at a single diagonal with a finite controller, from the
    finite tape of any binary machine. Both physical port rules work. -/
theorem universal {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape) :
    let x := Stream15.input M z
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
      ∃ n, alarm r (trajectory r (exponent x.row.length) x n) = true := by
  intro x
  rw [Stream15.universal]
  exact reduction (large _) (by unfold exponent; omega) r hr (Loader.width_pos M z)

#print axioms consistent
#print axioms universal
end CA.SerialLine
