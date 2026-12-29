import SerialMachine
import PortTrace

/-! Physical handovers for a single shared diagonal. The control and finite
    loader use the same transitions as SerialMachine. Here all input packets
    are handed over together, the reply is read 128 memory steps after
    the slot centre, and the intervening 512 physical ticks are one
    uninterrupted evolution. Only the clock pair is present initially.
    The autonomous installation is proved separately in Serial/SerialFinal.lean. -/
namespace CA.SerialLine.Handover
open Echo Echo.Port Together Gate.Assembly
open Stream15 (Frame)
open Rule54Lean Tag SourceMachine
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

/-- A single marked pixel of the outgoing H, with local anchor (10146,9897). -/
def pixel (p : C) := p 10146 9896
def release (p : C) := mix p (Lead.beam 10000 128 (pixel p))

def encounter (r : Nat) (s : MachineState) :=
  run r 512 (join s.memory (Lead.inbound 10000 (-128) s.write s.control.query))

def alarm (r : Nat) (s : MachineState) := s.control.alarm (pixel (encounter r s))

def step (r : Nat) (s : MachineState) : MachineState :=
  let p := encounter r s
  ⟨run r (2*(2^176-256)) (release p),
    s.control.step (head s.loader).1 (pixel p),s.loader.tail⟩

def boot (r m : Nat) (x : Frame) : MachineState :=
  ⟨run r (2*(2^176-256)) (run r 288 (Lead.pair (-16) true)),
    (Stream15.Serial.Device.initial (header x)).step false false,(train m x).tail⟩

def trajectory (r m : Nat) (x : Frame) : Nat → MachineState
  | 0 => boot r m x
  | n+1 => step r (trajectory r m x n)

/-- The memory component is compared at the earlier cut. The register
    state and the unread loader suffix are unchanged. -/
def expected (r m : Nat) (x : Frame) (n : Nat) : MachineState :=
  { SerialLine.trajectory r m x n with memory := Lead.waiting 176 (writes m x) (n+1) 128 }

private theorem measure (W : Stream) (q : Nat) (b : Bool) :
    pixel (join (Lead.spent 176 W q 128) (Lead.beam 10000 128 b)) = b := by
  rw [pixel,join,Lead.spent,slice_off _ _ _ _ _ _ (by decide),Bool.false_or]
  cases b <;> decide +kernel

private theorem remove (W : Stream) (q : Nat) (b : Bool) :
    release (join (Lead.spent 176 W q 128) (Lead.beam 10000 128 b)) =
      Lead.spent 176 W q 128 := by
  rw [release,measure]
  funext x y
  rw [mix,join]
  cases h : Lead.beam 10000 128 b x y
  · simp
  have bounds := Lead.beam_support _ _ _ _ _ h
  rw [Lead.spent,slice_off _ _ _ _ _ _ (by omega)]
  rfl

variable (r : Nat) (hr : r ∈ [453,461])
include hr

/-- Between successive handovers the line evolves freely for Q−256
    memory steps, including the interval immediately following boot. -/
theorem coast (W : Stream) (q : Nat) :
    run r (2*(2^176-256)) (Lead.spent 176 W q 128) = Lead.waiting 176 W (q+1) 128 :=
  Lead.gap r hr 176 (by decide) W q 128 128 (by decide)

variable {m : Nat} {x : Frame} (big : max 114 (36*x.row.length+49)+1 ≤ 2^m)
    (even : m%2=0)
include big even

/-- The short first interval starts sixteen memory steps before the
    clock collision. There is no query or reply. -/
theorem initial :
    run r 288 (Lead.pair (-16) true) = Lead.spent 176 (writes m x) 0 128 := by
  have safe := Together.safe big even (scheduled m x)
  have h := Lead.slotGap r hr 176 (by decide) (by decide) (writes m x) query safe
    0 10000 (by decide) (by decide) (by decide) 16 128 (by decide) (by decide) (by decide)
  rw [Lead.start,Lead.waiting_zero,Lead.blank_join,Lead.inbound,safe.1,Lead.beam_off,
    Lead.join_blank,Lead.finish,reply,safe.1,Bool.false_and,Lead.beam_off,Lead.join_blank] at h
  exact h

variable (pos : 0 < x.row.length)
include pos

/-- The output contains exactly the updated line and the possible H
    carrying the bit used by the controller at slot n+1. -/
theorem slot (n : Nat) :
    encounter r (expected r m x n) =
      join (Lead.spent 176 (writes m x) (n+1) 128)
        (Lead.beam 10000 128 (sensor 0 (SerialLine.encounter r (SerialLine.trajectory r m x n)))) := by
  have safe := Together.safe big even (scheduled m x)
  have bit := sampledGap r hr 176 (by decide) (by decide) (writes m x) query safe
    0 (by decide) (by decide) (by decide) (n+1) (by omega)
  have pin := pins big even r hr pos n
  rw [expected,SerialLine.consistent big even r hr pos,sense big even r hr pos,reads,bit]
  change run r 512 (join (Lead.waiting 176 (writes m x) (n+1) 128)
    (Lead.inbound 10000 (-128) (SerialLine.expected r m x n).write
      (SerialLine.expected r m x n).control.query)) = _
  rw [pin.1,pin.2.1]
  exact Lead.slotGap r hr 176 (by decide) (by decide) (writes m x) query safe
    (n+1) 10000 (by decide) (by decide) (by decide) 128 128 (by decide) (by decide) (by decide)

theorem consistent (n : Nat) : trajectory r m x n = expected r m x n := by
  induction n with
  | zero =>
    rw [trajectory,boot,initial r hr big even,coast r hr]
    rfl
  | succ n ih =>
    rw [trajectory,ih,step,slot r hr big even pos,measure,remove,coast r hr]
    conv => rhs; rw [expected,SerialLine.trajectory]
    rfl

theorem reply_bit (n : Nat) :
    pixel (encounter r (trajectory r m x n)) =
      sensor 0 (SerialLine.encounter r (SerialLine.trajectory r m x n)) := by
  rw [consistent r hr big even pos,slot r hr big even pos,measure]

omit big even pos in
theorem universal {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape) :
    let x := Stream15.input M z
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
      ∃ n, alarm r (trajectory r (exponent x.row.length) x n) = true := by
  intro x
  refine Iff.trans (SerialLine.universal r hr M z) ?_
  apply exists_congr
  intro n
  have h := consistent r hr (large x.row.length) (by unfold exponent; omega)
    (Loader.width_pos M z) n
  have b := reply_bit r hr (large x.row.length) (by unfold exponent; omega)
    (Loader.width_pos M z) n
  rw [alarm,b,h]
  rfl

#print axioms initial
#print axioms slot
#print axioms coast
#print axioms reply_bit
#print axioms universal
end CA.SerialLine.Handover
