import SerialCompact
import SerialTiming

/-! Close the serial feedback loop against the physical port. The reference
    schedule and the source computation are used only to prove the invariant.
    The controller itself sees a single enable pulse and one raw reply bit. -/
namespace CA.SerialLine
open CA.Echo CA.Echo.Port CA.Together CA.Diagonal.Pair Stream15
open Rule54Lean Tag SourceMachine
set_option maxHeartbeats 1600000

def header (x : Frame) : Serial.Reg := some (x.state,x.bit)
def reg (x : Frame) (n : Nat) := if Board.running x n then header (frame x n) else none
def cmd (r m : Nat) (x : Frame) := Serial.command (enable m) (reads r m x)
def controller (r m : Nat) (x : Frame) : Nat → Serial.Board
  | 0 => Serial.ready (header x)
  | q+1 => Serial.tickSlot (controller r m x q) (cmd r m x q) (!(reads r m x q))
def signal (r m : Nat) (x : Frame) (q : Nat) :=
  Serial.alarm (controller r m x q) (cmd r m x q)
def output (r m : Nat) (x : Frame) (q : Nat) :=
  Serial.pulse (controller r m x q) (cmd r m x q)

theorem steps (r m : Nat) (x : Frame) (t : Nat) :
    controller r m x (t+1) = Serial.tickSlot (controller r m x t) (cmd r m x t)
      (!(reads r m x t)) := by rw [controller]

theorem finite_delay (s : Serial.Circuit) (u : Nat → Bool) (xs : List Letter)
    (g c k : Nat)
    (out : ∀ i, Serial.write s u i = if i < g+6 then false else Serial.bit xs (i-(g+6))) :
    Serial.delayed s u (offset c) k = burst (c+offset c+54+12*(g+6)) xs (c+k) := by
  unfold Serial.delayed burst
  split
  · rw [out]
    split <;> split <;> try omega
    · rfl
    · apply congrArg (Serial.bit _); omega
  · rw [if_neg (by omega)]

theorem stopped_delay (u : Nat → Bool) (j k : Nat) : Serial.delayed .stop u j k = false := by
  unfold Serial.delayed; split
  · exact (Serial.stopped u _).2
  · rfl

variable {m : Nat} {x : Frame} (big : 8*(126+24*x.row.length)+1 ≤ 2^m)
    (even : m%2=0) (r : Nat) (hr : r ∈ [453,461])
include big even hr

theorem no_edge {a q : Nat} (lt : 2^a < q) (upper : q < 2^(a+1)) :
    cmd r m x q = none := by
  unfold cmd Serial.command
  apply if_neg
  rintro ⟨_,ph,h⟩
  obtain ⟨j,e⟩ := (Together.clock big even (scheduled m x) r hr ph).mp h
  rcases Nat.lt_or_ge a j with small|large
  · have := Nat.pow_le_pow_right (show 0<2 by decide) small; omega
  · have := Nat.pow_le_pow_right (show 0<2 by decide) large; omega

theorem startup :
    Serial.readout (controller r m x (edge m 0)).core = header x ∧
    ∀ q < edge m 0, output r m x q = false ∧ signal r m x q = false := by
  have quiet : ∀ q < edge m 0, cmd r m x q = none := by
    intro q h
    by_cases le : q ≤ enable m
    · unfold cmd Serial.command; rw [if_neg (by omega)]
    apply no_edge big even r hr (a:=m+1)
    · unfold enable at le; rw [Nat.pow_succ]; omega
    · rw [power,Nat.add_zero] at h; exact h
  have z := Serial.startup (controller r m x) (cmd r m x) (fun t => !(reads r m x t))
    (steps r m x) (header x) rfl _ quiet
  exact ⟨z.1,fun q lt => ⟨z.2 q lt,by rw [signal,quiet q lt]; rfl⟩⟩

theorem tick (n : Nat) :
    cmd r m x (edge m n) = some (decide (edge m n%12=8)) ∧
    ∀ k, 0<k → k<edge m n → cmd r m x (edge m n+k) = none := by
  have ph : clockPhase (edge m n) := by
    unfold clockPhase; rw [phaseEdge big even]; split <;> simp
  constructor
  · have gt : enable m < edge m n := by
      have := Nat.pow_le_pow_right (show 0<2 by decide) (show m≤m+n by omega)
      unfold enable edge start; omega
    unfold cmd Serial.command
    rw [if_pos ⟨gt,ph,(Together.clock big even (scheduled m x) r hr ph).mpr
      ⟨_,power m n⟩⟩]
  · intro k kl kh
    apply no_edge big even r hr (a:=m+n+2)
    · rw [←power]; omega
    · rw [Nat.pow_succ,←power]; omega

theorem block (n : Nat) :
    let c := edge m n
    let s := Serial.boot (Serial.readout (controller r m x c).core)
    let u := samples r m x n
    (controller r m x (edge m (n+1))).core = Serial.drive s u ((c+11-offset c)/12) ∧
    (∀ k < c, output r m x (c+k) = Serial.delayed s u (offset c) k) := by
  have a := tick big even r hr n
  let c := edge m n
  have pos : 0<c := by unfold c; rw [power]; exact Nat.two_pow_pos _
  have align : Serial.offset (decide (c%12=8)) = offset c := by
    have := phaseEdge big even n
    unfold c Serial.offset offset; rw [this]; split <;> rfl
  have z := Serial.block (controller r m x) (cmd r m x) (fun t => !(reads r m x t))
    (steps r m x) c c _ a.1 a.2
  dsimp only at z
  rw [align] at z
  rw [twice,show 2*edge m n=c+c by unfold c; omega]
  exact ⟨z.1 c pos (by omega),z.2⟩

variable (pos : 0 < x.row.length)
include pos

/-- On each entire interval, the register for the next instruction and
    every write pulse agree with the proposed trace, even after stopping. -/
theorem sweep (n : Nat)
    (ready : Serial.readout (controller r m x (edge m n)).core = reg x n) :
    Serial.readout (controller r m x (edge m (n+1))).core = reg x (n+1) ∧
    ∀ k < edge m n, output r m x (edge m n+k) =
      burst (first m (n+1)) (Board.written x (n+1)) (edge m n+k) := by
  have a := block big even r hr n
  dsimp only at a
  rw [ready] at a
  rw [a.1]
  have stopped (off : Board.running x (n+1) = false) (e : Serial.boot (reg x n) = .stop) :
      Serial.readout (Serial.drive (Serial.boot (reg x n)) (samples r m x n)
        ((edge m n+11-offset (edge m n))/12)) = reg x (n+1) ∧
      ∀ k < edge m n, output r m x (edge m n+k) =
        burst (first m (n+1)) (Board.written x (n+1)) (edge m n+k) := by
    rw [e,(Serial.stopped _ _).1,reg,if_neg (by rw [off]; decide)]
    refine ⟨rfl,fun k kh => ?_⟩
    rw [a.2 k kh,e,stopped_delay,Board.written,if_neg (by rw [off]; decide)]
    unfold burst; split
    · exact (Serial.outside [] _ (by simp)).symm
    · rfl
  cases on : Board.running x n with
  | false => exact stopped (by simp [Board.running,on]) (by simp [reg,on,Serial.boot])
  | true =>
    have init : Serial.boot (reg x n) = Serial.init (frame x n) := by
      rw [reg,if_pos on]; rfl
    cases e : advance (frame x n) with
    | none => exact stopped (by simp [Board.running,on,e]) (init.trans (Serial.halt _ e))
    | some y =>
      have next : frame x (n+1) = y := by rw [Hardware.next_frame,Stream15.after,e]; rfl
      have run : Board.running x (n+1) = true := by simp [Board.running,on,e]
      have nonempty : (frame x n).row ≠ [] := by
        intro z; have h := size_frame x n; rw [z,List.length_nil] at h; omega
      obtain ⟨pre,data,endMark⟩ := scan big even r hr n on pos
      have trans := Serial.round _ y e nonempty _ _ pre data endMark
      constructor
      · rw [init,trans.1 _ (by rw [size_frame]; exact enough big n),reg,if_pos run,next]
        rfl
      · intro k kh
        rw [a.2 k kh,init,Board.written,if_pos run,next,next_write big even]
        exact finite_delay _ _ _ _ _ _ trans.2

theorem ready (n : Nat) :
    Serial.readout (controller r m x (edge m n)).core = reg x n := by
  induction n with
  | zero => exact (startup big even r hr).1
  | succ n ih => exact (sweep big even r hr pos n ih).1

theorem feedback (q : Nat) (late : edge m 0 ≤ q) : output r m x q = writes m x q := by
  obtain ⟨n,l,u⟩ := range m q late
  let k := q-edge m n
  rw [twice] at u
  have z := (sweep big even r hr pos n (ready big even r hr pos n)).2 k (by unfold k; omega)
  rw [show edge m n+k=q by unfold k; omega] at z
  rw [z,interval m (n+1) x q (by rw [double]; unfold edge at l; omega)
    (by rw [double]; unfold edge at u; omega)]

theorem outputs (q : Nat) :
    (inputWrites m x q || output r m x q) = writes m x q := by
  rcases Nat.lt_or_ge q (edge m 0) with h|h
  · rw [((startup big even r hr).2 q h).1,Bool.or_false,preload big q h]
  · rw [loaded big q h,Bool.false_or,feedback big even r hr pos q h]

theorem phase (q : Nat) (on : output r m x q = true) : q%12=9 ∨ q%12=11 := by
  have late : edge m 0 ≤ q := Nat.le_of_not_lt fun h => by
    rw [((startup big even r hr).2 q h).1] at on; contradiction
  rw [feedback big even r hr pos q late] at on
  rcases positions _ on with z|⟨j,rfl,h⟩
  · rw [power] at late; have := Nat.two_pow_pos (m+0+2); omega
  · exact phaseWrite big even (scheduled m x) h

theorem fire (n : Nat) : signal r m x (edge m n) = true ↔
    Board.running x n = true ∧ advance (frame x n) = none := by
  have rd := ready big even r hr pos n
  rw [signal,(tick big even r hr n).1]
  unfold reg at rd
  split at rd
  · rename_i on; rw [Serial.alarm_iff _ _ (frame x n) rd, and_iff_right on]
  · rename_i off; rw [Serial.alarm_off _ _ rd]; simp [off]

theorem detects : (∃ k, StopsIn advance k x) ↔ ∃ q, signal r m x q = true := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,(fire big even r hr pos n).mpr ((Board.stops_iff x n).mp h)⟩
  · rintro ⟨q,h⟩
    rcases Nat.lt_or_ge q (edge m 0) with early|late
    · rw [((startup big even r hr).2 q early).2] at h; contradiction
    obtain ⟨n,l,u⟩ := range m q late
    by_cases e : q=edge m n
    · subst q; exact ⟨n,(Board.stops_iff x n).mpr ((fire big even r hr pos n).mp h)⟩
    rw [twice] at u
    have z := (tick big even r hr n).2 (q-edge m n) (by omega) (by omega)
    rw [Nat.add_sub_of_le l] at z
    rw [signal,z] at h; contradiction

#print axioms detects
#print axioms outputs
end CA.SerialLine
