import Together
import Launch
import Serial

/-! Timing of a single diagonal shared by the clock and both directions of
    the tape sweep. The stream below is a candidate history. SerialFeedback
    shows that the controller driven by this history issues exactly its bits. -/
namespace CA.SerialLine
open CA.Echo CA.Echo.Port CA.OnePort CA.OnePort.Three CA.Together
open CA.Diagonal.Pair Stream15
set_option maxHeartbeats 1200000

def exponent (b : Nat) := ((max 114 (36*b+49)).log2 / 2 + 1)*2

theorem large (b : Nat) : max 114 (36*b+49)+1 ≤ 2^exponent b := by
  have h := Nat.lt_log2_self (n:=max 114 (36*b+49))
  exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by unfold exponent; omega))

/-- For every nonempty input, this is the least even exponent whose
power of two exceeds the last initial sentinel offset. The floor of
114 only matters for the empty row used in auxiliary lemmas. -/
theorem least {b : Nat} (pos : 0 < b) :
    exponent b % 2 = 0 ∧ 36*b+49 < 2^exponent b ∧
    ∀ k : Nat, k%2 = 0 → 36*b+49 < 2^k → exponent b ≤ k := by
  refine ⟨by unfold exponent; omega,by have := large b; omega,?_⟩
  intro k even lt
  have h : 7 ≤ k := by
    apply Classical.byContradiction
    intro e
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ 6 by omega)
    omega
  have high := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  have log := (Nat.log2_lt (n := max 114 (36*b+49)) (by omega)).mpr
    (show max 114 (36*b+49) < 2^k by omega)
  unfold exponent
  omega

def edge (m n : Nat) := 4*start m n
def offset (c : Nat) := if c%12=4 then 13 else 7
def gap (n : Nat) := 3*(n+1)+(n+1)/2
def sampleSlot (c i : Nat) := c+offset c+12*i
def first (m n : Nat) := atSlot (Three.field m n 0 0)

theorem twice (m n : Nat) : edge m (n+1) = 2*edge m n := by
  unfold edge; rw [double]; omega

theorem power (m n : Nat) : edge m n = 2^(m+n+2) := by
  unfold edge start; rw [Nat.pow_succ,Nat.pow_succ]; omega

theorem range (m q : Nat) (h : edge m 0 ≤ q) :
    ∃ n, edge m n ≤ q ∧ q < edge m (n+1) := by
  rw [power] at h
  have nz : q ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h)
  have lo := (Nat.le_log2 nz).mpr h
  refine ⟨q.log2-(m+2), ?_⟩
  rw [power,power,← Nat.le_log2 nz,← Nat.log2_lt nz]; omega

/-- An active row has exactly the length used by the port schedule.
    The stop latch suppresses all subsequent rows. -/
theorem size (x : Frame) (n : Nat) :
    (Board.written x n).length ≤ x.row.length+2*n := by
  unfold Board.written; split <;> simp [size_frame]

/-- The inverse index is used to specify a trajectory, never by the controller. -/
def historyBit (m : Nat) (x : Frame) (q : Nat) : Bool :=
  let n := (q+3).log2-m
  let t := Three.field m n 0 0
  if t ≤ q ∧ (q-t)%6=0 then Serial.bit (Board.written x n) ((q-t)/6) else false

theorem scheduled (m : Nat) (x : Frame) :
    Scheduled3 m x.row.length (historyBit m x) := by
  intro w h
  let n := (w+3).log2-m
  let t := Three.field m n 0 0
  let k := (w-t)/6
  change (if t ≤ w ∧ (w-t)%6=0 then Serial.bit (Board.written x n) k else false) = true at h
  split at h
  · rename_i hit
    have bound : k < 3*(Board.written x n).length := by
      apply Classical.byContradiction; intro bad
      have bad := Nat.le_of_not_lt bad
      rw [Serial.outside _ _ bad] at h; contradiction
    have := size x n
    refine ⟨n,k/3,k%3,by omega,by omega,?_⟩
    change w = OnePort.write _ _ _
    unfold k t Three.field OnePort.write
    unfold t Three.field OnePort.write at hit
    omega
  · contradiction

def writes (m : Nat) (x : Frame) := Together.stored (historyBit m x)
def reads (r m : Nat) (x : Frame) := result r 176 0 (writes m x) query
def samples (r m : Nat) (x : Frame) (n i : Nat) :=
  !(reads r m x (sampleSlot (edge m n) i))

/-- Physical slots occupied by a finite serial word. -/
def burst (t : Nat) (xs : List Letter) (q : Nat) :=
  if t ≤ q ∧ (q-t)%12=0 then Serial.bit xs ((q-t)/12) else false

theorem interval (m n : Nat) (x : Frame) (q : Nat)
    (lo : 2*start m n ≤ q) (hi : q < 4*start m n) :
    writes m x q = burst (first m n) (Board.written x n) q := by
  have pos := Nat.two_pow_pos (m+n)
  unfold start at lo hi
  unfold writes Together.stored burst first atSlot
  rw [if_neg (show q≠0 by omega)]
  split
  · rename_i odd
    let w := (q-7)/2 + 3
    have nz : w≠0 := by unfold w; omega
    have l := (Nat.le_log2 nz).mpr (show 2^(m+n) ≤ w by unfold w; omega)
    have u := (Nat.log2_lt nz).mpr (show w < 2^(m+n+1) by rw [Nat.pow_succ]; unfold w; omega)
    unfold historyBit
    dsimp only
    rw [show ((q-7)/2+3).log2-m = n by change w.log2-m = n; omega]
    split <;> split <;> try omega
    · apply congrArg (Serial.bit (Board.written x n)); omega
    · rfl
  · unfold Three.field OnePort.write start
    rw [if_neg (by omega)]

/-- At physical slot zero there is just the clock. The finite input is
    enabled at slot 2 T₀, strictly before its first non-clock write. -/
def enable (m : Nat) := 2*2^m

theorem prior (m : Nat) (x : Frame) (q : Nat) (early : q < enable m) :
    writes m x q = decide (q=0) := by
  by_cases z : q=0
  · subst q; rfl
  rw [decide_eq_false z]
  cases e : writes m x q
  · rfl
  rcases positions _ e with h | ⟨j,rfl,h⟩
  · contradiction
  obtain ⟨k,i,f,_,_,rfl⟩ := scheduled m x _ h
  have := Nat.pow_le_pow_right (show 0<2 by decide) (show m ≤ m+k by omega)
  unfold enable atSlot OnePort.write start at early
  omega

def inputWrites (m : Nat) (x : Frame) (q : Nat) :=
  decide (q=0) || burst (first m 0) x.row q

variable {m : Nat} {x : Frame} (big : max 114 (36*x.row.length+49)+1 ≤ 2^m)
    (even : m%2=0)
include big

theorem margin (n : Nat) : 42*(n+1)+7+36*(x.row.length+2*n) < start m n :=
  room big n

theorem preload (q : Nat) (early : q < edge m 0) :
    writes m x q = inputWrites m x q := by
  unfold inputWrites
  by_cases h : q < enable m
  · rw [prior _ _ _ h]
    have l : q < first m 0 := by
      unfold first atSlot Three.field OnePort.write start
      unfold enable at h
      simp only [Nat.add_zero]; omega
    rw [burst,if_neg (by omega),Bool.or_false]
  · have nz : q≠0 := by unfold enable at h; omega
    rw [decide_eq_false nz,Bool.false_or,interval m 0 x q (Nat.le_of_not_lt h) early]
    rfl

theorem loaded (q : Nat) (late : edge m 0 ≤ q) : inputWrites m x q = false := by
  unfold inputWrites burst first atSlot Three.field OnePort.write start
  unfold edge start at late
  simp only [Nat.add_zero] at *
  rw [decide_eq_false (by omega),Bool.false_or]
  split
  · apply Serial.outside; omega
  · rfl

theorem fetch (n i j : Nat) (hi : i < x.row.length+2*n) (hj : j<3) :
    historyBit m x (Three.field m n i j) = Serial.bit (Board.written x n) (3*i+j) := by
  let w := Three.field m n i j
  have h := margin big n
  have bound : start m n ≤ w+3 ∧ w+3 < 2*start m n := by
    unfold w Three.field OnePort.write; omega
  have lo := (Nat.le_log2 (show w+3≠0 by omega)).mpr bound.1
  have hi' := (Nat.log2_lt (show w+3≠0 by omega)).mpr (show w+3 < 2^(m+n+1) by
    rw [Nat.pow_succ,Nat.mul_comm]; exact bound.2)
  unfold historyBit
  dsimp only
  rw [show (Three.field m n i j+3).log2-m = n by change (w+3).log2-m = n; omega]
  unfold Three.field OnePort.write
  rw [if_pos (by omega)]
  apply congrArg (Serial.bit _); omega

theorem enough (n : Nat) :
    gap n+3*(x.row.length+2*n)+9 ≤ (edge m n+11-offset (edge m n))/12 := by
  have h := margin big n
  unfold offset gap edge; split <;> omega

include even

theorem phaseEdge (n : Nat) :
    edge m n%12 = if n%2=0 then 4 else 8 := by
  have t := OnePort.parity big even n
  unfold edge; split at t <;> split <;> omega

theorem aligned (n : Nat) :
    offset (edge m n) + 12*gap n = 7+42*(n+1) := by
  unfold offset gap; rw [phaseEdge big even]; split <;> simp <;> omega

theorem sample_eq (n i j : Nat) :
    sampleSlot (edge m n) (gap n+(3*i+j)) = atSlot (Three.probe m n i j) := by
  have a := aligned big even n
  unfold sampleSlot atSlot Three.probe Three.field OnePort.write
  unfold edge at *; omega

theorem next_write (n : Nat) :
    first m (n+1) = edge m n + offset (edge m n) + 6 + 12*(gap n+3) := by
  have a := aligned big even n
  unfold first atSlot Three.field OnePort.write; rw [double]
  unfold edge at *; omega

variable (r : Nat) (hr : r ∈ [453,461])
include hr

/-- Phase locking from the clock suffices to recover the whole input.
    The first zero validity bit is guaranteed even when later echoes resume. -/
theorem scan (n : Nat) (on : Board.running x n = true) :
    let u := samples r m x n
    (∀ i < gap n, u i = false) ∧
    (∀ i < 3*(frame x n).row.length, u (gap n+i) = Serial.bit (frame x n).row i) ∧
    u (gap n+3*(frame x n).row.length) = false := by
  have sw := scheduled m x
  dsimp only [samples,reads,writes]
  rw [size_frame]
  refine ⟨fun i hi => ?_,fun i hi => ?_,?_⟩
  · let p := Three.probe m n 0 0
    let q := p - 6*(gap n-i)
    have e : sampleSlot (edge m n) i = atSlot q := by
      have a := sample_eq big even n 0 0
      change sampleSlot (edge m n) (gap n+(3*0+0)) = atSlot p at a
      unfold q sampleSlot atSlot at *; have := ample big n; unfold edge at a ⊢; omega
    have s : OnePort.sample (start m n) q := by
      have t := selected big even n 0 (by omega)
      change OnePort.sample (start m n) p at t
      obtain ⟨l,u,ph⟩ := t
      have b : 2*start m n ≤ q := by unfold q p gap Three.probe Three.field OnePort.write; omega
      unfold OnePort.sample q at *
      exact ⟨b,by omega,by omega⟩
    rw [e,Together.prefixQuiet big even sw r hr n q s
         (by change q<p; unfold q; have := s.1; have := ample big n; omega)]
    rfl
  · have u := Together.data big even sw r hr n (i/3) (i%3) (by omega) (by omega)
    have e := sample_eq big even n (i/3) (i%3)
    rw [show 3*(i/3)+i%3=i by omega] at e
    rw [e,u,fetch big _ _ _ (by omega) (by omega),Bool.not_not,
      show 3*(i/3)+i%3=i by omega,Board.written,if_pos on]
  · have e := sample_eq big even n (x.row.length+2*n) 0
    rw [Nat.add_zero] at e
    rw [e,Together.blank big even sw r hr n]
    rfl

#print axioms scan
end CA.SerialLine
