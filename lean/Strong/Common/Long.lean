import Raw

/-! Let the physical clock determine the intervals. Every eligible probe
is delivered, including arbitrary extra traffic after the end flag.
No row length, timing forecast or generation number enters the controller. -/
namespace Stream15.Hardware.Live
open Rule54Lean Tag SourceMachine
open CA.Echo CA.Echo.Bank
open Raw (rawRead)

theorem play_append (d : Dir) (u : Mode) (xs ys : List Sample) :
    play d u (xs++ys) =
    let a := play d u xs
    let b := play d a.1 ys
    (b.1,a.2++b.2) := by
  induction xs generalizing u with
  | nil => simp [play]
  | cons x xs ih => simp only [List.cons_append,play,ih]

theorem quiet (d : Dir) (xs : List Sample) :
    play d .done xs = (.done,List.replicate xs.length none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [play,tick,ih,List.length_cons,List.replicate_succ]

theorem latch_append (d : Dir) (g : Nat) (xs : List Letter) (ne : xs≠[])
    (ys : List Sample) :
    latch d (List.replicate g none ++ packet xs ++ ys) = take d (xs.headD zero) := by
  induction g with
  | zero => cases xs with
    | nil => contradiction
    | cons x xs => rfl
  | succ g ih => simpa only [List.replicate_succ,List.cons_append,latch] using ih

theorem skip (b : Hardware.Bank) (q : Nat) (xs : List Sample) (k : Nat) :
    issue b q (xs++List.replicate k none) = issue b q xs := by
  induction xs generalizing b q with
  | nil =>
    rw [List.nil_append,←List.append_nil (List.replicate _ _),idle]; rfl
  | cons x xs ih =>
    cases x <;> rw [List.cons_append,issue,issue,ih]

def process (x : Plant) (t : Nat) (incoming : List Sample) :=
  (evaluate x.state x.bit incoming).map fun o =>
    Plant.mk o.state o.bit (issue x.dest (t+3) o.symbols) x.source

theorem immune (x : Plant) (t g : Nat) (xs : List Letter) (ne : xs≠[])
    (a b c : Sample) (ys : List Sample) :
    let short := List.replicate g none ++ packet xs ++ [a,b,c]
    process x t (short++ys) = process x t short := by
  intro short
  unfold process evaluate
  cases u15 x.state x.bit with
  | none => rfl
  | some ins =>
    have hl : latch ins.dir (short++ys) = latch ins.dir short := by
      unfold short
      rw [List.append_assoc _ [a,b,c],latch_append _ _ _ ne,latch_append _ _ _ ne]
    have ctl := control ins.dir ins.write xs ne g a b c
    simp only [Option.map,hl,play_append,quiet,show play ins.dir (.wait ins.write) short =
      (.done,List.replicate g none ++ none :: packet (sweep ins.dir ins.write xs)) from ctl,skip]

def window (z : Port.Setup) (t : Nat) (x : Plant) : Option Plant :=
  process x t (samples (rawRead z ((2*t)%3) x.source) t ((t+2)/3))

/-- The interval between two consecutive clock signals, selected at
exactly the residue of the first signal. -/
theorem index (t i : Nat) : i<(t+2)/3 ↔ t+3*i<2*t := by omega

theorem boundary (z : Port.Setup) (j : Nat) (q : Nat)
    (lo : 2^j ≤ q) (hi : q < 2*(2^j)) :
    Port.sense z Port.clockWrite Port.clockRead q=true ↔ q=2^j := by
  rw [Port.dyadic _ _ (by have := Nat.two_pow_pos j; omega)]
  constructor
  · rintro ⟨k,rfl⟩
    by_cases h : j<k
    · have l := Nat.pow_le_pow_right (show 0<2 by decide) h
      rw [Nat.pow_succ] at l; omega
    have l := Nat.pow_le_pow_right (show 0<2 by decide) (show k≤j by omega)
    omega
  · exact fun h => ⟨j,h⟩

theorem valid_window (z : Port.Setup) (m : Nat) (x : Frame)
    (big : (8*(2*6+3*(x.row.length+4))+1) ≤ 2^m) (pos : 0<x.row.length)
    (n : Nat) :
    window z (2*start m n) (expected m x n) =
      cycle m x.row.length n (expected m x n) := by
  let f := rawRead z (start m n%3) (expected m x n).source
  let t := 2*start m n
  let count := 2*(n+1)+(x.row.length+2*n)+3
  have h := room big n
  have enough : count ≤ (t+2)/3 := by unfold count t; omega
  have eq : samples f t count = incoming m x.row.length n (rowsOf x) := by
    apply Raw.congr_samples
    intro i hi
    unfold count at hi
    exact Raw.read_ok z big (rowsOf x) n _ (by unfold t; omega) (by unfold t; omega)
      (by unfold t; omega)
  obtain ⟨a,b,c,form⟩ := receive big (rowsOf x) n (size_frame x n)
  have ne : rowsOf x n ≠ [] := by
    have b := size_frame x n
    unfold rowsOf
    intro k
    rw [k] at b; simp at b; omega
  unfold window
  rw [show 2*(2*start m n)%3=start m n%3 by omega]
  change process _ t (samples f t ((t+2)/3)) =
    process _ t (incoming m x.row.length n (rowsOf x))
  rw [show (t+2)/3=count+((t+2)/3-count) by omega,Stream15.split,eq,form]
  exact immune _ _ _ _ ne _ _ _ _


def transition (z : Port.Setup) (b : Nat × Plant) : Option (Nat × Plant) :=
  (window z b.1 b.2).map (fun x => (2*b.1,x))

def repeatFrom (z : Port.Setup) (initial : Nat × Plant) : Nat → Option (Nat × Plant)
  | 0 => some initial
  | n+1 => (repeatFrom z initial n).bind (transition z)

def launch (m : Nat) (x : Frame) := (2*start m 0,boot m x)

theorem trace (z : Port.Setup) (m : Nat) (x : Frame)
    (big : (8*(2*6+3*(x.row.length+4))+1) ≤ 2^m) (pos : 0<x.row.length)
    (n : Nat) :
    repeatFrom z (launch m x) n =
      (execute m x n).map (fun y => (2*start m n,y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatFrom,ih,execute]
    rcases invariant m x big pos n with e|e
    · rw [e]; rfl
    rw [e]
    simp only [Option.map,Option.bind_some,transition]
    rw [valid_window z m x big pos n,double]

theorem pulse (z : Port.Setup) (m n : Nat) (q : Nat)
    (lo : 2*start m n ≤ q) (hi : q<2*(2*start m n)) :
    Port.sense z Port.clockWrite Port.clockRead q=true ↔ q=2*start m n := by
  have a : 2*start m n = 2^(m+n+1) := by unfold start; rw [Nat.pow_succ,Nat.mul_comm]
  rw [a] at lo hi ⊢
  exact boundary z _ q lo hi

/-- Halting on complete physical clock intervals with the source tape
provided only at launch. The plant is a network of open planes.
It is not the time iterate of a single initialized configuration. -/
theorem reduction (z : Port.Setup) {N : Nat} (M : Machine (Fin N)) (x : Fin N × Tape)
    (m : Nat) (big : (8*(2*6+3*((input M x).row.length+4))+1) ≤ 2^m) :
    (∃ t, StopsIn (U15Universal.sourceStep M) t x) ↔
      ∃ n, repeatFrom z (launch m (input M x)) n = none := by
  have pos : 0 < (input M x).row.length := by simp [input,encode,length,width]
  rw [closed_loop M x m big]
  apply exists_congr
  intro n
  rw [trace z m _ big pos n]
  cases execute m (input M x) n <;> simp

#print axioms immune
#print axioms valid_window
#print axioms trace
#print axioms pulse
#print axioms reduction
end Stream15.Hardware.Live
