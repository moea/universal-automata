import Engine
/-! A recursive execution from two empty banks. The round index only
schedules the observation window. The input machine is never stepped
in the definition of this execution. -/
namespace Stream15.Hardware
open Rule54Lean Tag SourceMachine
open CA.Echo CA.Echo.Bank CA.Diagonal.Pair.Echo

/-- Each Boolean projection is an independent binary line. We only read
valid, end, left and right. Equations hold for any projection. -/
abbrev Bank := (Sample → Bool) → List Nat
def blank : Bank := fun _ => []

def read (b : Bank) (q : Nat) : Sample :=
  let line := fun f => echo (b f) q
  if line valid then some ((line (fun v => (side v).1),
    line (fun v => (side v).2)),line last) else none

def put (b : Bank) (q : Nat) (v : Sample) : Bank :=
  fun f => if f v then q :: b f else b f

def fill (b : Bank) (q : Nat) : List Sample → Bank
  | [] => b
  | v::vs => fill (put b q v) (q+3) vs

/-- A missing command is idle, independently of the projection. -/
def issue (b : Bank) (q : Nat) : List Sample → Bank
  | [] => b
  | none::vs => issue b (q+3) vs
  | some v::vs => issue (put b q (some v)) (q+3) vs

theorem idle (b : Bank) (q g : Nat) (vs : List Sample) :
    issue b q (List.replicate g none ++ vs) = issue b (q+3*g) vs := by
  induction g generalizing q with
  | zero => simp
  | succ g ih =>
    rw [List.replicate_succ,List.cons_append,issue,ih,show q+3+3*g=q+3*(g+1) by omega]

theorem fill_packet (b : Bank) (q : Nat) (xs : List Letter) :
    issue b q (packet xs) = fill b q (packet xs) := by
  induction xs generalizing b q with
  | nil => rfl
  | cons x xs ih => rw [packet,issue,fill,ih]

def pre (m s n i : Nat) (rows : Rows) : Bank :=
  fun f => CA.Echo.Bank.prior m 6 s n i (track f rows)

def full (m s n : Nat) (rows : Rows) : Bank :=
  fun f => archive m 6 s n (track f rows)

theorem fill_suffix (m s n : Nat) (rows : Rows) (vs : List Sample) (i : Nat)
    (v : (packet (rows n)).drop i = vs) :
    fill (pre m s n i rows) (slot m 6 n i) vs = pre m s n (i+vs.length) rows := by
  induction vs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have hit : (packet (rows n)).getD i none = x := by
      have key := congrArg (fun l : List Sample => l[0]?) v
      simp [List.getElem?_drop] at key
      simp [List.getD,key]
    have nxt : (packet (rows n)).drop (i+1)=xs := by
      rw [←List.drop_drop,v]; rfl
    have b : put (pre m s n i rows) (slot m 6 n i) x = pre m s n (i+1) rows := by
      funext f
      simp only [pre,put,prior_next,track,hit]
    rw [fill,b,show slot m 6 n i+3=slot m 6 n (i+1) by unfold slot; omega,ih _ nxt]
    rw [List.length_cons,show i+1+xs.length=i+(xs.length+1) by omega]

theorem write_row (m s n : Nat) (rows : Rows) (len : (rows n).length=s+2*n) :
    issue (pre m s n 0 rows) (slot m 6 n 0) (packet (rows n)) = full m s n rows := by
  rw [fill_packet,fill_suffix _ _ _ _ _ _ (by simp),size_packet,len,Nat.zero_add]
  exact funext fun f => completed _ _ _ _ _

structure Plant where
  state : State
  bit : Bool
  source : Bank
  dest : Bank

def boot (m : Nat) (x : Frame) : Plant :=
  ⟨x.state,x.bit,issue blank (slot m 6 0 0) (packet x.row),blank⟩

def cycle (m s n : Nat) (x : Plant) : Option Plant :=
  let t := 2*start m n
  let signals := samples (read x.source) t (2*(n+1)+(s+2*n)+3)
  (evaluate x.state x.bit signals).map fun o =>
    ⟨o.state,o.bit,issue x.dest (t+3) o.symbols,x.source⟩

def expected (m : Nat) (x : Frame) (n : Nat) : Plant :=
  ⟨(frame x n).state,(frame x n).bit,
    full m x.row.length n (rowsOf x),pre m x.row.length (n+1) 0 (rowsOf x)⟩

theorem boot_ok (m : Nat) (x : Frame) : boot m x = expected m x 0 := by
  have e := write_row m x.row.length 0 (rowsOf x) rfl
  have z : pre m x.row.length 1 0 (rowsOf x) = blank :=
    funext fun f => initial_other _ _ _ _
  unfold boot expected
  rw [←e,z]
  rfl

theorem next_frame (x : Frame) (n : Nat) : frame x (n+1) = after (frame x n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (after x)

theorem cycle_ok (m : Nat) (x : Frame) (n : Nat)
    (big : (8*(2*6+3*(x.row.length+4))+1) ≤ 2^m) (pos : 0<x.row.length) :
    cycle m x.row.length n (expected m x n) =
    (advance (frame x n)).map (fun _ => expected m x (n+1)) := by
  change (report m x n).map (fun o =>
    Plant.mk o.state o.bit (issue (pre m x.row.length (n+1) 0 (rowsOf x))
      (2*start m n+3) o.symbols) (full m x.row.length n (rowsOf x))) = _
  rw [execution m _ _ big pos]
  cases e : advance (frame x n) with
  | none => rfl
  | some g =>
    have row : rowsOf x (n+1)=g.row := by
      unfold rowsOf
      rw [next_frame,after,e]; rfl
    have wr := write_row m x.row.length (n+1) (rowsOf x) (size_frame x (n+1))
    rw [row] at wr
    have swap : pre m x.row.length (n+2) 0 (rowsOf x)=full m x.row.length n (rowsOf x) :=
      funext fun f => resumed _ _ _ _ _
    simp only [Option.map,send,idle,issue,expected,swap]
    rw [show 2*start m n+3+3*(2*(n+1))+3=slot m 6 (n+1) 0 by
        unfold slot; rw [double]; omega,wr,next_frame,after,e]
    rfl


def execute (m : Nat) (x : Frame) : Nat → Option Plant
  | 0 => some (boot m x)
  | n+1 => (execute m x n).bind (cycle m x.row.length n)

theorem invariant (m : Nat) (x : Frame)
    (big : (8*(2*6+3*(x.row.length+4))+1) ≤ 2^m) (pos : 0<x.row.length)
    (n : Nat) :
    execute m x n = none ∨ execute m x n = some (expected m x n) := by
  induction n with
  | zero => right; rw [execute,boot_ok]
  | succ n ih =>
    rcases ih with e|e
    · left; rw [execute,e]; rfl
    · rw [execute,e,Option.bind_some,cycle_ok m x n big pos]
      cases advance (frame x n) <;> simp

theorem failure (m : Nat) (x : Frame)
    (big : (8*(2*6+3*(x.row.length+4))+1) ≤ 2^m) (pos : 0<x.row.length)
    (n : Nat) :
    execute m x (n+1) = none ↔ execute m x n = none ∨ advance (frame x n)=none := by
  rcases invariant m x big pos n with e|e
  · simp [execute,e]
  · rw [execute,e,Option.bind_some,cycle_ok m x n big pos]
    cases advance (frame x n) <;> simp

/-- Only the finite startup frame and the location of its input train
depend on M and z. execute computes every later command using the actual
previously issued commands to both echo banks. -/
theorem closed_loop {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)
    (m : Nat) (big : (8*(2*6+3*((input M z).row.length+4))+1) ≤ 2^m) :
    (∃ t, StopsIn (U15Universal.sourceStep M) t z) ↔
      ∃ n, execute m (input M z) n = none := by
  have pos : 0 < (input M z).row.length := by simp [input,encode,length,width]
  rw [universal,halts]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+1,(failure m _ big pos n).mpr (.inr h)⟩
  · rintro ⟨n,h⟩
    induction n with
    | zero => contradiction
    | succ n ih =>
      rcases (failure m _ big pos n).mp h with p|p
      · exact ih p
      · exact ⟨n,p⟩

def delay (s : Nat) := (((8*(2*6+3*(s+4))+1)-1).log2/2+1)*2

theorem delay_ok (s : Nat) : (8*(2*6+3*(s+4))+1) ≤ 2^delay s := by
  let b := (8*(2*6+3*(s+4))+1)
  have h := Nat.lt_log2_self (n:=b-1)
  have k := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show (b-1).log2+1 ≤ delay s by unfold delay b; omega)
  change b ≤ _
  omega

theorem uniform {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape) :
    (∃ t, StopsIn (U15Universal.sourceStep M) t z) ↔
      ∃ n, execute (delay (input M z).row.length) (input M z) n = none :=
  closed_loop M z _ (delay_ok _)

#print axioms cycle_ok
#print axioms closed_loop
#print axioms uniform
end Stream15.Hardware
