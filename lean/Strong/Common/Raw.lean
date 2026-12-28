import Closed
import Schedule

/-! Run the feedback machine using only physical open-port observations
of the 453 or 461 planes associated with its already issued writes. -/
namespace Stream15.Hardware.Raw
open Rule54Lean Tag SourceMachine
open CA.Echo CA.Echo.Bank CA.Diagonal.Pair.Echo
open CA.Echo.Port (Setup Stream Allowed history sense listens)

def drive (xs : List Nat) : Stream := fun q => decide (q ∈ xs)

theorem replay (z : Setup) (W A : Stream) (ok : Allowed W A)
    (q : Nat) (pos : 0<q) (on : A q=true) :
    sense z (drive (history W q)) A q = echo (history W q) q := by
  have sub (i : Nat) : drive (history W q) i = true ↔ i<q ∧ W i=true := by
    simp [drive,Port.in_history]
  have good : Allowed (drive (history W q)) A := by
    refine ⟨ok.1,?_⟩
    intro h hh
    have v := ok.2 h ((sub h).mp hh).2
    exact ⟨v.1,fun m hm e => v.2 m hm ((sub m).mp e).2⟩
  have eq (j : Nat) (hj : j≤q) : history (drive (history W q)) j = history W j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Port.history,Port.history,ih (by omega)]
      simp [sub,show j<q by omega]
  rw [Port.sense_eq z _ _ good q pos on,eq _ (Nat.le_refl _)]

def rawRead (z : Setup) (c : Nat) (b : Hardware.Bank) (q : Nat) : Sample :=
  let line := fun f => sense z (drive (b f)) (listens c) q
  if line valid then some ((line (fun v => (side v).1),
    line (fun v => (side v).2)),line last) else none

theorem read_ok (z : Setup) {m s : Nat} (big : (2*(2*6+3*(s+4))+1) ≤ 2^m)
    (rows : Rows) (n q : Nat) (lo : 2*start m n ≤ q) (hi : q ≤ 4*start m n)
    (phase : q%3=(2*start m n)%3) :
    rawRead z (start m n%3) (full m s n rows) q =
    read (full m s n rows) q := by
  have pow : 0 < start m n := Nat.two_pow_pos _
  have pos : 0 < q := by omega
  have on : listens (start m n%3) q = true := by apply decide_eq_true; omega
  have e (f : Sample → Bool) :
      sense z (drive (full m s n rows f)) (listens (start m n%3)) q =
      echo (full m s n rows f) q := by
    unfold full
    rw [←Port.stored big _ _ _ lo hi]
    exact replay z _ _ (Port.bank_ok _ _ _ _ (by decide) _) q pos on
  simp only [rawRead,read,e]

theorem congr_samples (f g : Nat → Sample) (q k : Nat)
    (h : ∀ i < k, f (q+3*i) = g (q+3*i)) :
    samples f q k = samples g q k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [samples,samples]
    congr 1
    · exact h 0 (by omega)
    · apply ih
      intro i b
      rw [show q+3+3*i=q+3*(i+1) by omega]
      exact h (i+1) (by omega)

/-- Physical flight and sensing on each line, followed by the fixed
finite-state computation and register delay. The duration here is a
proof cut. The logic itself has only the inputs of evaluate. -/
def rawCycle (z : Setup) (m s n : Nat) (x : Plant) : Option Plant :=
  let t := 2*start m n
  let signals := samples (rawRead z (start m n%3) x.source) t (2*(n+1)+(s+2*n)+3)
  (evaluate x.state x.bit signals).map fun o =>
    ⟨o.state,o.bit,issue x.dest (t+3) o.symbols,x.source⟩

def run (z : Setup) (m : Nat) (x : Frame) : Nat → Option Plant
  | 0 => some (boot m x)
  | n+1 => (run z m x n).bind (rawCycle z m x.row.length n)

theorem agrees (z : Setup) (m : Nat) (x : Frame)
    (big : (2*(2*6+3*(x.row.length+4))+1) ≤ 2^m) (pos : 0<x.row.length)
    (n : Nat) : run z m x n = execute m x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ih,execute]
    rcases invariant m x big pos n with e|e
    · rw [e]; rfl
    rw [e,Option.bind_some,Option.bind_some]
    have h := room big n
    have eq : samples (rawRead z (start m n%3) (expected m x n).source)
            (2*start m n) (2*(n+1)+(x.row.length+2*n)+3) =
        samples (read (expected m x n).source)
            (2*start m n) (2*(n+1)+(x.row.length+2*n)+3) := by
      apply congr_samples
      intro i hi
      exact read_ok z big (rowsOf x) n _ (by omega) (by omega) (by omega)
    unfold rawCycle cycle
    simp only [eq]

theorem open_ports (z : Setup) {N : Nat} (M : Machine (Fin N)) (x : Fin N × Tape)
    (m : Nat) (big : (2*(2*6+3*((input M x).row.length+4))+1) ≤ 2^m) :
    (∃ t, StopsIn (U15Universal.sourceStep M) t x) ↔
      ∃ n, run z m (input M x) n = none := by
  have pos : 0 < (input M x).row.length := by simp [input,encode,length,width]
  rw [closed_loop M x m big]
  exact exists_congr (fun n => by rw [agrees z m _ big pos n])

#print axioms agrees
#print axioms open_ports
end Stream15.Hardware.Raw
