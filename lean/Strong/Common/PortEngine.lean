import Engine
import Schedule

/-! The sampled physical trace for the serial controller. Its write streams
are specified by the intended rows. The separate causal controller must
supply these streams. No precomputed reply is used at a physical port. -/
namespace Stream15.Physical
open Rule54Lean Tag SourceMachine
open CA.Echo

def response (z : Port.Setup) (m s n : Nat) (rows : Rows) (q : Nat) : Sample :=
  let read := fun f => Port.sample z m 6 s n (track f rows) q
  if read valid then some ((read (fun v => (side v).1),
    read (fun v => (side v).2)),read last) else none

def scan (z : Port.Setup) (m s n : Nat) (rows : Rows) :=
  samples (response z m s n rows) (2*start m n) (2*(n+1)+(s+2*n)+3)

theorem opportunity (z : Port.Setup) {m s : Nat} (big : (2*(2*6+3*(s+4))+1) ≤ 2^m)
    (n : Nat) (rows : Rows) (i : Nat) (hi : i < 2*(n+1)+(s+2*n)+3) :
    response z m s n rows (2*start m n+3*i) = reply m s n rows (2*start m n+3*i) := by
  have bound := room big n
  have val (f : Sample → Bool) :=
    Port.sample_eq z big (by decide) (track f rows) n (2*start m n+3*i)
      (by omega) (by omega) (by omega)
  simp only [response,reply,val]

theorem samples_eq (f g : Nat → Sample) (q k : Nat)
    (h : ∀ i<k, f (q+3*i) = g (q+3*i)) :
    samples f q k = samples g q k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [samples,samples]
    congr 1
    · simpa using h 0 (by omega)
    · apply ih
      intro i hi
      rw [show q+3+3*i=q+3*(i+1) by omega]
      exact h (i+1) (by omega)

theorem incoming_eq (z : Port.Setup) {m s : Nat} (big : (2*(2*6+3*(s+4))+1) ≤ 2^m)
    (n : Nat) (rows : Rows) :
    scan z m s n rows = incoming m s n rows :=
  samples_eq _ _ _ _ (opportunity z big n rows)

def reportAt (z : Port.Setup) (m : Nat) (f : Frame) (n : Nat) :=
  let g := frame f n
  evaluate g.state g.bit (scan z m f.row.length n (rowsOf f))

theorem reports (z : Port.Setup) (m : Nat) (f : Frame)
    (big : (2*(2*6+3*(f.row.length+4))+1) ≤ 2^m) (n : Nat) :
    reportAt z m f n = report m f n := by
  unfold reportAt report
  rw [incoming_eq z big]

theorem step_exact (z : Port.Setup) (m : Nat) (f : Frame)
    (big : (2*(2*6+3*(f.row.length+4))+1) ≤ 2^m) (pos : 0<f.row.length) (n : Nat) :
    reportAt z m f n = (advance (frame f n)).map (send n) := by
  rw [reports z m f big n,execution m f n big pos]

theorem port_reduction (z : Port.Setup) {N : Nat} (M : Machine (Fin N)) (u : Fin N × Tape)
    (m : Nat) (big : (2*(2*6+3*((input M u).row.length+4))+1) ≤ 2^m) :
    (∃ t, StopsIn (U15Universal.sourceStep M) t u) ↔
      ∃ n, reportAt z m (input M u) n = none := by
  rw [echo_reduction M u m big]
  apply exists_congr
  intro n
  rw [reports z _ _ big n]

#print axioms incoming_eq
#print axioms step_exact
#print axioms port_reduction
end Stream15.Physical
