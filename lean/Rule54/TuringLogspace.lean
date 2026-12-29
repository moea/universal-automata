import TuringCompile
import LogspaceMachine

/-! End-to-end compilation from the verified writer language to a
deterministic transducer with one initially blank work tape. -/
namespace Detector.TM
open Tracks Loader

/-- The scaling constant contributes only an additive number of columns.
The machine does not receive this length. It grows the tape as needed. -/
def columns (c n : Nat) := ((2*(c+1)+1).log2+1) + ((n+1).log2+1)

theorem capacity (c n : Nat) : 2*((c+1)*(n+1))+1 < 2^(columns c n) := by
  unfold columns
  rw [Nat.pow_add]
  apply Nat.lt_of_le_of_lt _ (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.lt_log2_self (n:=2*(c+1)+1)) (Nat.lt_log2_self (n:=n+1)))
  rw [Nat.add_mul (2*(c+1)) 1, Nat.one_mul, Nat.mul_assoc]
  omega

theorem space (c n : Nat) :
    columns c n + 1 ≤ ((2*(c+1)+1).log2+3)*((n+1).log2+1) := by
  have h := Nat.mul_le_mul_left ((2*(c+1)+1).log2+2) (show 1 ≤ (n+1).log2+1 by omega)
  rw [Nat.mul_one] at h
  rw [show (2*(c+1)+1).log2+3 = ((2*(c+1)+1).log2+2)+1 by omega, Nat.succ_mul]
  unfold columns
  omega

/-- The exact output of an execution is preserved on the tape machine.
This bound covers initialization, reads, arithmetic and output. -/
theorem assemble_exec {p : Cmd} {c : Nat} {w a : List Bool} {u : Regs}
    (run : Exec w ((c+1)*(w.length+1)) p (fun _ => 0) a u) :
    ∃ b, (assemble p c).Exec w (columns c w.length + 1) (empty none) a b := by
  have cap := capacity c w.length
  have h := init_sim (p.bound+7) c (columns c w.length) w (by omega) cap
  have len : w.length+1 ≤ (c+1)*(w.length+1) := by rw [Nat.succ_mul]; omega
  have g := (run.sim (n:=p.bound+7) (by omega) (by omega) (by omega)
    (fun _ => Nat.zero_le _) cap).2
  obtain ⟨k,_,_,_,d⟩ := h.thenDo g 0 (Nat.zero_le _) (by simp) (Nat.zero_le _)
  rw [data_empty] at d
  exact ⟨_,d⟩

/-- A concrete finite transducer for a writer and its fixed coefficient. -/
def machine (p : Writer) (c : Nat) : TM.Code ((Compiler.program p).bound+7) :=
  assemble (Compiler.program p) c

theorem writer_logspace (p : Writer) (c : Nat) :
    TuringLogspace (fun w => p.output w ((c+1)*(w.length+1))) := by
  let r := machine p c
  refine ⟨r.Q,Sym ((Compiler.program p).bound+7),r.small,(Small.bool.fn _).option,
    r.table,r.start,none,(2*(c+1)+1).log2+3,fun w => ?_⟩
  have pos : 1 ≤ (c+1)*(w.length+1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨u,h⟩ := Compiler.program_exec p w pos
  obtain ⟨b,d⟩ := assemble_exec (c:=c) h
  obtain ⟨halts,bound⟩ := Prog.sound d
  exact ⟨halts,fun x hx => Nat.lt_of_lt_of_le (bound x hx) (space c w.length)⟩

end Detector.TM

namespace Detector.Loader

/-- Every writer certified by the register semantics compiles. The
proof uses the syntax of its program and uniqueness of the transcript.
A cardinality bound on arbitrary configurations alone would not suffice. -/
theorem Logspace.to_turing {f : List Bool → List Bool} (h : Logspace f) :
    TM.TuringLogspace f := by
  obtain ⟨p,c,_,h⟩ := h
  have eq : f = fun w => p.output w ((c+1)*(w.length+1)) := by
    funext w
    have pos : 1 ≤ (c+1)*(w.length+1) := Nat.mul_pos (by omega) (by omega)
    exact (h w).1.unique (Execution.runs p w pos)
  rw [eq]
  exact TM.writer_logspace p c

def TapeThree (f : List Bool → CA.Weak.Words) : Prop :=
  TM.TuringLogspace (fun w => (f w).spatial.1) ∧
  TM.TuringLogspace (fun w => (f w).spatial.2.1) ∧
  TM.TuringLogspace (fun w => (f w).spatial.2.2) ∧
  TM.TuringLogspace (fun w => packet (f w).spatial)

theorem Three.to_turing {f : List Bool → CA.Weak.Words} (h : Three f) : TapeThree f :=
  ⟨h.1.to_turing,h.2.1.to_turing,h.2.2.1.to_turing,h.2.2.2.to_turing⟩

theorem tape_compact {n : Nat} (M : Rule54Lean.Tag.Machine (Fin n)) (i : Fin n) :
    TapeThree (fun w => CA.Weak.queueWords (inputSeed M i w)) :=
  (print_compact M i).to_turing

end Detector.Loader
