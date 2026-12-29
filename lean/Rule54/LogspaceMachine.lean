import LogspaceBits
import LogspaceLower
import TuringLogspace

/-! An independent register execution of the physical printer. Every transition
emits at most one bit, the program is independent of the input and the
complete reachable configurations admit logarithmic encodings. -/
namespace Detector.Loader
open Transducer

namespace Execution
variable {B D : Nat} {w out : List Bool} {a b : State B}

/-- An empty stack halts. Only the output port observes the emitted bit. -/
def action (w : List Bool) (a : State B) : Option (State B × Option Bool) :=
  if a.1.isEmpty then none else some ((tick w a).1,(tick w a).2.head?)

private theorem serial (w : List Bool) (a : State B) :
    (tick w a).2.head?.toList = (tick w a).2 := by
  rcases a with ⟨_|⟨f,s⟩,r⟩
  · rfl
  cases f <;> simp only [tick] <;> first | rfl | split <;> rfl

theorem Trace.finish (h : Trace w B D a out b) {rest : List Bool}
    (g : Runs (action w) b rest) : Runs (action w) a (out ++ rest) := by
  induction h generalizing rest with
  | trans _ _ ih ig =>
    rw [List.append_assoc]
    exact ih (ig g)
  | @one a b out _ e =>
    by_cases empty : a.1.isEmpty
    · rcases a with ⟨_|_,r⟩
      · simp only [tick,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        exact g
      · simp at empty
    have step : action w a = some (b,out.head?) := by simp [action,empty,e]
    have one := serial w a
    rw [e] at one
    change out.head?.toList = out at one
    exact one ▸ Runs.step step g

theorem runs (p : Writer) (w : List Bool) (hB : 1 ≤ B) :
    Runs (action w) (initial p B) (p.output w B) := by
  obtain ⟨r,h⟩ := writes p w hB
  simpa using h.finish (rest := []) (.halt rfl)

theorem reachable {p : Writer} (hB : 1 ≤ B) (h : Reaches (action w) (initial p B) a) :
    Live p w B a := by
  induction h with
  | refl => exact .inl rfl
  | @step b c e _ step ih =>
    have fit := live_bound hB ih
    simp only [action] at step
    split at step
    · contradiction
    have eq : (tick w b).1 = c := congrArg Prod.fst (Option.some.inj step)
    have next : Trace w B (frames p) b (tick w b).2 c := .one fit (Prod.ext eq rfl)
    right
    rcases ih with rfl | ⟨o,h⟩
    · exact ⟨_,next⟩
    · exact ⟨_,h.trans next⟩

end Execution

open Execution

/-- One fixed writer and one linear register limit for every input.
The bit budget includes the program labels, saved values and loop state.
The output is excluded and is never read. -/
def Logspace (f : List Bool → List Bool) : Prop :=
  ∃ (p : Writer) (c C : Nat), ∀ w : List Bool,
    let B := (c+1)*(w.length+1)
    let step := @action B w
    Runs step (initial p B) (f w) ∧
    Bounded step (initial p B) (2^(C*((w.length+1).log2+1)))

theorem Printable.logspace {f : List Bool → List Bool} (h : Printable f) : Logspace f := by
  obtain ⟨p,c,h⟩ := h
  obtain ⟨C,bits⟩ := encoded_states p c
  refine ⟨p,c,C,fun w => ?_⟩
  let B := (c+1)*(w.length+1)
  have pos : 1 ≤ B := Nat.mul_pos (by omega) (by omega)
  have enough : c*(w.length+1) ≤ B := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨code,inj⟩ := bits w
  exact ⟨h w B enough pos ▸ runs p w pos,code,fun x y hx hy =>
    inj x y (reachable pos hx) (reachable pos hy)⟩

def Three := PrintsThree Logspace

theorem print_compact {n : Nat} (M : Rule54Lean.Tag.Machine (Fin n)) (i : Fin n) :
    Three (fun w => CA.Weak.queueWords (inputSeed M i w)) :=
  (printable_compact M i).map Printable.logspace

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

theorem Three.to_turing {f : List Bool → CA.Weak.Words} (h : Three f) : TapeThree f :=
  PrintsThree.map h Logspace.to_turing

end Detector.Loader

namespace Detector.InputSize
open Rule54Lean Rule54 SourceMachine U15Universal
open Detector.Program (bank)

/-- In particular no writer in the model used by the compact loader
can print even the middle of the original starting rows. -/
theorem not_logspace {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n)
    (f : List Bool → List Bool)
    (presents : ∀ w, ∃ x y p q : Int,
      LeftPeriodic (Layout.bit bank.cycle (input M (i,Loader.inputTape w))) x p ∧
      RightPeriodic (Layout.bit bank.cycle (input M (i,Loader.inputTape w))) y q ∧
      (y-x-1).toNat ≤ (f w).length) : ¬Loader.Logspace f := by
  rintro ⟨writer,c,C,h⟩
  obtain ⟨w,short⟩ := no_small_printer M i C
  obtain ⟨x,y,p,q,l,r,enough⟩ := presents w
  exact Nat.not_lt_of_ge enough (short x y p q l r _ _ _ _ (h w).1 (h w).2)

end Detector.InputSize
