import LogspaceBits
import LogspaceCounting
import LogspaceCompile
import PrintLayout

/-! The physical printer as a deterministic transducer. Every transition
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

/-- Prefix each data bit by zero and terminate a word with one. -/
def field (xs : List Bool) := xs.flatMap (fun b => [false,b]) ++ [true]

def packet (t : List Bool × List Bool × List Bool) :=
  field t.1 ++ (field t.2.1 ++ field t.2.2)

private def takeField : List Bool → List Bool × List Bool
  | false :: b :: xs => let (a,r) := takeField xs; (b::a,r)
  | true :: xs => ([],xs)
  | _ => ([],[])

private theorem take_field (a b : List Bool) : takeField (field a ++ b) = (a,b) := by
  induction a with
  | nil => rfl
  | cons h a ih =>
    change ((h :: (takeField (field a ++ b)).1), (takeField (field a ++ b)).2) = _
    rw [ih]

def unpack (xs : List Bool) : List Bool × List Bool × List Bool :=
  let (a,ys) := takeField xs
  let (b,zs) := takeField ys
  (a,b,(takeField zs).1)

theorem unpack_packet (t : List Bool × List Bool × List Bool) : unpack (packet t) = t := by
  have endWord (a) : takeField (field a) = (a,[]) := by simpa using take_field a []
  simp only [unpack,packet,take_field,endWord]

private theorem marked {f : List Bool → List Bool} (h : Generates f) :
    Generates (fun w => field (f w)) :=
  (h.expand (fun b => [false,b])).append (Generates.fixed [true])

/-- The three individual outputs in spatial order and a single writer
for their self-delimiting binary serialization. -/
def Three (f : List Bool → CA.Weak.Words) : Prop :=
  Logspace (fun w => (f w).spatial.1) ∧ Logspace (fun w => (f w).spatial.2.1) ∧
  Logspace (fun w => (f w).spatial.2.2) ∧ Logspace (fun w => packet (f w).spatial)

theorem print_compact {n : Nat} (M : Rule54Lean.Tag.Machine (Fin n)) (i : Fin n) :
    Three (fun w => CA.Weak.queueWords (inputSeed M i w)) := by
  obtain ⟨l,m,r⟩ := generates_layout M i CA.Weak.queueWords CA.Weak.PrintLayout.decomposition
  exact ⟨l.printable.logspace,m.printable.logspace,r.printable.logspace,
    ((marked l).append ((marked m).append (marked r))).printable.logspace⟩

end Detector.Loader
