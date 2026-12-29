import TuringProgram
import LogspaceRegisters

/-! Structured control with static register addresses. Commands can look
up input bits and compute with bounded naturals. Their implementation
on the single work tape is proved separately. -/
namespace Detector.TM
open Loader

inductive Val where
  | lit (k : Nat) | copy (x : Nat) | size | read (x : Nat)
  | table (t : List Bool) (x : Nat) | round (x : Nat)
  | add (x y : Nat) | sub (x y : Nat) | band (x y : Nat)

def Val.eval (w : List Bool) (B : Nat) (v : Regs) : Val → Nat
  | .lit k => min B k
  | .copy x => v x
  | .size => min B w.length
  | .read x => (digit w (v x)).toNat
  | .table t x => (digit t (v x)).toNat
  | .round x => min B (roundUp (v x))
  | .add x y => min B (v x + v y)
  | .sub x y => v x - v y
  | .band x y => v x &&& v y

inductive Cmd where
  | skip | set (d : Nat) (e : Val) | seq (p q : Cmd)
  | branch (x y : Nat) (p q : Cmd) | loop (x y : Nat) (body : Cmd)
  | emit (x : Nat)

inductive Exec (w : List Bool) (B : Nat) : Cmd → Regs → List Bool → Regs → Prop
  | skip {v} : Exec w B .skip v [] v
  | set {d e v} : Exec w B (.set d e) v [] (put v d (e.eval w B v))
  | seq {p q v a u b t} : Exec w B p v a u → Exec w B q u b t →
      Exec w B (.seq p q) v (a ++ b) t
  | yes {x y p q v a u} : v x < v y → Exec w B p v a u → Exec w B (.branch x y p q) v a u
  | no {x y p q v a u} : ¬v x < v y → Exec w B q v a u → Exec w B (.branch x y p q) v a u
  | done {x y p v} : ¬v x < v y → Exec w B (.loop x y p) v [] v
  | more {x y p v a u b t} : v x < v y → Exec w B p v a u → Exec w B (.loop x y p) u b t →
      Exec w B (.loop x y p) v (a ++ b) t
  | emit {x v} : Exec w B (.emit x) v [v x == 1] v

end Detector.TM
