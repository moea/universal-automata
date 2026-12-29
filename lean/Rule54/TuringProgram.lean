import Turing

/-! A subroutine is a finite transition table with an entry state.
Drive records the output and bounds the work head even between calls. -/
namespace Detector.TM

structure Prog (Γ : Type) where
  Q : Type
  small : Small Q
  table : Table Q Γ
  start : Q

variable {Γ Q : Type}

inductive Drive (m : Table Q Γ) (w : List Bool) (L : Nat) :
    Q → Data Γ → List Bool → Data Γ → Prop
  | stop {q : Q} {a : Data Γ} : a.pos < L →
      m q (read w a.input) (decide (a.pos = 0)) (a.tape a.pos) = none →
      Drive m w L q a [] a
  | step {q : Q} {a : Data Γ} {q' u out b} : a.pos < L →
      m q (read w a.input) (decide (a.pos = 0)) (a.tape a.pos) = some (q',u) →
      Drive m w L q' (a.apply w u) out b → Drive m w L q a (u.emit.toList ++ out) b

abbrev Prog.Exec (p : Prog Γ) (w : List Bool) (L : Nat) := Drive p.table w L p.start

abbrev Regs := Nat → Nat
def put (v : Regs) (i a : Nat) : Regs := fun j => if j = i then a else v j

inductive Op where
  | zero | one | copy (x : Nat)
  | add (x y : Nat) | sub (x y : Nat) | band (x y : Nat) | lt (x y : Nat)

def Op.eval (op : Op) (v : Regs) : Nat :=
  match op with
  | .zero => 0
  | .one => 1
  | .copy x => v x
  | .add x y => v x + v y
  | .sub x y => v x - v y
  | .band x y => v x &&& v y
  | .lt x y => (decide (v x < v y)).toNat

def Op.bound : Op → Nat
  | .zero | .one => 0
  | .copy x => x
  | .add x y | .sub x y | .band x y | .lt x y => max x y

def Op.valid (op : Op) (v : Regs) : Prop :=
  match op with
  | .sub x y => v y ≤ v x
  | _ => True

end Detector.TM
