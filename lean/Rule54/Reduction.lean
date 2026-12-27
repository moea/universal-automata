import Observation
import Universal.Rule110
import Program

/-! An effective reduction in the sense of Definition 2. An encoder is
either the concrete Rule 54 compiler or a finite register program. In
particular no arbitrary function from instances to rows is quantified over. -/
namespace CA.Weak
open Rule54Lean SourceMachine U15Universal
open Detector.Program (bank)

structure Instance where
  n : Nat
  machine : Tag.Machine (Fin n)
  state : Fin n
  tape : Tape

def Instance.halts (z : Instance) : Prop :=
  ∃ k, Tag.StopsIn (sourceStep z.machine) k (z.state,z.tape)

/-- Finite input interface. After the six header entries come the two
tape words, nearest cell first, and the table in state/bit order.
Zero codes a missing instruction. -/
def Instance.arg (z : Instance) (i : Nat) : Nat :=
  let a := z.tape.left
  let b := z.tape.right
  let k := i - 6 - a.length - b.length
  match i with
  | 0 => z.n
  | 1 => z.state.val
  | 2 => z.tape.head.toNat
  | 3 => a.length
  | 4 => b.length
  | 5 => 2*z.n
  | _ =>
    if i-6 < a.length then (a.getD (i-6) false).toNat
    else if i-6-a.length < b.length then (b.getD (i-6-a.length) false).toNat
    else if h : k/2 < z.n then
      match z.machine ⟨k/2,h⟩ (k%2 == 1) with
      | none => 0
      | some u => 1 + 4*u.next.val + 2*u.write.toNat + (if u.dir == .right then 1 else 0)
    else 0

/-- A finite counter program with a read-only input. Missing instructions
halt. Registers start at zero. A read uses the index held in register i. -/
inductive Op where
  | inc (r : Nat)
  | dec (r ifZero ifPositive : Nat)
  | read (r i : Nat)

abbrev Code := List Op
abbrev Registers := Nat → Nat

def put (v : Registers) (i b : Nat) : Registers := fun j => if i = j then b else v j

def tick (p : Code) (z : Instance) (s : Nat × Registers) : Nat × Registers :=
  let (ip,v) := s
  match p[ip]? with
  | none => s
  | some (.inc r) => (ip+1, put v r (v r+1))
  | some (.dec r a b) => if v r = 0 then (a,v) else (b,put v r (v r-1))
  | some (.read r i) => (ip+1,put v r (z.arg (v i)))

/-- Output registers 0 through 2 give lengths (periods minus one),
3 through 5 hold packed words, low bit first. -/
def run (p : Code) (z : Instance) (t : Nat) : Option Words :=
  let (ip,v) := iter (tick p z) t (0,fun _ => 0)
  if ip < p.length then none else
    some ⟨v 0,v 1,v 2,fun i => (v 3).testBit i.val,
      fun i => (v 4).testBit i.val,fun i => (v 5).testBit i.val⟩

/-- Cook's spatial word, in increasing order of source coordinates. -/
def word (j : Fin 14) : Bool :=
  [false,true,true,false,true,false,false,true,true,false,true,false,false,false].getD j.val false

def occurs (a : Int → Bool) : Prop :=
  ∃ (k : Nat) (i : Int), ∀ j : Fin 14, iter rule110 k a (i+j.val) = word j

/-- The only external premise. The program terminates on *every* input,
including machines that never halt. -/
def Cook : Prop :=
  ∃ p : Code, ∀ z : Instance, (∃ t a, run p z t = some a) ∧
    ∀ t a, run p z t = some a → (z.halts ↔ occurs a.read)

/-- Store only one period of each tail, plus the finite middle of the
actual Rule 54 input. The huge periods are accessed by index. -/
def queueWords (u : List Bool) : Words :=
  let a := Layout.bit bank.cycle u
  let m := (4*(((u.length:Int)+1)*Layout.P)-4).toNat
  ⟨(4*(bank.offset 396 * Layout.P)).toNat-1,m,(4*Layout.P).toNat-1,
    fun j => a (3-j.val),fun j => a (4+j.val),fun j => a (4+(m:Int)+j.val)⟩

inductive Encoder where
  | counter (p : Code)
  | queue

def Encoder.output (e : Encoder) (z : Instance) (t : Nat) : Option Words :=
  match e with
  | .counter p => run p z t
  | .queue => some (queueWords (Detector.input z.machine (z.state,z.tape)))

/-- A sufficient witness for weak computational universality. Only the
finite three-word description varies with the input. The budget bounds the
counter program alone. The queue branch returns its explicit finite
description for every budget, including zero.
Neither branch uses the budget as an observation time. -/
def Universal (r : Rule) : Prop :=
  ∃ (e : Encoder) (s : Stamp) (a : Test), ∀ z : Instance,
    (∃ t w, e.output z t = some w) ∧
    ∀ t w, e.output z t = some w → (z.halts ↔ a.onGrid r (s.paint w.read))

theorem Universal.exchange {r : Rule} (h : Universal r) : Universal r.exch := by
  obtain ⟨e,s,a,h⟩ := h
  exact ⟨e,s.flip,a.flip,fun z => ⟨(h z).1,fun t w hw =>
    ((h z).2 t w hw).trans ((a.hit_iff_grid _ _).symm.trans
      ((a.exchange r s w.read).trans (a.flip.hit_iff_grid _ _)))⟩⟩

theorem of_cook {r : Rule} (cook : Cook) (s : Stamp) (a : Test)
    (h : ∀ row, occurs row ↔ a.hit r (s.paint row)) : Universal r := by
  obtain ⟨p,hp⟩ := cook
  exact ⟨.counter p,s,a,fun z => ⟨(hp z).1,fun t w hw =>
    ((hp z).2 t w hw).trans ((h _).trans (a.hit_iff_grid _ _))⟩⟩

end CA.Weak
