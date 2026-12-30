import Rule54Lean.U15Universal

/-! Finite inputs shared by the finite-start and planar reductions. -/
namespace CA.Weak
open Rule54Lean SourceMachine U15Universal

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

end CA.Weak
