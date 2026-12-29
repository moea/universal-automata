import SerialCompact

/-! A concrete register for all control state at the single-diagonal port.
    Mixed-radix packing bounds storage only. It makes no claim about how
    many gates implement the next-state function or their layout. -/
namespace Stream15.Serial
open Rule54Lean Tag SourceMachine NoLast

private structure Code (α : Type) (n : Nat) where
  put : α → Nat
  get : Nat → α
  bound : ∀ x, put x < n
  read : ∀ x, get (put x) = x

namespace Code
variable {α β : Type} {n m : Nat}

private def via (a : Code α n) (f : β → α) (g : α → β) (e : ∀ b, g (f b) = b) :
    Code β n where
  put x := a.put (f x)
  get i := g (a.get i)
  bound x := a.bound _
  read x := by rw [a.read,e]

private def pair (a : Code α n) (b : Code β m) : Code (α × β) (n*m) where
  put x := n*b.put x.2 + a.put x.1
  get i := (a.get (i%n), b.get (i/n))
  bound x := by
    have h := Nat.mul_le_mul_left n (b.bound x.2)
    rw [Nat.mul_succ] at h
    have := a.bound x.1
    omega
  read x := by
    have h := a.bound x.1
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt h,Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt h,Nat.add_zero,a.read,b.read]

private def union (a : Code α n) (b : Code β m) : Code (α ⊕ β) (n+m) where
  put := Sum.elim a.put (fun x => n+b.put x)
  get i := if i<n then .inl (a.get i) else .inr (b.get (i-n))
  bound x := by
    cases x with
    | inl x => have := a.bound x; simp only [Sum.elim_inl]; omega
    | inr x => have := b.bound x; simp only [Sum.elim_inr]; omega
  read x := by
    cases x with
    | inl x => simp [a.bound x,a.read]
    | inr x => simp [b.read]

private def index (n : Nat) : Code (Fin (n+1)) (n+1) where
  put x := x.val
  get i := ⟨i%(n+1),Nat.mod_lt _ (by omega)⟩
  bound x := x.isLt
  read x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

private def one : Code Unit 1 := ⟨fun _ => 0,fun _ => (),fun _ => Nat.zero_lt_one,fun _ => rfl⟩
private def flag : Code Bool 2 :=
  ⟨Bool.toNat,fun i => decide (i=1),fun x => by cases x <;> decide,fun x => by cases x <;> rfl⟩
private def dir : Code Dir 2 :=
  flag.via (fun d => decide (d=.right)) (fun b => if b then .right else .left)
    (fun d => by cases d <;> rfl)
private def mode : Code NoLast.Mode 10 :=
  (flag.union ((flag.pair flag).union (flag.union (one.union one)))).via
    (fun | .wait w => .inl w | .run w p => .inr (.inl (w,p))
         | .tail w => .inr (.inr (.inl w))
         | .pad => .inr (.inr (.inr (.inl ())))
         | .done => .inr (.inr (.inr (.inr ()))))
    (fun | .inl w => .wait w | .inr (.inl (w,p)) => .run w p
         | .inr (.inr (.inl w)) => .tail w
         | .inr (.inr (.inr (.inl _))) => .pad
         | .inr (.inr (.inr (.inr _))) => .done)
    (fun x => by cases x <;> rfl)
private def token : Code Token 5 :=
  (one.union (flag.pair flag)).via
    (fun | none => .inl () | some p => .inr p)
    (fun | .inl _ => none | .inr p => some p) (fun x => by cases x <;> rfl)
private def phase : Code Phase 7 :=
  (one.union (flag.union (flag.pair flag))).via
    (fun | .valid => .inl () | .left v => .inr (.inl v) | .right v x => .inr (.inr (v,x)))
    (fun | .inl _ => .valid | .inr (.inl v) => .left v | .inr (.inr (v,x)) => .right v x)
    (fun x => by cases x <;> rfl)

private def core : Code Circuit 21091 :=
  let q := index 14
  let seek := q.pair (dir.pair flag)
  let busy := q.pair (dir.pair (flag.pair (mode.pair (token.pair phase))))
  (one.union (seek.union (busy.union (q.pair flag)))).via
    (fun | .stop => .inl ()
         | .seek i d w => .inr (.inl (i,d,w))
         | .busy i d b m o p => .inr (.inr (.inl (i,d,b,m,o,p)))
         | .done i b => .inr (.inr (.inr (i,b))))
    (fun | .inl _ => .stop
         | .inr (.inl (i,d,w)) => .seek i d w
         | .inr (.inr (.inl (i,d,b,m,o,p))) => .busy i d b m o p
         | .inr (.inr (.inr (i,b))) => .done i b)
    (fun x => by cases x <;> rfl)

private def pipe : Code (Fin 5 → Bool) 32 :=
  (flag.pair (flag.pair (flag.pair (flag.pair flag)))).via
    (fun p => (p 0,p 1,p 2,p 3,p 4))
    (fun (a,b,c,d,e) i => match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e)
    (fun p => by
      funext i
      have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      rcases this with h|h|h|h|h <;> rw [h] <;> rfl)

private def device : Code Device 210572544 :=
  ((index 11).pair (flag.pair (core.pair ((index 12).pair pipe)))).via
    (fun d => (d.timer.phase,d.timer.enabled,d.core,d.wait,d.pending))
    (fun (p,b,s,w,t) => ⟨⟨p,b⟩,s,w,t⟩)
    (fun _ => rfl)
end Code

abbrev Register := Fin (2^28)

def pack (s : Device) : Register :=
  ⟨Code.device.put s, Nat.lt_trans (Code.device.bound s) (by decide)⟩

def unpackRegister (i : Register) := Code.device.get i.val

def update (i : Register) (enable raw : Bool) : Register :=
  pack ((unpackRegister i).step enable raw)

theorem register (s : Device) (enable raw : Bool) :
    unpackRegister (pack s) = s ∧
    update (pack s) enable raw = pack (s.step enable raw) := by
  have h : unpackRegister (pack s) = s := Code.device.read s
  exact ⟨h,by rw [update,h]⟩

#print axioms register
end Stream15.Serial
