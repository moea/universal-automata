import LogspaceCounting

/-! A deterministic transducer with a read-only endmarked input, a single
semi-infinite work tape and an append-only binary output. The table sees
only the two scanned symbols and the left boundary of the work tape. -/
namespace Detector.TM

def Small (α : Type) : Prop := ∃ l : List α, ∀ x, x ∈ l

namespace Small

variable {α β : Type}

theorem bool : Small Bool := ⟨[false,true],by decide⟩

theorem fin (n : Nat) : Small (Fin n) := ⟨List.finRange n,fun i => List.mem_iff_get.mpr ⟨⟨i.val,by simp⟩,by simp⟩⟩

theorem prod (a : Small α) (b : Small β) : Small (α × β) := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  exact ⟨l.flatMap (fun x => r.map (Prod.mk x)), fun p =>
    List.mem_flatMap.mpr ⟨p.1,hl _,List.mem_map.mpr ⟨p.2,hr _,rfl⟩⟩⟩

theorem sum (a : Small α) (b : Small β) : Small (α ⊕ β) := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  refine ⟨l.map Sum.inl ++ r.map Sum.inr,?_⟩
  rintro (x|y)
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,hl _,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,hr _,rfl⟩))

theorem option (a : Small α) : Small (Option α) := by
  obtain ⟨l,h⟩ := a
  refine ⟨none :: l.map some,?_⟩
  rintro (_|x)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem none (List.mem_map.mpr ⟨x,h _,rfl⟩)

theorem fn (a : Small α) (n : Nat) : Small (Fin n → α) := by
  induction n with
  | zero => exact ⟨[Fin.elim0], fun f =>
      List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩
  | succ n ih =>
    obtain ⟨l,h⟩ := a.prod ih
    let cons (p : α × (Fin n → α)) : Fin (n+1) → α := Fin.cases p.1 p.2
    refine ⟨l.map cons, fun f => List.mem_map.mpr ⟨(f 0,fun i => f i.succ),h _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

end Small

inductive Dir | left | stay | right deriving DecidableEq
inductive Input | left | bit (b : Bool) | right deriving DecidableEq

def read (w : List Bool) (i : Nat) : Input :=
  if i = 0 then .left else
    match w[i-1]? with
    | none => .right
    | some b => .bit b

def Dir.move (d : Dir) (i : Nat) : Nat :=
  match d with
  | .left => i-1
  | .stay => i
  | .right => i+1

structure Data (Γ : Type) where
  input : Nat
  pos : Nat
  tape : Nat → Γ

structure Act (Γ : Type) where
  write : Γ
  work : Dir
  source : Dir
  emit : Option Bool

variable {Γ Q : Type}

def Data.apply (a : Data Γ) (w : List Bool) (u : Act Γ) : Data Γ :=
  ⟨min (u.source.move a.input) (w.length+1), u.work.move a.pos,
    fun j => if j = a.pos then u.write else a.tape j⟩

/-- The Boolean observation distinguishes the work origin.
A missing instruction halts the transducer. -/
abbrev Table (Q Γ : Type) := Q → Input → Bool → Γ → Option (Q × Act Γ)

def step (m : Table Q Γ) (w : List Bool) :
    Q × Data Γ → Option ((Q × Data Γ) × Option Bool) :=
  fun (q,a) => (m q (read w a.input) (decide (a.pos = 0)) (a.tape a.pos)).map
    fun (r,u) => ((r,a.apply w u),u.emit)

def empty (blank : Γ) : Data Γ := ⟨0,0,fun _ => blank⟩

/-- One fixed finite table, alphabet and control work for every input.
The space bound holds at every transition, including termination.
Both read-only endmarkers are accessible even on the empty word. -/
def TuringLogspace (f : List Bool → List Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Small Q) (_ : Small Γ) (m : Table Q Γ) (q : Q) (blank : Γ) (C : Nat),
    ∀ w : List Bool,
      Transducer.Runs (step m w) (q,empty blank) (f w) ∧
      ∀ a, Transducer.Reaches (step m w) (q,empty blank) a → a.2.pos < C*((w.length+1).log2+1)

end Detector.TM
