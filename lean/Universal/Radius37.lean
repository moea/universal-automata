import Universal.Radius42

/-!
The three updates of `Radius42` can share states. A symbol is a special
triple, and a triple with west field zero (except the zero triple itself)
is a special five-tuple. The cross determines which update to apply.
-/
namespace CA.Radius37
open Radius42

variable {n : Nat}

/-- For q = n + 2 keep all five-tuples, a separate zero triple, and
the triples with nonzero west field. -/
abbrev State (n : Nat) := Five (n+2) ⊕ (Fin 1 ⊕ Fin (n+1) × Fin (n+2) × Fin (n+2))

def alphabet (n : Nat) : Coded (State n) :=
  let a := Coded.fin (n+2)
  let t := a.prod (a.prod a)
  (a.prod (a.prod t)).sum ((Coded.fin 1).sum ((Coded.fin (n+1)).prod (a.prod a)))

theorem size (n : Nat) :
    (alphabet n).m = (n+2)^5 + (n+1)*(n+2)^2 + 1 := by
  simp only [alphabet, Coded.fin, Coded.sum, Coded.prod, Nat.pow_succ, Nat.pow_zero,
    Nat.one_mul, Nat.mul_assoc]
  omega

/-- The raw symbol z uses the triple (1,0,z). -/
def raw (z : Fin (n+2)) : State n := .inr (.inr (0,0,z))

def put (p : Triple (n+2)) : State n :=
  Fin.cases
    (if p.2 = (0,0) then .inr (.inl 0) else .inl (0,p.2.1,p.2.2,0,0))
    (fun w => .inr (.inr (w,p.2))) p.1

def read : State n → Triple (n+2)
  | .inl (a,b,c,_,_) => (a,b,c)
  | .inr (.inl _) => (0,0,0)
  | .inr (.inr (x,y,z)) => (x.succ,y,z)

def wide : State n → Bool
  | .inl _ => true
  | .inr _ => false

def readFive : State n → Five (n+2)
  | .inl p => p
  | .inr _ => (0,0,0,0,0)

@[simp] theorem read_put (p : Triple (n+2)) : read (put p) = p := by
  obtain ⟨w,t⟩ := p
  cases w using Fin.cases with
  | zero => by_cases h : t = (0,0) <;> simp [put, h, read]
  | succ => rfl

theorem wide_put {p : Triple (n+2)} (h : wide (put p) = true) :
    p.1 = 0 ∧ p.2 ≠ (0,0) := by
  obtain ⟨w,t⟩ := p
  cases w using Fin.cases with
  | zero => by_cases ht : t = (0,0) <;> simp [put, ht, wide] at *
  | succ => contradiction

def update (B : Automaton (Fin (n+2))) (o w e u d : State n) : State n :=
  if wide w ∧ wide e ∧ wide u ∧ wide d ∧ wide o then
    raw (B.rule fun i => decode (readFive o) (readFive w) (readFive e) (readFive u)
      (readFive d) (B.nbhd.get i))
  else if (read w).2.1 = (read e).1 then
    .inl (two (read o) (read w) (read e) (read u) (read d))
  else put (one (read w).2.2 (read e).2.2 (read u).2.2 (read d).2.2)

/-- If all neighbours used shared triples, the west neighbour's last
two fields would vanish. But the zero triple has its own state. -/
theorem middle (B : Automaton (Fin (n+2))) (o w e u d : Triple (n+2))
    (h1 : w.2.1 = e.1) (h2 : w.2.2 = u.1 + d.1) :
    update B (put o) (put w) (put e) (put u) (put d) = .inl (two o w e u d) := by
  unfold update
  split
  · rename_i h
    obtain ⟨hw,he,hu,hd,_⟩ := h
    exfalso
    apply (wide_put hw).2
    exact Prod.ext (h1.trans (wide_put he).1)
      (by simp [h2, (wide_put hu).1, (wide_put hd).1])
  · simp only [read_put, h1, ite_true]

theorem simulation (B : Automaton (Fin (n+2)))
    (small : ∀ p ∈ B.nbhd, p.1.natAbs + p.2.natAbs ≤ 3) :
    Runs (VN (update B)).step B.step 1 3 := by
  refine runs_of_phases B small (update B) raw put Sum.inl ?_ ?_ (middle B) ?_
  · intro s t e
    simpa [raw] using e
  · intros
    simp [update, raw, wide, read]
  · intros
    rfl

/-- Empty and singleton alphabets need no records. -/
def stateCount (q : Nat) := if q ≤ 1 then q else q^5 + (q-1)*q^2 + 1

/-- Side one, three steps, allowing repetitions in the neighbourhood list. -/
theorem bound {q : Nat} (B : Automaton (Fin q))
    (small : ∀ p ∈ B.nbhd, p.1.natAbs + p.2.natAbs ≤ 3) :
    let S := Fin (stateCount q)
    ∃ f : S → S → S → S → S → S, Runs (VN f).step B.step 1 3 := by
  by_cases h : q ≤ 1
  · rw [stateCount, ite_eq_left h]
    refine ⟨fun o _ _ _ _ => o, Runs.cellwise id (fun _ _ e => e) 3 (by decide) ?_⟩
    intro c
    funext x y
    apply Fin.ext
    omega
  · obtain ⟨n,rfl⟩ : ∃ n, q = n + 2 := ⟨q-2, by omega⟩
    rw [stateCount, ite_eq_right h, show n+2-1 = n+1 by omega, ← size]
    let a := alphabet n
    exact ⟨a.lift (update B), (a.runs _).trans (simulation B small)⟩

theorem binary (B : Automaton (Fin 2))
    (small : ∀ p ∈ B.nbhd, p.1.natAbs + p.2.natAbs ≤ 3) :
    ∃ f : Fin 37 → Fin 37 → Fin 37 → Fin 37 → Fin 37 → Fin 37,
      Runs (VN f).step B.step 1 3 := bound B small

#print axioms bound
#print axioms binary
end CA.Radius37
