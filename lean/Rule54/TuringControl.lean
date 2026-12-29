import TuringProgram

/-! Finite-control sequencing, tests and iteration. Every transfer of
control costs one ordinary silent step with the work head stationary.
Tests depend only on the scanned symbols. -/
namespace Detector.TM.Prog

variable {Γ Q R : Type}

def skip : Prog Γ := ⟨Fin 1,Small.fin 1,fun _ _ _ _ => none,0⟩

private def go (r : R) (g : Γ) : Option (R × Act Γ) :=
  some (r,⟨g,.stay,.stay,none⟩)

private def tag (f : Q → R) (exit : Option R) (g : Γ) :
    Option (Q × Act Γ) → Option (R × Act Γ)
  | some (q,u) => some (f q,u)
  | none => exit.bind (fun r => go r g)

def seq (p q : Prog Γ) : Prog Γ where
  Q := p.Q ⊕ q.Q
  small := p.small.sum q.small
  table s i b g := match s with
    | .inl r => tag Sum.inl (some (.inr q.start)) g (p.table r i b g)
    | .inr r => tag Sum.inr none g (q.table r i b g)
  start := .inl p.start

def branch (test : Input → Γ → Bool) (p q : Prog Γ) : Prog Γ where
  Q := Option (p.Q ⊕ q.Q)
  small := (p.small.sum q.small).option
  table s i b g := match s with
    | none => go (if test i g then some (.inl p.start) else some (.inr q.start)) g
    | some (.inl r) => tag (fun x => some (.inl x)) none g (p.table r i b g)
    | some (.inr r) => tag (fun x => some (.inr x)) none g (q.table r i b g)
  start := none

def loop (test : Input → Γ → Bool) (p : Prog Γ) : Prog Γ where
  Q := Option p.Q
  small := p.small.option
  table s i b g := match s with
    | none => if test i g then go (some p.start) g else none
    | some r => tag some (some none) g (p.table r i b g)
  start := none

def io (d : Dir) (e : Option Bool) : Prog Γ where
  Q := Bool
  small := Small.bool
  table s _ _ g := if s then none else some (true,⟨g,.stay,d,e⟩)
  start := false

variable {w x y : List Bool} {L : Nat} {a b c : Data Γ}
  {p q : Prog Γ} {test : Input → Γ → Bool} {d : Dir} {e : Option Bool}

theorem skip_exec (hp : a.pos < L) : (skip : Prog Γ).Exec w L a [] a := .stop hp rfl

private theorem written (d : Dir) (e : Option Bool) (w : List Bool) (a : Data Γ) :
    a.apply w ⟨a.tape a.pos,.stay,d,e⟩ = {a with input := min (d.move a.input) (w.length+1)} := by
  have same : (fun j => if j = a.pos then a.tape a.pos else a.tape j) = a.tape := by
    funext j
    split <;> simp_all
  simp only [Data.apply,Dir.move,same]

theorem io_exec (hp : a.pos < L) :
    (io d e).Exec w L a e.toList {a with input := min (d.move a.input) (w.length+1)} := by
  rw [← List.append_nil e.toList]
  refine .step (q' := true) (u := ⟨a.tape a.pos,.stay,d,e⟩) hp rfl ?_
  rw [written]
  exact .stop hp rfl

variable {m : Table Q Γ} {n : Table R Γ} {u : Q} {r s : R}

private theorem transfer (hi : a.input ≤ w.length+1)
    (t : n r (read w a.input) (decide (a.pos = 0)) (a.tape a.pos) = go s (a.tape a.pos))
    (h : Drive n w L s a x b) : Drive n w L r a x b := by
  have hp : a.pos < L := by cases h <;> assumption
  refine .step (q' := s) (u := ⟨a.tape a.pos,.stay,.stay,none⟩) (out := x) hp t ?_
  rw [written, show Dir.stay.move a.input = a.input from rfl,Nat.min_eq_left hi]
  exact h

private theorem tail (f : Q → R) (h : Drive m w L u a x b)
    (rel : ∀ r i b g, n (f r) i b g = tag f none g (m r i b g)) :
    Drive n w L (f u) a x b := by
  induction h with
  | stop hp t => exact .stop hp (by rw [rel,t]; rfl)
  | step hp t _ ih => exact .step hp (by rw [rel,t]; rfl) ih

private theorem bind (f : Q → R) (hi : a.input ≤ w.length+1)
    (h : Drive m w L u a x b) (g : Drive n w L s b y c)
    (rel : ∀ r i b g, n (f r) i b g = tag f (some s) g (m r i b g)) :
    Drive n w L (f u) a (x ++ y) c := by
  induction h with
  | stop hp t => exact transfer hi (by rw [rel,t]; rfl) g
  | step hp t _ ih =>
    rw [List.append_assoc]
    exact .step hp (by rw [rel,t]; rfl) (ih (Nat.min_le_right _ _) g)

theorem seq_exec (hi : a.input ≤ w.length+1)
    (h : p.Exec w L a x b) (g : q.Exec w L b y c) :
    (seq p q).Exec w L a (x++y) c :=
  bind Sum.inl hi h (tail Sum.inr g (fun _ _ _ _ => rfl)) (fun _ _ _ _ => rfl)

theorem yes_exec (hi : a.input ≤ w.length+1)
    (ht : test (read w a.input) (a.tape a.pos) = true) (h : p.Exec w L a x b) :
    (branch test p q).Exec w L a x b := by
  apply transfer (s := some (.inl p.start)) hi
  · simp [branch,ht]
  · exact tail (n := (branch test p q).table) (fun j => some (Sum.inl j)) h (fun _ _ _ _ => rfl)

theorem no_exec (hi : a.input ≤ w.length+1)
    (ht : test (read w a.input) (a.tape a.pos) = false) (h : q.Exec w L a x b) :
    (branch test p q).Exec w L a x b := by
  apply transfer (s := some (.inr q.start)) hi
  · simp [branch,ht]
  · exact tail (n := (branch test p q).table) (fun j => some (Sum.inr j)) h (fun _ _ _ _ => rfl)

theorem done_exec (hp : a.pos < L) (ht : test (read w a.input) (a.tape a.pos) = false) :
    (loop test p).Exec w L a [] a := .stop hp (by simp [loop,ht])

theorem more_exec (hi : a.input ≤ w.length+1)
    (ht : test (read w a.input) (a.tape a.pos) = true)
    (h : p.Exec w L a x b) (g : (loop test p).Exec w L b y c) :
    (loop test p).Exec w L a (x++y) c := by
  apply transfer (s := some p.start) hi
  · simp [loop,ht]
  · exact bind some hi h g (fun _ _ _ _ => rfl)

/-- Recompute the predicate before each pass, including the first.
The last step of the guard hands control to the loop body on true. -/
def whileTest (guard : Prog Γ) (test : Input → Γ → Bool) (p : Prog Γ) : Prog Γ where
  Q := guard.Q ⊕ p.Q
  small := guard.small.sum p.small
  table s i b g := match s with
    | .inl r => tag Sum.inl (if test i g then some (.inr p.start) else none) g (guard.table r i b g)
    | .inr r => tag Sum.inr (some (.inl guard.start)) g (p.table r i b g)
  start := .inl guard.start

variable {guard : Prog Γ}

/-- A guard can move either head. Its final scanned symbols determine
the next state, and the final input position is still within bounds. -/
private theorem guard_exec {j : guard.Q} (hi : a.input ≤ w.length+1)
    (g : Drive guard.table w L j a x b)
    (last : b.input ≤ w.length+1 → b.pos < L →
      if test (read w b.input) (b.tape b.pos) then
        Drive (whileTest guard test p).table w L (.inr p.start) b y c
      else y = [] ∧ b = c) :
    Drive (whileTest guard test p).table w L (.inl j) a (x++y) c := by
  induction g with
  | @stop j b hp t =>
    specialize last hi hp
    cases ht : test (read w b.input) (b.tape b.pos) with
    | false =>
      simp only [ht,Bool.false_eq_true,if_false] at last
      obtain ⟨rfl,rfl⟩ := last
      exact .stop hp (by simp [whileTest,t,ht,tag])
    | true =>
      simp only [ht,if_true] at last
      exact transfer hi (by simp [whileTest,t,ht,tag]) last
  | @step j a j' u _ _ hp t _ ih =>
    rw [List.append_assoc]
    exact .step (q' := .inl j') (u := u) hp (by simp [whileTest,t,tag]) (ih (Nat.min_le_right _ _) last)

theorem whileTest_done (hi : a.input ≤ w.length+1) (g : guard.Exec w L a [] b)
    (ht : test (read w b.input) (b.tape b.pos) = false) :
    (whileTest guard test p).Exec w L a [] b :=
  guard_exec (y := []) hi g (fun _ _ => by simp [ht])

theorem whileTest_more {d : Data Γ} (hi : a.input ≤ w.length+1)
    (g : guard.Exec w L a [] b) (ht : test (read w b.input) (b.tape b.pos) = true)
    (h : p.Exec w L b x c) (k : (whileTest guard test p).Exec w L c y d) :
    (whileTest guard test p).Exec w L a (x++y) d := by
  refine guard_exec (y := x++y) hi g ?_
  intro hb _
  rw [if_pos ht]
  exact bind Sum.inr hb h k (fun _ _ _ _ => rfl)

open Transducer

private theorem runs (h : Drive m w L u a x b) : Runs (step m w) (u,a) x := by
  induction h with
  | stop _ t => exact .halt (by simp [step,t])
  | step _ t _ ih => exact .step (by simp [step,t]) ih

private theorem safe {z z' : Q × Data Γ}
    (h : Drive m w L z.1 z.2 x b) (r : Reaches (step m w) z z') :
    ∃ y, Drive m w L z'.1 z'.2 y b := by
  induction r with
  | refl => exact ⟨_,h⟩
  | @step a _ e _ next ih =>
    obtain ⟨_,tail⟩ := ih
    rcases a with ⟨q,d⟩
    cases tail with
    | stop _ t => simp [step,t] at next
    | step _ t rem =>
      simp [step,t] at next
      obtain ⟨rfl,rfl⟩ := next
      exact ⟨_,rem⟩

theorem sound (h : p.Exec w L a x b) :
    Runs (step p.table w) (p.start,a) x ∧
    ∀ z, Reaches (step p.table w) (p.start,a) z → z.2.pos < L := by
  refine ⟨runs h,fun z r => ?_⟩
  obtain ⟨_,h'⟩ := safe h r
  cases h' <;> assumption

end Detector.TM.Prog
