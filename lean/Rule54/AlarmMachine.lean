import Reduction
import Rule54Lean.UniversalCheckpoint
import Universal.Radius

/-! A row over 32 symbols simulates the fixed 15-state interpreter.
A missing instruction triggers once, then removes the only head. -/
namespace CA.Weak.AlarmMachine
open Rule54Lean SourceMachine NW U15Interpreter UniversalCheckpoint

abbrev Cell := Bool × Option State
def blank : Cell := (false, none)

def coded : Coded Cell :=
  Coded.prod
    (⟨2, fun b => ⟨b.toNat, by cases b <;> decide⟩, fun i => i.val == 1,
      fun b => by cases b <;> rfl⟩ : Coded Bool)
    (⟨16, fun s => match s with
        | none => ⟨15, by decide⟩
        | some i => ⟨i.val, by omega⟩,
      fun j => if h : j.val < 15 then some ⟨j.val,h⟩ else none,
      fun s => by cases s with
        | none => rfl
        | some i => exact dif_pos i.isLt⟩ : Coded (Option State))

def instruction (a : Cell) := a.2.bind fun s => u15 s a.1

def trigger (a : Cell) := a.2.isSome && (instruction a).isNone

def update (o w e : Cell) : Cell :=
  (match instruction o with | some m => m.write | none => o.1,
   match instruction w, instruction e with
   | some ⟨_, .right, j⟩, _ => some j
   | _, some ⟨_, .left, j⟩ => some j
   | _, _ => none)

def step (a : Int → Cell) (i : Int) := update (a i) (a (i-1)) (a (i+1))

def row (x : Int) (s : State) (t : Tape) (i : Int) : Cell :=
  (atSquare t (i-x), if i = x then some s else none)

def start (z : Instance) := row 0 0 (initialTape z.machine (z.state,z.tape))

theorem support (z : Instance) :
    ∃ n : Nat, ∀ i, i < -(n:Int) ∨ (n:Int) < i → start z i = blank := by
  let t := initialTape z.machine (z.state,z.tape)
  refine ⟨t.left.length + t.right.length, ?_⟩
  intro i hi
  change row 0 0 t i = blank
  simp only [row, blank, Int.sub_zero, if_neg (show i ≠ 0 by omega), Prod.mk.injEq, and_true]
  cases i with
  | negSucc n => exact blank_left t n (by omega)
  | ofNat n =>
    change (n:Int) < _ ∨ _ < (n:Int) at hi
    cases n with
    | zero => omega
    | succ n => exact blank_right t n (by omega)

private theorem fetch (x : Int) (s : State) (t : Tape) (i : Int) :
    instruction (row x s t i) = if i = x then u15 s t.head else none := by
  by_cases h : i = x
  · subst i
    simp [instruction, row, atSquare]
  · simp [instruction, row, h]

private theorem detected (x : Int) (s : State) (t : Tape) (i : Int) :
    trigger (row x s t i) = true ↔ i = x ∧ u15 s t.head = none := by
  unfold trigger
  rw [fetch]
  by_cases h : i = x <;> simp [row, h]

private def dest (x : Int) : Tag.Dir → Int
  | .left => x-1
  | .right => x+1

private theorem move (x : Int) {s : State} {t : Tape} {m : Tag.Move State}
    (h : u15 s t.head = some m) :
    step (row x s t) =
      row (dest x m.dir) m.next (moveHead (writeCell t m.write) m.dir) := by
  funext i
  unfold step update
  rw [fetch, fetch, fetch, h]
  apply Prod.ext
  · rcases m with ⟨b,d,j⟩
    cases d <;> simp only [row, dest, at_move_left, at_move_right,
      show i-(x-1)-1 = i-x by omega, show i-(x+1)+1 = i-x by omega, at_write]
    all_goals by_cases hi : i = x <;> simp [hi, Int.sub_eq_zero]
  · rcases m with ⟨b,d,j⟩
    cases d <;> by_cases hw : i-1 = x <;> by_cases he : i+1 = x <;>
      simp [row, dest, hw, he] <;> omega

private theorem dead (x : Int) {s : State} {t : Tape} (h : u15 s t.head = none)
    (k : Nat) (y : Int) : trigger (iter step (k+1) (row x s t) y) = false := by
  let a : Int → Cell := fun i => (atSquare t (i-x), none)
  have e : step (row x s t) = a := by
    funext i
    unfold step update
    rw [fetch, fetch, fetch, h]
    simp [row, a]
  have fixed : step a = a := rfl
  have keep : iter step k a = a := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iter,fixed,ih]
  rw [iter,e,keep]
  rfl

private theorem stop_zero {α : Type} {f : α → Option α} {a : α} :
    Tag.StopsIn f 0 a ↔ f a = none :=
  ⟨fun h => by cases h with | stop e => exact e, Tag.StopsIn.stop⟩

private theorem stop_more {α : Type} {f : α → Option α} {a : α} {n : Nat} :
    Tag.StopsIn f (n+1) a ↔ ∃ b, f a = some b ∧ Tag.StopsIn f n b := by
  constructor
  · intro h
    cases h with | more e h => exact ⟨_,e,h⟩
  · rintro ⟨_,e,h⟩
    exact .more e h

/-- Exact time, including an initially stopped interpreter. -/
theorem simulation (n : Nat) (x : Int) (s : State) (t : Tape) :
    Tag.StopsIn (Tag.tmStep u15) n (projectU (s,t)) ↔
      ∃ i, trigger (iter step n (row x s t) i) = true := by
  induction n generalizing x s t with
  | zero =>
    rw [stop_zero, ← project_step]
    simp [uStep, iter, detected]
  | succ n ih =>
    rw [stop_more, ← project_step]
    cases h : u15 s t.head with
    | none => simp [uStep, h, dead x h n]
    | some m =>
      rw [iter, move x h, ← ih]
      simp [uStep,h]

/-- A triggering row has a single head, and none of its cells issues a
move. This rules out a second alarm in a different column. -/
theorem stopped_row (z : Instance) (n : Nat) (x : Int)
    (hit : trigger (iter step n (start z) x) = true) :
    ∀ y, instruction (iter step n (start z) y) = none ∧
      (y ≠ x → (iter step n (start z) y).2 = none) := by
  suffices aux : ∀ k i s t, trigger (iter step k (row i s t) x) = true →
      ∀ y, instruction (iter step k (row i s t) y) = none ∧
        (y ≠ x → (iter step k (row i s t) y).2 = none) from aux n 0 0 _ hit
  intro k
  induction k with
  | zero =>
    intro i s t h y
    obtain ⟨rfl,stop⟩ := (detected i s t x).mp h
    simp [iter, fetch, stop]
    intro ne
    simp [row,ne]
  | succ k ih =>
    intro i s t h
    cases e : u15 s t.head with
    | none => rw [dead i e k x] at h; contradiction
    | some m =>
      rw [iter, move i e] at h ⊢
      exact ih _ _ _ h

theorem stop (z : Instance) :
    z.halts ↔ ∃ n i, trigger (iter step n (start z) i) = true := by
  unfold Instance.halts start
  rw [U15Universal.universal_simulation _ _ 0, compile_initial]
  exact exists_congr fun n => simulation n 0 _ _

private theorem unique {α : Type} {f : α → Option α} {a : α} {m n : Nat}
    (h : Tag.StopsIn f m a) (g : Tag.StopsIn f n a) : m = n := by
  induction h generalizing n with
  | stop e => cases g with
    | stop => rfl
    | more u _ => simp [e] at u
  | more e _ ih =>
    cases g with
    | stop u => simp [e] at u
    | more u g =>
      rw [e] at u
      cases u
      exact congrArg Nat.succ (ih g)

theorem once (z : Instance) (n : Nat) (x : Int) (h : trigger (iter step n (start z) x) = true)
    (k : Nat) (y : Int) : trigger (iter step (n+k+1) (start z) y) = false := by
  let t := initialTape z.machine (z.state,z.tape)
  apply Bool.eq_false_iff.mpr
  intro g
  have e := unique ((simulation n 0 0 t).mpr ⟨x,h⟩)
    ((simulation (n+k+1) 0 0 t).mpr ⟨y,g⟩)
  omega

end CA.Weak.AlarmMachine
