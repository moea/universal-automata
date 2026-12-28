import Rule54Lean.U15Universal

/-! A fixed finite-control streaming machine. Data symbols are pairs of
bits, with the nearest tape cells first. Only the initial finite word,
state and current bit vary. Each sweep uses one symbol of lookahead. -/
namespace Stream15
open Rule54Lean Tag SourceMachine U15Universal
abbrev Letter := Bool × Bool
def zero : Letter := (false,false)

def word : Nat → Nat → Nat → List Letter
  | 0,_,_ => []
  | n+1,a,b => (lowbit a,lowbit b) :: word n (a/2) (b/2)

theorem length (n a b : Nat) : (word n a b).length = n := by
  induction n generalizing a b <;> simp_all [word]

theorem first (n a b : Nat) (l : a<2^n) (r : b<2^n) :
    (word n a b).headD zero = (lowbit a,lowbit b) := by
  cases n with
  | zero =>
    rw [show a=0 by simp at l; omega,show b=0 by simp at r; omega]
    rfl
  | succ n => rfl

def carry (d : Dir) (x : Letter) := if d=.right then x.1 else x.2
def take (d : Dir) (x : Letter) := if d=.right then x.2 else x.1
def join (d : Dir) (w : Bool) (x : Letter) : Letter :=
  if d=.right then (w,x.2) else (x.1,w)

def sweep (d : Dir) (w : Bool) : List Letter → List Letter
  | [] => [join d w zero,zero]
  | x::xs => join d w (xs.headD zero) :: sweep d (carry d x) xs

theorem low (a : Nat) (b : Bool) : lowbit (2*a+b.toNat)=b := by
  cases b <;> simp [lowbit] <;> omega

theorem decomp (a : Nat) : 2*(a/2)+(lowbit a).toNat=a := by
  by_cases h : a%2=1 <;> simp [lowbit,h] <;> omega

theorem right (n a b : Nat) (l : a<2^n) (r : b<2^n) (w : Bool) :
    sweep .right w (word n a b) = word (n+2) (2*a+w.toNat) (b/2) := by
  induction n generalizing a b w with
  | zero =>
    rw [show a=0 by simp at l; omega,show b=0 by simp at r; omega]
    cases w <;> rfl
  | succ n ih =>
    rw [Nat.pow_succ] at l r
    have t := ih (a/2) (b/2) (by omega) (by omega) (lowbit a)
    rw [decomp] at t
    have y := first n (a/2) (b/2) (by omega) (by omega)
    have h : (2*a+w.toNat)/2=a := by cases w <;> simp <;> omega
    rw [word,sweep,y,show carry .right (lowbit a,lowbit b)=lowbit a from rfl,t]
    conv => rhs; rw [word,low,h]
    rfl

theorem left (n a b : Nat) (l : a<2^n) (r : b<2^n) (w : Bool) :
    sweep .left w (word n a b) = word (n+2) (a/2) (2*b+w.toNat) := by
  induction n generalizing a b w with
  | zero =>
    rw [show a=0 by simp at l; omega,show b=0 by simp at r; omega]
    cases w <;> rfl
  | succ n ih =>
    rw [Nat.pow_succ] at l r
    have t := ih (a/2) (b/2) (by omega) (by omega) (lowbit b)
    rw [decomp] at t
    have y := first n (a/2) (b/2) (by omega) (by omega)
    have h : (2*b+w.toNat)/2=b := by cases w <;> simp <;> omega
    rw [word,sweep,y,show carry .left (lowbit a,lowbit b)=lowbit b from rfl,t]
    conv => rhs; rw [word,low,h]
    rfl

structure Frame where
  state : State
  bit : Bool
  row : List Letter

def advance (f : Frame) : Option Frame :=
  (u15 f.state f.bit).map fun m =>
    ⟨m.next, take m.dir (f.row.headD zero), sweep m.dir m.write f.row⟩

def encode (n : Nat) (c : Tag.Config State) : Frame :=
  ⟨c.state,c.bit,word n c.left c.right⟩

def fits (n : Nat) (c : Tag.Config State) := c.left<2^n ∧ c.right<2^n

theorem next (n : Nat) (c : Tag.Config State) (ok : fits n c) :
    advance (encode n c) = (tmStep u15 c).map (encode (n+2)) := by
  obtain ⟨l,r⟩ := ok
  unfold advance encode tmStep
  simp only [first n _ _ l r]
  cases u15 c.state c.bit with
  | none => rfl
  | some m =>
    rcases m with ⟨w,d,s⟩
    cases d
    · simp only [Option.map,left n _ _ l r]; rfl
    · simp only [Option.map,right n _ _ l r]; rfl

theorem bound (n : Nat) (c : Tag.Config State) (ok : fits n c)
    {d : Tag.Config State} (e : tmStep u15 c = some d) : fits (n+2) d := by
  unfold tmStep at e
  obtain ⟨l,r⟩ := ok
  cases q : u15 c.state c.bit with
  | none => simp [q] at e
  | some m =>
    rw [q] at e
    cases e
    rcases m with ⟨w,v,s⟩
    cases v <;> cases w <;> simp [fits,Tag.Config.after,Nat.pow_succ] <;> omega

theorem exact_time (t n : Nat) (c : Tag.Config State) (ok : fits n c) :
    StopsIn advance t (encode n c) ↔ StopsIn (tmStep u15) t c := by
  induction t generalizing n c with
  | zero =>
    constructor
    · rintro ⟨h⟩
      rw [next n c ok] at h
      apply StopsIn.stop
      cases e : tmStep u15 c <;> simp_all
    · rintro ⟨h⟩
      apply StopsIn.stop
      rw [next n c ok,h]; rfl
  | succ t ih =>
    constructor
    · intro h
      cases h with
      | more e rest =>
        rw [next n c ok] at e
        cases q : tmStep u15 c with
        | none => simp [q] at e
        | some d =>
          rw [q] at e
          cases e
          exact .more q ((ih _ _ (bound n c ok q)).mp rest)
    · intro h
      cases h with
      | more e rest =>
        refine .more ?_ ((ih _ _ (bound n c ok e)).mpr rest)
        rw [next n c ok,e]; rfl

def width (c : Tag.Config State) := (max c.left c.right).log2 + 1

theorem enough (c : Tag.Config State) : fits (width c) c := by
  have h := Nat.lt_log2_self (n:=max c.left c.right)
  unfold fits width
  omega

def input {n : Nat} (M : Machine (Fin n)) (z : Fin n × Tape) : Frame :=
  let c := compile M 0 z
  encode (width c) c

theorem universal {n : Nat} (M : Machine (Fin n)) (z : Fin n × Tape) :
    (∃ k, StopsIn (sourceStep M) k z) ↔ ∃ t, StopsIn advance t (input M z) := by
  rw [universal_simulation M z 0]
  exact exists_congr fun t => (exact_time t _ _ (enough (compile M 0 z))).symm

#print axioms universal
end Stream15
