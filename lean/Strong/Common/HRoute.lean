import Std

/-! Abstract routing of H in diagonal coordinates. Time counts pairs of physical ticks.
    The five named devices are input-output specifications. -/
namespace CA.HRoute

inductive Axis where
  | E | W | N | S
  deriving DecidableEq, Repr

def Axis.rev : Axis → Axis
  | .E => .W
  | .W => .E
  | .N => .S
  | .S => .N

def Axis.dx : Axis → Int → Int
  | .E, x => x
  | .W, x => -x
  | _, _ => 0

def Axis.dy : Axis → Int → Int
  | .N, x => x
  | .S, x => -x
  | _, _ => 0

structure Port where
  x : Int
  y : Int
  t : Int
  e : Axis
  f : Axis
  deriving DecidableEq, Repr

def initial : Port := ⟨0, 0, 0, .E, .N⟩

inductive Op where
  | fly (k : Int)
  | h | u | d | adapt | fork
  deriving DecidableEq, Repr

abbrev Path := List Op
open Op

def go (p : Port) (x y t : Int) (e f : Axis) : Port :=
  ⟨p.x + p.e.dx x + p.f.dx y, p.y + p.e.dy x + p.f.dy y, p.t + t, e, f⟩

def advance (p : Port) : Op → Port
  | fly n => go p n 0 n p.e p.f
  | h => go p 11 9 22 p.f p.e
  | u => go p 11 (-9) 24 p.f.rev p.e
  | d => go p 15 7 24 p.f p.e
  | adapt => go p (-4) 1 20 p.f.rev p.e.rev
  | fork => go p 38 7 48 p.e p.f

def run (p : Port) : Path → Port
  | [] => p
  | a :: w => run (advance p a) w

theorem run_append (p : Port) (v w : Path) :
    run p (v ++ w) = run (run p v) w := by
  induction v generalizing p with
  | nil => rfl
  | cons a v ih => exact ih _

/-- False indicates H, true the longer intermediate particle. -/
def Valid (host : Nat) : Bool → Path → Prop
  | long, [] => long = false
  | long, fly n :: w => 0 ≤ n ∧ Valid host long w
  | long, h :: w => long = false ∧ Valid host false w
  | long, u :: w => long = false ∧ Valid host true w
  | long, d :: w => long = true ∧ Valid host false w
  | long, adapt :: w => host = 461 ∧ long = false ∧ Valid host false w
  | long, fork :: w => host = 453 ∧ long = false ∧ Valid host false w

theorem valid_append {host : Nat} {v w : Path} {b : Bool}
    (hv : Valid host b v) (hw : Valid host false w) :
    Valid host b (v ++ w) := by
  induction v generalizing b with
  | nil => simp [Valid] at hv; subst b; exact hw
  | cons a v ih =>
    cases a <;> simp [Valid] at hv ⊢ <;> grind

def J (r : Int) : Path := [u, fly r, d]

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem chirality (p : Port) (r : Int) :
    run p (J r) = go p 18 (-(24+r)) (48+r) p.e p.f.rev := by
  rcases p with ⟨x,y,t,e,f⟩
  cases e <;> cases f <;>
    simp [J,run,advance,go,Axis.rev,Axis.dx,Axis.dy] <;> omega

def pair (a k b : Int) : Path := J a ++ [fly k] ++ J b

def odd461 (a k b : Int) : Path :=
  [adapt,fly a] ++ J 64 ++ [fly 64,h,fly k] ++ J b

def odd453 (a k b : Int) : Path := [fork,fly 64] ++ pair a k b

theorem pair_result (a k b : Int) :
    run initial (pair a k b) = ⟨36+k,b-a,96+a+k+b,.E,.N⟩ := by
  simp [pair,run_append,chirality,initial,go,run,advance,Axis.rev,Axis.dx,Axis.dy] <;> omega

theorem odd461_result (a k b : Int) :
    run initial (odd461 a k b) = ⟨111+k,b-a-68,266+a+k+b,.E,.N⟩ := by
  simp [odd461,run_append,chirality,initial,go,run,advance,Axis.rev,Axis.dx,Axis.dy] <;> omega

theorem odd453_result (a k b : Int) :
    run initial (odd453 a k b) = ⟨138+k,7+b-a,208+a+k+b,.E,.N⟩ := by
  simp [odd453,pair,J,initial,go,run,advance,Axis.rev,Axis.dx,Axis.dy] <;> omega

/-- Realize X forward, S transverse and D extra steps over the forward distance. -/
def delay (host : Nat) (X S D : Int) : Path :=
  if (D-S)%2 = 0 then pair ((D-60-S)/2) (X-36) ((D-60+S)/2)
  else if host = 461 then
    let a := (D-95-S)/2-64
    odd461 a (X-111) (a+68+S)
  else odd453 ((D-63-S)/2) (X-138) ((D-77+S)/2)

structure Fits (host : Nat) (X S D : Int) : Prop where
  rule : host = 461 ∨ host = 453
  forward : 175 ≤ X
  pos : 351 + S ≤ D
  neg : 351 - S ≤ D
  wide : host = 453 → (D-S)%2 ≠ 0 →
    277 ≤ X ∧ 361 + (S-7) ≤ D ∧ 361 - (S-7) ≤ D

theorem delay_result {host : Nat} {X S D : Int} (ok : Fits host X S D) :
    run initial (delay host X S D) = ⟨X,S,X+D,.E,.N⟩ := by
  rcases ok with ⟨_,_,_,_,_⟩
  unfold delay
  split
  · rw [pair_result]; simp; omega
  split
  · dsimp only; rw [odd461_result]; simp; omega
  · rw [odd453_result]; simp; omega

theorem delay_valid {host : Nat} {X S D : Int} (ok : Fits host X S D) :
    Valid host false (delay host X S D) := by
  rcases ok with ⟨r,f,p,n,w⟩
  unfold delay
  split
  · simp [pair,J,Valid]; omega
  split
  · simp [odd461,J,Valid]; omega
  · have a : host = 453 := by omega
    have := w a (by assumption)
    simp [odd453,pair,J,Valid]; omega
end CA.HRoute
