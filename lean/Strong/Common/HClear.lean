import HRoute
namespace CA.HRoute
open Op
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- A closed segment for a free ray, or a point for a private device. -/
structure Piece where
  x : Int
  y : Int
  x' : Int
  y' : Int
  flight : Bool
  deriving DecidableEq, Repr

def piece (p : Port) (a : Op) : Piece :=
  match a with
  | fly n => let q := advance p (fly n)
             ⟨p.x,p.y,q.x,q.y,true⟩
  | _ => ⟨p.x,p.y,p.x,p.y,false⟩

def trace (p : Port) : Path → List Piece
  | [] => []
  | a :: w => piece p a :: trace (advance p a) w

def before (x y z w g : Int) : Prop :=
  x+g ≤ z ∧ y+g ≤ z ∧ x+g ≤ w ∧ y+g ≤ w

def Apart (a b : Piece) (g : Int) : Prop :=
  before a.x a.x' b.x b.x' g ∨ before b.x b.x' a.x a.x' g ∨
  before a.y a.y' b.y b.y' g ∨ before b.y b.y' a.y a.y' g

/-- Compare nonincident pairs. Consecutive flights share one active device. -/
def checkRest (a : Piece) : List Piece → Prop
  | [] => True
  | b :: bs => Apart a b (if a.flight ∧ b.flight then 14
                          else if a.flight ∨ b.flight then 28 else 40) ∧ checkRest a bs

def Clear : List Piece → Prop
  | [] => True
  | a :: w => checkRest a (if a.flight then w.drop 2 else w.drop 1) ∧ Clear w

def Protected (w : Path) : Prop :=
  ∀ l r : Int, 0 ≤ l → 0 ≤ r →
    Clear (trace ⟨-l,0,-l,.E,.N⟩ ([fly l] ++ w ++ [fly r]))

theorem pair_clear (a k b : Int) (ha : 64 ≤ a) (hk : 139 ≤ k) (hb : 64 ≤ b) :
    Protected (pair a k b) := by
  intro l r hl hr
  simp [pair,J,trace,piece,Clear,checkRest,advance,go,Axis.dx,Axis.dy,Axis.rev]
  repeat' apply And.intro
  all_goals simp only [Apart,before]
  all_goals omega

theorem adapter_clear (a k b : Int) (ha : 64 ≤ a) (hk : 64 ≤ k) (hb : 64 ≤ b) :
    Protected (odd461 a k b) := by
  intro l r hl hr
  simp [odd461,J,trace,piece,Clear,checkRest,advance,go,Axis.dx,Axis.dy,Axis.rev]
  repeat' apply And.intro
  all_goals simp only [Apart,before]
  all_goals omega

theorem fork_clear (a k b : Int) (ha : 64 ≤ a) (hk : 139 ≤ k) (hb : 64 ≤ b) :
    Protected (odd453 a k b) := by
  intro l r hl hr
  simp [odd453,pair,J,trace,piece,Clear,checkRest,advance,go,Axis.dx,Axis.dy,Axis.rev]
  repeat' apply And.intro
  all_goals simp only [Apart,before]
  all_goals omega

theorem delay_clear {host : Nat} {X S D : Int} (ok : Fits host X S D) :
    Protected (delay host X S D) := by
  rcases ok with ⟨r,f,p,n,w⟩
  unfold delay
  split
  · apply pair_clear <;> omega
  split
  · apply adapter_clear <;> omega
  · have a : host = 453 := by omega
    have := w a (by assumption)
    apply fork_clear <;> omega

theorem delay_certified {host : Nat} {X S D : Int} (ok : Fits host X S D) :
    Valid host false (delay host X S D) ∧ Protected (delay host X S D) ∧
    run initial (delay host X S D) = ⟨X,S,X+D,.E,.N⟩ :=
  ⟨delay_valid ok, delay_clear ok, delay_result ok⟩

end CA.HRoute
