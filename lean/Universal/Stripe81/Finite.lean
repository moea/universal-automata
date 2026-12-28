import Universal.Stripe81.StripeBase
import Universal.Rule54

/-!
Péter Naszvadi's 2021 Rule 110 stripe in B03/S0V (ConwayLife post 128058)
and a Rule 54 variant with three additional live cells per component.
In the original coordinates (X,Y), put a copy of the rest tile every
128 sites rightwards and every 64 sites downwards. The first seam lies
between X=3 and X=4, so the original input markers and the first 2×2 square
belong to the cap. Our local coordinates in tile zero are (Y + 16, 131 - X).
-/
namespace CA.Stripe

def box := Shape.box 64 128
def host := Rule.ofNat 81

inductive Mode
  | r110
  | r54

def Mode.f : Mode → Elementary
  | .r110 => local110
  | .r54 => local54

/-- Each entry is an RLE row number followed by the live X coordinates. -/
def layout : List (Nat × List Nat) := [
  (0, [59]),
  (1, [60, 75, 82]),
  (2, [20, 74, 83, 90, 98]),
  (3, [9, 21, 29, 53, 89, 99, 109]),
  (4, [8, 28, 54, 108]),
  (5, [67, 68, 76, 77]),
  (6, [42, 43, 67, 68, 76, 77]),
  (7, [42, 43]),
  (10, [54]),
  (11, [35, 53]),
  (12, [1, 2, 28, 34]),
  (13, [1, 2, 12, 27]),
  (14, [13]),
  (17, [20, 21, 34, 72, 99, 108]),
  (18, [20, 21, 35, 71, 100, 107]),
  (23, [13, 20, 42]),
  (24, [14, 21, 41]),
  (29, [7, 11, 12]),
  (30, [6, 11, 12]),
  (34, [6, 20]),
  (35, [7, 21, 58]),
  (36, [59]),
  (38, [83, 89]),
  (39, [84, 88])]

def additions : List (Nat × List Nat) := [(20, [49]), (22, [30]), (32, [40])]

def raw (u : Mode) : Kind → Nat
  | .block .. => (layout ++ (match u with | .r110 => [] | .r54 => additions)).foldl (fun w row =>
      row.2.foldl (fun v x => v ||| (1 <<< ((128-(x+124)%128)*66 + row.1+17))) w) 0
  | .cap m =>
    (7 <<< (4*66+19)) ||| (7 <<< (3*66+19)) ||| (m.toNat <<< (2*66+20)) |||
    (3 <<< (3*66+29)) ||| (3 <<< (2*66+29))
  | _ => 0

def quietV (s : Int) : Nat := if s%2 = 0 then 0 else box.vmask
def quietH (s : Int) : Nat := if s%2 = 0 then 0 else box.umask

/-- A trail changes one cell on arrival, and three on later odd ticks.
The two sides of a seam see the same pulse two ticks apart. -/
def trail (s arrival : Int) (center wide : Nat) : Nat :=
  if s < arrival then 0 else if s%2 = 0 ∨ s = arrival then center else wide

def wire (s arrival : Int) (row : Nat) : Nat :=
  trail s arrival (1 <<< (row*66))
    ((1 <<< ((row-1)*66)) ||| (1 <<< (row*66)) ||| (1 <<< ((row+1)*66)))

/-- Two opposite crossings at X=20 and X=59. The second carries XOR. -/
def side (r m : Bool) (s : Int) : Nat :=
  quietV s ^^^
  (if m then (wire s 65 112 <<< 1) ||| wire s 67 112 else 0) ^^^
  (if r ^^ m then wire s 183 73 ||| (wire s 185 73 <<< 1) else 0)

/-- The pair of dead cells on odd ticks comes from the square at X=1,2. -/
def port (m : Bool) (s : Int) : Nat :=
  quietH s ^^^ (if s%2 = 0 then 0 else 3 <<< (66+29)) ^^^
  (if m then (trail s 1 (1 <<< 20) (7 <<< 19) <<< 66) |||
    trail s 3 (1 <<< 20) (7 <<< 19) else 0)

def left (k : Kind) (s : Int) := match k with
  | .block _ m r => side r m s
  | _ => quietV s
def right (k : Kind) (s : Int) := match k with
  | .block l m _ => side m l s
  | _ => quietV s
def up (u : Mode) (k : Kind) (s : Int) := match k with
  | .block l m r => port (u.f l m r) (s-516)
  | .cap m => port m s
  | .blank => quietH s
def down (k : Kind) (s : Int) := match k with
  | .block _ m _ => port m s
  | _ => quietH s

def edges (u : Mode) (k : Kind) : Seams :=
  ⟨fun t => left k t, fun t => right k t, fun t => up u k t, fun t => down k t⟩

def start (u : Mode) (k : Kind) := raw u k ||| box.frame (edges u k) 0
def state (u : Mode) (k : Kind) := box.state host (edges u k) (start u k)

def idle := Kind.block false false false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- All four seams agree through tick 534 and the complete framed state
at tick 534 equals that at tick 528. -/
def good (u : Mode) (k : Kind) : Bool :=
  box.check host (edges u k) (state u k 528 &&& box.inner) 534 0 (start u k) &&
  state u k 534 == state u k 528

theorem verified (u : Mode) (k : Kind) : good u k = true := by
  cases k with
  | blank => cases u <;> decide +kernel
  | cap m => cases u <;> cases m <;> decide +kernel
  | block l m r => cases u <;> cases l <;> cases m <;> cases r <;> decide +kernel

theorem steady (u : Mode) : state u idle 2 = state u idle 0 := by cases u <;> decide +kernel

theorem common (u : Mode) (l m r : Bool) : state u (.block l m r) 0 = state u idle 0 := by
  cases u <;> cases l <;> cases m <;> cases r <;> decide +kernel

theorem sample (u : Mode) (l m r : Bool) : box.cell (state u (.block l m r) 4) 19 127 = m := by
  cases u <;> cases l <;> cases m <;> cases r <;> decide +kernel

theorem blank (u : Mode) : state u .blank 0 = 0 := by cases u <;> decide +kernel

theorem checked (u : Mode) (k : Kind) :
    (∀ t, t ≤ 534 → box.seamsOk (edges u k) t (state u k t) = true) ∧
    state u k 534 = state u k 528 := by
  have h := verified u k
  simp only [good, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨fun t ht => (box.check_sound host (edges u k) _ (start u k) 534 0 h.1).1
    t (Nat.zero_le t) ht, h.2⟩

end CA.Stripe
