import Universal.Stripe81

/-! Two added cells in rule 81. Local certificates for the cylinder-free proof.
Compare Universal.Stripe81.Finite. The residue of a late pulse represents
a logical zero even though the lane contains a signal. -/
namespace CA.Stripe.Two

inductive Pulse where
  | off | on | late
  deriving DecidableEq, Repr
open Pulse

def encode (b : Bool) : Pulse := if b then on else off
def readBit (m : Pulse) : Bool := decide (m = on)
def compatible (l m : Pulse) : Bool := decide (l = on ∨ m ≠ late)

def nextPulse (l m r : Pulse) : Pulse :=
  if local54 (readBit l) (readBit m) (readBit r) then on
  else if ((l = off ∨ l = late) ∧ m = on ∧ r = on) ∨
    (l = late ∧ m = off ∧ r = off) then late else off

inductive Tile where
  | block (l m r : Pulse)
  | cap (m : Bool)
  | blank

def allowed : Tile → Bool
  | .block l m r => compatible l m && compatible m r
  | _ => true

def raw : Tile → Nat
  | .block .. => (Stripe.layout ++ ([(20,[49]), (22,[30])] : List (Nat × List Nat))).foldl (fun w row =>
      row.2.foldl (fun v x => v ||| (1 <<< ((128-(x+124)%128)*66 + row.1+17))) w) 0
  | .cap m => Stripe.raw .r110 (.cap m)
  | .blank => 0

def delay (m : Pulse) : Int := if m = late then 4 else 0

def edge (r m : Pulse) (s : Int) : Nat :=
  let u := if r = on ∨ m = on then s else s-4
  quietV s ^^^
  (if m = off then 0 else (wire (s-delay m) 65 112 <<< 1) ||| wire (s-delay m) 67 112) ^^^
  (if r = m then 0 else wire u 183 73 ||| (wire u 185 73 <<< 1))

def joinPort (m : Pulse) (s : Int) := port (decide (m ≠ off)) (s-delay m)

def west (k : Tile) (s : Int) := match k with
  | .block _ m r => edge r m s
  | _ => quietV s
def east (k : Tile) (s : Int) := match k with
  | .block l m _ => edge m l s
  | _ => quietV s
def north (k : Tile) (s : Int) := match k with
  | .block l m r => joinPort (nextPulse l m r) (s-516)
  | .cap m => joinPort (encode m) s
  | .blank => quietH s
def south (k : Tile) (s : Int) := match k with
  | .block _ m _ => joinPort m s
  | _ => quietH s

def sides (k : Tile) : Seams := ⟨fun t => west k t, fun t => east k t, fun t => north k t, fun t => south k t⟩
def initial (k : Tile) := raw k ||| box.frame (sides k) 0
def frame (k : Tile) := box.state host (sides k) (initial k)
def waiting := Tile.block off off off

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def ok (k : Tile) : Bool :=
  box.check host (sides k) (frame k 528 &&& box.inner) 534 0 (initial k) &&
  frame k 534 == frame k 528

theorem verify (k : Tile) : allowed k → ok k = true := by
  cases k with
  | blank => decide +kernel
  | cap m => cases m <;> decide +kernel
  | block l m r => cases l <;> cases m <;> cases r <;> decide +kernel

theorem rest : frame waiting 2 = frame waiting 0 := by decide +kernel
theorem same (l m r : Pulse) : frame (.block l m r) 0 = frame waiting 0 := by
  cases l <;> cases m <;> cases r <;> decide +kernel
theorem pixel (l m r : Pulse) : box.cell (frame (.block l m r) 4) 19 127 = readBit m := by
  cases l <;> cases m <;> cases r <;> decide +kernel
theorem dark : frame .blank 0 = 0 := by decide +kernel

theorem verified (k : Tile) (a : allowed k) :
    (∀ t, t ≤ 534 → box.seamsOk (sides k) t (frame k t) = true) ∧
    frame k 534 = frame k 528 := by
  have h := verify k a
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨fun t ht => (box.check_sound host (sides k) _ (initial k) 534 0 h.1).1
    t (Nat.zero_le t) ht, h.2⟩
end CA.Stripe.Two
