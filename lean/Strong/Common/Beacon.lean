import Host
import GateNodes

/-! A replacement terminal with one always-dark cell during the idle orbit.
The impact needs only a ten-tick local calculation on a packed board.
Each step is checked for agreement with the whole-plane dynamics. -/
namespace CA.AnyTick
open Gate Gate.Node
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

def aim : Point := if hostRule = 453 then (-2,1) else (-8,-7)
/-- Dilate both boundaries by r so a two-tick past fits inside the
next window. The diagonal cut keeps the incoming packet outside. -/
def window (r x y : Int) : Prop :=
  Close (36+r) (0,0) (x,y) ∧
    (if hostRule = 453 then -4-r ≤ x-y else -17-r ≤ x+y)
instance (r x y : Int) : Decidable (window r x y) := by
  unfold window Close
  infer_instance

/-- The terminal in coordinates for rule 453. Two ticks reflect it
across x = -1/2. Rotate both phases together to install it in 461. -/
def terminal : Sites :=
  [(-2,0),(-2,2),(-1,-1),(-1,0),(-1,1),(-1,2),(-1,3),
   (0,0),(0,1),(0,2),(1,0),(1,2),(2,1)]

def device (s : Sites) : Sites :=
  if hostRule = 453 then s else pose (-7,-5) .cw s

def rest (t : Nat) : Sites :=
  if t%2=0 then device terminal else device (pose (-1,0) .X terminal)

def idle (t : Nat) := draw (rest t)

def incoming (k : Nat) : Sites := ((gate .veto).inputs true false).1.atTime (-(k:Int))

theorem step_idle (t : Nat) : run hostRule 2 (idle t) = idle (t+1) := by
  unfold idle rest
  split <;> split <;> first | omega | (apply checked _ _ (0,0) _ _ (by decide); decide +kernel)

theorem quiet (t : Nat) : idle t aim.1 aim.2 = false ∧
    run hostRule 1 (idle t) aim.1 aim.2 = false := by
  unfold idle rest
  split <;> decide +kernel

theorem tiny (t : Nat) :
    (∀ p ∈ rest t, window 0 p.1 p.2) ∧
    (∀ p ∈ (gate .veto).idle t, window 0 p.1 p.2) := by
  unfold rest Plan.idle
  split <;> decide +kernel

theorem packet_off (k : Nat) (p : Point) (h : p ∈ incoming k) :
    ¬ window 2 p.1 p.2 ∧ (k>0 → ¬ window 4 p.1 p.2) := by
  let a := ((gate .veto).inputs true false).1
  have identity : incoming k = (incoming 0).map (fun p =>
      if hostRule=453 then (p.1-(k:Int),p.2+(k:Int)) else (p.1-(k:Int),p.2-(k:Int))) := by
    change pose (alongLine a.p a.m (-(k:Int))) a.m a.z =
      (pose (alongLine a.p a.m 0) a.m a.z).map _
    rw [along_zero,pose,pose,List.map_map]
    apply List.map_congr_left
    intro x _
    have mm : a.m = if hostRule=453 then .Y else .swap := by rfl
    simp only [Function.comp_apply,mm,alongLine]
    split <;> simp only [Frame.act] <;> apply Prod.ext <;> simp only <;> omega
  have box : ∀ p ∈ incoming 0, p.1+p.2 ≤ -3 ∧
      (if hostRule=453 then p.1-p.2 ≤ -9 else p.1+p.2 ≤ -21) := by
    decide +kernel
  rw [identity] at h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have b := box v hv
  unfold window
  split at b <;> split <;> omega

def impact := draw (rest 0 ++ incoming 0)

open GatePlane

/-- On the packed board, require the cell to stay dark for n ticks
and light at n. Each transition also certifies the two-cell margin. -/
private def flash (x y : Int) : Nat → Bool → Nat → Bool
  | 0,b,s => pic b s x y
  | n+1,b,s => !pic b s x y && (s &&& mask 2 == s) &&
      flash x y n (!b) (next hostRule b s)

private theorem flash_sound (x y : Int) (n : Nat) (b : Bool) (s : Nat)
    (h : flash x y n b s = true) (k : Nat) (le : k ≤ n) :
    run hostRule k (pic b s) x y = decide (k=n) := by
  induction n generalizing b s k with
  | zero =>
    have : k=0 := by omega
    subst k
    exact h
  | succ n ih =>
    simp only [flash,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at h
    cases k with
    | zero => exact h.1.1
    | succ k =>
      change run hostRule k ((host hostRule).ca.step (pic b s)) x y = _
      rw [once hostRule (by decide) _ _ h.1.2,ih _ _ h.2 k (by omega)]
      simp

theorem impact_trace (k : Nat) (le : k ≤ 10) :
    run hostRule k impact aim.1 aim.2 = decide (k=10) := by
  have fit : inside (0,0) (rest 0 ++ incoming 0) = true := by decide +kernel
  rw [impact,shown _ _ fit,run_shift,shift]
  apply flash_sound _ _ _ _ _ _ _ le
  decide +kernel

#print axioms impact_trace
#print axioms step_idle
end CA.AnyTick
