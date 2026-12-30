import Beacon

/-! A second copy of the idle terminal serves as the spatial marker.
After translating back, its sites miss the idle receiver and first
overlap the incoming-packet movie ten ticks after nominal entry. -/
namespace CA.AnyTick.Marker
open Gate GatePlane
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

/-- The marker translated back to the receiver, omitting the wide spacing.
Relative to aim this is W + (0,-7) in phase zero, rotated clockwise for 461.
The displacement below includes the change of origin in device. -/
def offset : Point := if hostRule = 453 then (-2,-6) else (6,-2)
def mark (k : Nat) : Sites := pose offset .eye (rest k)

def q : Point := if hostRule = 453 then (0,-4) else (4,0)
def target : Point := (aim.1 + q.1, aim.2 + q.2)

theorem marker_step (k : Nat) : run hostRule 2 (draw (mark k)) = draw (mark (k+1)) :=
  transport _ .eye (step_idle k)

theorem before (k : Nat) : ∀ p ∈ mark k,
    window 0 p.1 p.2 ∧ p.1.natAbs + p.2.natAbs ≤ 32 ∧ idle k p.1 p.2 = false := by
  unfold mark idle rest
  split <;> decide +kernel

theorem target_mem : target ∈ mark 5 := by decide +kernel

private def frame : Nat → Nat
  | 0 => pack (0,0) (rest 0 ++ incoming 0)
  | k+1 => next hostRule true (next hostRule false (frame k))

private theorem margins : ∀ k : Fin 5,
    frame k &&& mask 2 = frame k ∧
    next hostRule false (frame k) &&& mask 2 = next hostRule false (frame k) := by
  decide +kernel

private theorem sound (k : Nat) (h : k ≤ 5) :
    run hostRule (2*k) (pic false (frame 0)) = pic false (frame k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,b⟩ := margins ⟨k,by omega⟩
    rw [Nat.mul_succ,show run hostRule (2*k+2) (pic false (frame 0)) =
      run hostRule 2 (run hostRule (2*k) (pic false (frame 0))) from iter_add _ _ _ _,
      ih (by omega)]
    change (host hostRule).ca.step ((host hostRule).ca.step (pic false (frame k))) = _
    rw [once hostRule (by decide) _ false a, Bool.not_false, once hostRule (by decide) _ true b]
    rfl

private theorem table : ∀ k : Fin 6, ∀ p ∈ mark k,
    pic false (frame k) (p.1 - (0-32)) (p.2 - (0-32)) =
      decide (k.val = 5 ∧ p = target) := by decide +kernel

theorem overlaps (k : Nat) (h : k ≤ 5) (p : Point) (hm : p ∈ mark k) :
    run hostRule (2*k) impact p.1 p.2 = decide (k = 5 ∧ p = target) := by
  have fit : inside (0,0) (rest 0 ++ incoming 0) = true := by decide +kernel
  rw [impact,shown _ _ fit,run_shift,shift]
  change run hostRule (2*k) (pic false (frame 0)) _ _ = _
  rw [sound k h]
  exact table ⟨k,by omega⟩ p hm

theorem tiny_mark (k : Nat) : ∀ p ∈ mark k,
    -10 ≤ p.1-aim.1 ∧ p.1-aim.1 ≤ 10 ∧ -10 ≤ p.2-aim.2 ∧ p.2-aim.2 ≤ 10 := by
  unfold mark rest
  split <;> decide +kernel

theorem same_phase (t : Nat) (ht : t%2=0) (k : Nat) : mark (t+k) = mark k := by
  simp only [mark, rest, Nat.add_mod, ht, Nat.zero_add, Nat.mod_mod]

end CA.AnyTick.Marker
