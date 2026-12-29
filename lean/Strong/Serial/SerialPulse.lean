import SerialMachine
import Host

/-! The first missing instruction determines the only alarm slot.
    The compiler counts interpreter steps, independently of source time. -/
namespace CA.SerialLine
open Rule54Lean Tag SourceMachine U15Universal
set_option maxHeartbeats 1800000

variable {m : Nat} {x : Stream15.Frame}
  (big : max 114 (36*x.row.length+49)+1 ≤ 2^m) (even : m%2=0)
  (pos : 0 < x.row.length)

include big even pos in
theorem pulse_at (q : Nat) :
    signal hostRule m x q = true ↔
      ∃ n, StopsIn Stream15.advance n x ∧ q = edge m n := by
  have hr : hostRule ∈ [453,461] := by decide
  constructor
  · intro h
    rcases Nat.lt_or_ge q (edge m 0) with early|late
    · rw [((startup big even hostRule hr).2 q early).2] at h
      contradiction
    obtain ⟨n,l,u⟩ := range m q late
    by_cases e : q=edge m n
    · subst q
      exact ⟨n, (Board.stops_iff x n).mpr ((fire big even hostRule hr pos n).mp h), rfl⟩
    rw [twice] at u
    have z := (tick big even hostRule hr n).2 (q-edge m n) (by omega) (by omega)
    rw [Nat.add_sub_of_le l] at z
    rw [signal,z] at h
    contradiction
  · rintro ⟨n,h,rfl⟩
    exact (fire big even hostRule hr pos n).mpr ((Board.stops_iff x n).mp h)

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)
def delay := exponent (Stream15.input M z).row.length

theorem enabled : (delay M z)%2 = 0 := by unfold delay exponent; omega

theorem alarm_slot (q : Nat) :
    signal hostRule (delay M z) (Stream15.input M z) q = true ↔
      ∃ n, StopsIn (tmStep u15) n (compile M 0 z) ∧ q = edge (delay M z) n := by
  unfold delay
  rw [pulse_at (large _) (enabled M z) (Loader.width_pos M z)]
  exact exists_congr fun n => and_congr (Stream15.exact_time n _ _ (Stream15.enough (compile M 0 z))) Iff.rfl

theorem alarm_iff :
    (∃ n, StopsIn (sourceStep M) n z) ↔
      ∃ q, signal hostRule (delay M z) (Stream15.input M z) q = true :=
  (Stream15.universal M z).trans
    (detects (large _) (enabled M z) hostRule (by decide) (Loader.width_pos M z))

#print axioms alarm_slot
#print axioms alarm_iff
end CA.SerialLine
