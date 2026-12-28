import PairPower

/-! Slot arithmetic independent of the number of memory lines and of run length. -/
namespace CA.Echo
open Diagonal.Pair

theorem power_phase (n : Nat) : 2^n % 3 = if n%2=0 then 1 else 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ]; split at ih <;> split <;> omega

theorem no_write_echo {w q : Nat} (h : w % 3 = q % 3) (lt : w < q) :
    ¬ Power (q-w) := by
  rintro ⟨a,e⟩
  have := power_phase a
  split at this <;> omega

theorem timeslot {n q w : Nat}
    (window : 2*2^n ≤ q ∧ 4*q ≤ 9*2^n)
    (phase : q%3 = (2*2^n)%3)
    (written : w%3 = 2^n%3)
    (past : 8*w ≤ 9*2^n) :
    Power (q-w) ↔ w+2^n=q := by
  constructor
  · rintro ⟨a,e⟩
    by_cases early : a<n
    · have b := Nat.pow_le_pow_right (show 0 < 2 by decide) early
      rw [Nat.pow_succ] at b
      omega
    by_cases late : n+2≤a
    · have b := Nat.pow_le_pow_right (show 0 < 2 by decide) late
      rw [Nat.pow_succ,Nat.pow_succ] at b
      omega
    rcases (show a=n ∨ a=n+1 by omega) with rfl|rfl
    · have := Nat.two_pow_pos a
      omega
    · rw [Nat.pow_succ] at e
      have := power_phase n
      split at this <;> omega
  · intro eq
    exact ⟨n,by omega⟩

def start (m n : Nat) := 2^(m+n)
def slot (m L n i : Nat) := start m n + (n+1)*L + 3*i

theorem double (m n : Nat) : start m (n+1) = 2 * start m n := by
  unfold start
  rw [←Nat.add_assoc,Nat.pow_succ,Nat.mul_comm]

theorem room {m L s : Nat} (big : 8*(2*L+3*(s+4))+1 ≤ 2^m) (n : Nat) :
    8*((n+2)*L+3*(s+2*n+4)) < start m n := by
  induction n with
  | zero => unfold start; simp [Nat.mul_comm 2 L]; omega
  | succ n ih =>
    rw [double]
    rw [show (n+1+2)*L=(n+2)*L+L by rw [←Nat.succ_mul]]
    have h := Nat.mul_le_mul_right L (show 1 ≤ n+2 by omega)
    rw [Nat.one_mul] at h
    omega

theorem fits {m L s : Nat} (big : 8*(2*L+3*(s+4))+1 ≤ 2^m)
    (n i : Nat) (ok : i < s+2*n) :
    start m n ≤ slot m L n i ∧ 8*slot m L n i < 9*start m n := by
  have h := room big n
  rw [Nat.succ_mul (n+1) L] at h
  unfold slot
  omega

theorem offset (m L n i : Nat) :
    slot m L n i + start m n + L = slot m L (n+1) i := by
  unfold slot
  rw [double, Nat.succ_mul (n+1) L]
  omega

theorem phase {m L : Nat} (p : L%3=0) (n i : Nat) :
    slot m L n i % 3 = start m n % 3 := by
  have h : (n+1)*L % 3=0 := by rw [Nat.mul_mod,p]; simp
  unfold slot
  omega

theorem earlier {m L s : Nat} (big : 8*(2*L+3*(s+4))+1 ≤ 2^m)
    {k n i : Nat} (ok : i < s+2*k) (prev : k<n) :
    slot m L k i < start m n := by
  have h := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show m+k+1 ≤ m+n by omega)
  rw [Nat.pow_succ] at h
  have f := fits big k i ok
  unfold start at *
  omega

/-- Even arbitrary old rows, including a non-contiguous subset of their
bits, cannot contaminate this read. j is the absolute slot in the frame. -/
theorem recover {m L s : Nat} (big : 8*(2*L+3*(s+4))+1 ≤ 2^m)
    (p : L%3=0) {k n i j : Nat} (ok : i < s+2*k)
    (old : k≤n) (bank : start m k % 3 = start m n % 3)
    (lo : start m n ≤ j) (hi : 4*j ≤ 5*start m n) (res : j%3=start m n%3) :
    Power (j+start m n-slot m L k i) ↔ (k=n ∧ slot m L k i=j) := by
  have u : 8*slot m L k i ≤ 9*start m n := by
    rcases Nat.eq_or_lt_of_le old with rfl|prev
    · exact Nat.le_of_lt (fits big _ _ ok).2
    · have := earlier big ok prev; omega
  have t := timeslot (n:=m+n) (q:=j+start m n) (w:=slot m L k i)
    (by change 2 * start m n ≤ _ ∧ _ ≤ 9 * start m n; omega)
    (by change _ = (2*start m n)%3; omega)
    ((phase p k i).trans bank) u
  rw [t]
  change slot m L k i + start m n = _ ↔ _
  by_cases e : k=n
  · omega
  have := earlier big ok (show k<n by omega)
  omega

#print axioms recover
#print axioms offset
#print axioms no_write_echo
end CA.Echo
