import OnePort

/- Simultaneous access to all three fields. The first unused validity
field serves as a sentinel, so no fourth end flag is needed. -/
namespace CA.OnePort.Three
open CA CA.Echo CA.Echo.Port CA.Diagonal.Pair CA.Diagonal.Pair.Echo

abbrev Scheduled3 := Scheduled

def field (m n i j : Nat) := write (start m n) n (3*i+j)
def probe (m n i j : Nat) := field m n i j + start m n

theorem cadence (m n i j : Nat) :
    field m n (i+1) j = field m n i j + 18 ∧
    field m (n+1) i j = probe m n i j + 21 := by
  unfold probe field
  rw [double,schedule]
  unfold write
  omega

variable {m b : Nat} (big : max 114 (36*b+49)+1 ≤ 2^m) (even : m%2=0)
  {W A : Stream} (sw : Scheduled3 m b W) (sa : ∀ q, A q = true → q%6=4 ∨ q%6=5)
  (r : Nat) (hr : r ∈ [453,461])
include big even sw sa hr

theorem recovery (n i j : Nat) (hi : 3*i+j ≤ 3*(b+2*n)) (on : A (probe m n i j) = true) :
    result r 176 0 W A (probe m n i j) = !(W (field m n i j)) := by
  have h : sample (start m n) (probe m n i j) := by
    unfold probe field
    exact selected big even n _ hi
  rw [port_read big even r hr sw sa h on]
  unfold probe
  rw [Nat.add_sub_cancel]

theorem data (n i j : Nat) (hi : i < b+2*n) (hj : j<3) (on : A (probe m n i j) = true) :
    result r 176 0 W A (probe m n i j) = !(W (field m n i j)) :=
  recovery big even sw sa r hr n i j (by omega) on

theorem blank (n : Nat) (on : A (probe m n (b+2*n) 0) = true) :
    result r 176 0 W A (probe m n (b+2*n) 0) = true := by
  rw [recovery big even sw sa r hr _ _ _ (by omega) on]
  cases hw : W (field m n (b+2*n) 0)
  · rfl
  obtain ⟨k,i,j,hi,hj,e⟩ := sw _ hw
  have t := room_for_word big n (3*(b+2*n)) (by omega)
  have u := room_for_word big k (3*i+j) (by omega)
  unfold field write at e
  unfold write at t u
  by_cases same : n=k
  · subst k; omega
  rcases Nat.lt_or_gt_of_ne same with p | p
  · have h : start m (n+1) ≤ start m k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [double] at h
    omega
  · have h : start m (k+1) ≤ start m n := Nat.pow_le_pow_right (by decide) (by omega)
    rw [double] at h
    omega

#print axioms data
#print axioms blank
end CA.OnePort.Three
