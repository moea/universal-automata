import OnePort

/- The four-field schedule covers a
strictly larger interval than three fields plus a silent sentinel. Reuse its
recovery theorem, reinterpreting the field index. SerialFeedback checks the
writes of the serial controller. Serial/SerialFinal.lean closes the planar reduction. -/
namespace CA.OnePort.Three
open CA CA.Echo CA.Echo.Port CA.Diagonal.Pair CA.Diagonal.Pair.Echo

def Scheduled3 (m b : Nat) (W : Stream) : Prop :=
  ∀ w, W w = true → ∃ n i j, i < b+2*n ∧ j<3 ∧
    w = write (start m n) n (3*i+j)

theorem widen {m b : Nat} {W : Stream} (sw : Scheduled3 m b W) : Scheduled m b W := by
  intro w hw
  obtain ⟨n,i,j,hi,hj,rfl⟩ := sw w hw
  refine ⟨n,(3*i+j)/4,(3*i+j)%4,by omega,by omega,?_⟩
  congr 1
  omega

def field (m n i j : Nat) := write (start m n) n (3*i+j)
def probe (m n i j : Nat) := field m n i j + start m n

theorem cadence (m n i j : Nat) :
    field m n (i+1) j = field m n i j + 18 ∧
    field m (n+1) i j = probe m n i j + 63 := by
  unfold probe field
  rw [double,schedule]
  unfold write
  omega

variable {m b : Nat} (big : 8*(126+24*b)+1 ≤ 2^m) (even : m%2=0)
  {W A : Stream} (sw : Scheduled3 m b W) (sa : ∀ q, A q = true → q%6=4 ∨ q%6=5)
  (r : Nat) (hr : r ∈ [453,461])
include big even sw sa hr

theorem recovery (n i j : Nat) (hi : 3*i+j < 4*(b+2*n)) (on : A (probe m n i j) = true) :
    result r 176 0 W A (probe m n i j) = !(W (field m n i j)) := by
  have h : sample (start m n) (probe m n i j) := by
    unfold probe field
    conv => rhs; lhs; rhs; rw [show 3*i+j=4*((3*i+j)/4)+(3*i+j)%4 by omega]
    exact selected big even n _ _ (by omega) (by omega)
  rw [port_read big even r hr (widen sw) sa h on]
  unfold probe
  rw [Nat.add_sub_cancel]

theorem data (n i j : Nat) (hi : i < b+2*n) (hj : j<3) (on : A (probe m n i j) = true) :
    result r 176 0 W A (probe m n i j) = !(W (field m n i j)) :=
  recovery big even sw sa r hr n i j (by omega) on

theorem blank (n : Nat) (pos : 0<b) (on : A (probe m n (b+2*n) 0) = true) :
    result r 176 0 W A (probe m n (b+2*n) 0) = true := by
  rw [recovery big even sw sa r hr _ _ _ (by omega) on]
  cases hw : W (field m n (b+2*n) 0)
  · rfl
  obtain ⟨k,i,j,hi,hj,e⟩ := sw _ hw
  have t := room_for_word big n ((3*(b+2*n))/4) ((3*(b+2*n))%4) (by omega) (by omega)
  have u := room_for_word big k ((3*i+j)/4) ((3*i+j)%4) (by omega) (by omega)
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
