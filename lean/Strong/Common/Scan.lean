import ThreeFields

/- The isolated serial data probes may be a single fixed periodic stream.
While looking for the word start, consult only the phase matching the epoch. -/
namespace CA.OnePort.Three
open CA CA.Echo CA.Echo.Port CA.Diagonal.Pair CA.Diagonal.Pair.Echo

def poll (q : Nat) := decide (q%6=4 ∨ q%6=5)

theorem phase (q : Nat) (h : poll q = true) : q%6=4 ∨ q%6=5 := of_decide_eq_true h

theorem probes {T q : Nat} (h : sample T q) : poll q = true := by
  unfold poll
  apply decide_eq_true
  have ph := h.2.2
  split at ph <;> omega

variable {m b : Nat} (big : 8*(126+24*b)+1 ≤ 2^m) (even : m%2=0)
  {W : Stream} (sw : Scheduled3 m b W) (r : Nat) (hr : r ∈ [453,461])
include big even sw hr

theorem quietPrefix (n q : Nat) (s : sample (start m n) q) (early : q < probe m n 0 0) :
    result r 176 0 W poll q = true := by
  rw [port_read big even r hr (widen sw) phase s (probes s)]
  cases hw : W (q-start m n)
  · rfl
  obtain ⟨k,i,j,hi,hj,e⟩ := (widen sw) _ hw
  have f := room_for_word big k i j hi hj
  obtain ⟨lo,upper,_⟩ := s
  by_cases same : n=k
  · subst k
    unfold probe field write at early
    unfold write at e
    omega
  rcases Nat.lt_or_gt_of_ne same with p | p
  · have h : start m (n+1) ≤ start m k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [double] at h
    omega
  · have h : start m (k+1) ≤ start m n := Nat.pow_le_pow_right (by decide) (by omega)
    rw [double] at h
    omega

omit sw hr in
theorem phaseOn (n i j : Nat) (hi : 3*i+j < 4*(b+2*n)) : poll (probe m n i j) = true := by
  apply probes (T:=start m n)
  unfold probe field
  conv => rhs; lhs; rhs; rw [show 3*i+j=4*((3*i+j)/4)+(3*i+j)%4 by omega]
  exact selected big even n _ _ (by omega) (by omega)

theorem dataScan (n i j : Nat) (hi : i < b+2*n) (hj : j<3) :
    result r 176 0 W poll (probe m n i j) = !(W (field m n i j)) :=
  data big even sw phase r hr n i j hi hj (phaseOn big even _ _ _ (by omega))

theorem blankScan (n : Nat) (pos : 0<b) :
    result r 176 0 W poll (probe m n (b+2*n) 0) = true :=
  blank big even sw phase r hr n pos (phaseOn big even _ _ _ (by omega))

#print axioms quietPrefix
#print axioms dataScan
#print axioms blankScan
end CA.OnePort.Three
