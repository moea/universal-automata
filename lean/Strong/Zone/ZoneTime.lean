import ZoneCount
import ZoneMarkerReduction
import SourceTime

/-! The tick of the first hit in terms of the source machine. All bounds are
explicit polynomials in the number `N` of its states, the number `s` of tape
cells beside the scanned one and the number `t` of its steps. -/
namespace CA.ZoneLine.Planar
open Rule54Lean Tag SourceMachine U15Universal
open Gate Gate.Node Gate.Node.System
open RadiusLower (size)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

/-- A bound on the tick of the first hit. -/
def tickBound (N s t : Nat) : Nat := 2^269*(N^6*(t+1)^4*(s+t+3)^8)

/-- A bound on the taxicab distance of a live cell of the start from the origin. -/
def startBound (N s : Nat) : Nat := 2^235*((N*N+s)*(N*N+s))

theorem tickBound_mono {N s t u : Nat} (h : t ≤ u) : tickBound N s t ≤ tickBound N s u :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))
    (Nat.pow_le_pow_left (by omega) 8))

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

/-- U15 stops after a number of moves whose first hit is below the bound. -/
theorem polynomial_time (t : Nat) (stop : StopsIn (sourceStep M) t z) :
    ∃ m, StopsIn (tmStep u15) m (compile M 0 z) ∧ time M z m < tickBound N (size z.2) t := by
  obtain ⟨m,hm,halt⟩ := Stream15.Moves.moves M z t stop
  refine ⟨m,halt,Nat.lt_of_lt_of_le (time_bound M z m) ?_⟩
  have hw := Stream15.Moves.width_le M z
  have pos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) z.1.isLt
  generalize (Stream15.input M z).row.length+2 = L at hw ⊢
  have e : N^6*(t+1)^4*(size z.2+t+3)^8 =
      ((N*N*N)*(((t+1)*((size z.2+t+3)*(size z.2+t+3)))*((t+1)*((size z.2+t+3)*(size z.2+t+3)))))*
      ((N*N*N)*(((t+1)*((size z.2+t+3)*(size z.2+t+3)))*((t+1)*((size z.2+t+3)*(size z.2+t+3))))) := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  unfold tickBound
  rw [e]
  have k1 : size z.2+t+3 ≤ (size z.2+t+3)*(size z.2+t+3) := Nat.le_mul_of_pos_left _ (by omega)
  have k2 : (size z.2+t+3)*(size z.2+t+3) ≤ (t+1)*((size z.2+t+3)*(size z.2+t+3)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  generalize (t+1)*((size z.2+t+3)*(size z.2+t+3)) = K at hm k2 ⊢
  have n1 : 1 ≤ N*N := Nat.mul_pos pos pos
  have n2 : N*N ≤ N*N*N := Nat.le_mul_of_pos_right _ pos
  have k3 : K ≤ K*K := Nat.le_mul_of_pos_left _ (by omega)
  have y1 : N*N*N ≤ N*N*N*(K*K) := Nat.le_mul_of_pos_right _ (by omega)
  have y2 : K*K ≤ N*N*N*(K*K) := Nat.le_mul_of_pos_left _ (by omega)
  generalize N*N*N*(K*K) = Y at hm y1 y2 ⊢
  have l : L ≤ 2^19*Y := by omega
  have l2 := Nat.mul_le_mul l l
  have m2 := Nat.mul_le_mul hm hm
  have c1 : 2^19*Y*(2^19*Y) = 2^38*(Y*Y) := by rw [Nat.mul_mul_mul_comm]
  have c2 : 2^32*Y*(2^32*Y) = 2^64*(Y*Y) := by rw [Nat.mul_mul_mul_comm]
  rw [c1] at l2
  rw [c2] at m2
  have y3 : 1 ≤ Y*Y := Nat.mul_pos (by omega) (by omega)
  omega

/-- **A polynomial first hit.** If the source machine stops after `t` steps,
the origin is dark before some tick below the bound and live at that tick. -/
theorem polynomial_hit (t : Nat) (stop : StopsIn (sourceStep M) t z) :
    ∃ n, n < tickBound N (size z.2) t ∧
      run hostRule n (draw (anySites M z)) 0 0 = true ∧
      ∀ k, k < n → run hostRule k (draw (anySites M z)) 0 0 = false := by
  obtain ⟨m,halt,le⟩ := polynomial_time M z t stop
  exact ⟨time M z m,le,first_time M z m halt⟩

theorem polynomial_hit_dual (t : Nat) (stop : StopsIn (sourceStep M) t z) :
    ∃ n, n < tickBound N (size z.2) t ∧
      run dualRule n (neg (draw (anySites M z))) 0 0 = false ∧
      ∀ k, k < n → run dualRule k (neg (draw (anySites M z))) 0 0 = true := by
  obtain ⟨n,b,hit⟩ := polynomial_hit M z t stop
  exact ⟨n,b,HitTimes.first_dual exchange hit⟩

/-- **Halting with a time limit.** If the source machine stops within `t`
steps or not at all, then it stops exactly when the origin is live at some
tick below a limit that is computed from `N`, `s` and `t`. -/
theorem time_limit (t : Nat)
    (decided : ∀ k, StopsIn (sourceStep M) k z → k ≤ t) :
    (∃ k, StopsIn (sourceStep M) k z) ↔
    ∃ n, n < tickBound N (size z.2) t ∧ run hostRule n (draw (anySites M z)) 0 0 = true := by
  constructor
  · rintro ⟨k,stop⟩
    obtain ⟨n,b,hit,_⟩ := polynomial_hit M z k stop
    exact ⟨n,Nat.lt_of_lt_of_le b (tickBound_mono (decided k stop)),hit⟩
  · rintro ⟨n,_,hit⟩
    exact (any_tick M z).mpr ⟨n,hit⟩

theorem time_limit_dual (t : Nat)
    (decided : ∀ k, StopsIn (sourceStep M) k z → k ≤ t) :
    (∃ k, StopsIn (sourceStep M) k z) ↔
    ∃ n, n < tickBound N (size z.2) t ∧ run dualRule n (neg (draw (anySites M z))) 0 0 = false := by
  constructor
  · rintro ⟨k,stop⟩
    obtain ⟨n,b,hit,_⟩ := polynomial_hit_dual M z k stop
    exact ⟨n,Nat.lt_of_lt_of_le b (tickBound_mono (decided k stop)),hit⟩
  · rintro ⟨n,_,hit⟩
    exact (any_tick_dual M z).mpr ⟨n,hit⟩

/-- The start lies in a diamond of quadratic radius. -/
theorem start_bound (x y : Int) (far : startBound N (size z.2) < dist x y) :
    draw (anySites M z) x y = false := by
  apply any_radius_bound
  refine Nat.lt_of_le_of_lt ?_ far
  have hw := Stream15.Moves.width_le M z
  have pos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) z.1.isLt
  have n1 : 1 ≤ N*N := Nat.mul_pos pos pos
  unfold startBound
  generalize (Stream15.input M z).row.length+2 = L at hw ⊢
  have l : L ≤ 2^18*(N*N+size z.2) := by omega
  have y : 1 ≤ N*N+size z.2 := by omega
  generalize N*N+size z.2 = Y at l y ⊢
  have l2 := Nat.mul_le_mul l l
  rw [show 2^18*Y*(2^18*Y) = 2^36*(Y*Y) by rw [Nat.mul_mul_mul_comm]] at l2
  have y2 : 1 ≤ Y*Y := Nat.mul_pos y y
  omega

/-- With a second terminal at a large odd distance, the first occurrence of the
four-site pattern comes at the same polynomial tick as the first hit at the
origin. The distance does not depend on the machine or the tape. -/
theorem polynomial_marker : ∃ D : Int, ∀ L : Int, D < L → L%2 = 1 →
    ∀ {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape) (t : Nat), StopsIn (sourceStep M) t z →
    ∃ n, n < tickBound N (size z.2) t ∧ Marked.seen M z L n ∧
      run hostRule n (Marked.seedWith M z L) 0 0 = true ∧
      ∀ k, k < n → ¬ Marked.seen M z L k ∧ run hostRule k (Marked.seedWith M z L) 0 0 = false := by
  obtain ⟨D,av⟩ := Marked.available
  refine ⟨D,fun L gap odd => ?_⟩
  obtain ⟨B,cfg⟩ := av L gap odd
  intro N M z t stop
  obtain ⟨m,halt,le⟩ := polynomial_time M z t stop
  exact ⟨time M z m,le,Marked.first M z cfg m halt⟩

#print axioms polynomial_hit
#print axioms polynomial_marker
#print axioms polynomial_hit_dual
#print axioms time_limit
#print axioms time_limit_dual
#print axioms start_bound
end CA.ZoneLine.Planar
