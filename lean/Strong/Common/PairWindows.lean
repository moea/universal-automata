import PairEcho

/-! The central window after an arbitrary slot. A fresh write is the only
possible contribution. The off-slot gaps also cover the fresh write. -/
namespace CA.Diagonal.Pair.Echo

private theorem match_now (k m h : Nat) : m*2^k = h*2^k ↔ m=h := by
  constructor
  · exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k)
  · intro e; rw [e]

theorem local_after (k : Nat) (hk : 1 ≤ k) (L : List Nat) (h d : Nat)
    (bound : d < 2^k) (x : Int)
    (xl : 1+(d : Int)-(↑(2^k : Nat) : Int) < x) (xr : x < (↑(2^k : Nat) : Int)-d) :
    field k L (h*2^k+d) x x = (fire k L (h*2^k) && clock d x) := by
  rw [superpose _ _ _ hk]
  induction L with
  | nil => rfl
  | cons m ms ih =>
    have a : (if m*2^k ≤ h*2^k+d then clock (h*2^k+d-m*2^k) x else false) =
        (decide (m*2^k = h*2^k) && clock d x) := by
      by_cases e : m=h
      · subst m
        simp
      have y := quiet_after k hk [m] h d bound (by simp; omega) x xl xr
      rw [superpose _ _ _ hk,fold,fold,Bool.xor_false] at y
      rw [y,decide_eq_false (by rw [match_now]; exact e),Bool.false_and]
    rw [fold,a,ih]
    unfold fire
    rw [fold]
    cases clock d x <;> simp

theorem clear_after (k p : Nat) (hk : 1 ≤ k) (hp : 2^p*2 ≤ 2^k)
    (L : List Nat) (h d : Nat) (lo : 2^p ≤ d) (hi : d < 2^p*2) (x : Int)
    (xl : 1+(d : Int)-2*(↑(2^p : Nat) : Int) < x)
    (xr : x < 2*(↑(2^p : Nat) : Int)-d) :
    field k L (h*2^k+d) x x = false := by
  rw [local_after k hk L h d (by omega) x (by omega) (by omega),
      clock_gap p d lo x (by omega) xr,Bool.and_false]

theorem first_corridor (k : Nat) (hk : 2 ≤ k) (L : List Nat) (h d : Nat)
    (lo : 2^k ≤ 4*d) (hi : 2*d < 2^k) (x : Int)
    (xl : 2+2*(d : Int)-(↑(2^k : Nat) : Int) < 2*x)
    (xr : 2*x < (↑(2^k : Nat) : Int)-2*d) :
    field k L (h*2^k+d) x x = false := by
  have hq : 2^k=2^(k-2)*4 := by
    rw [←show (2:Nat)^2=4 by decide,←Nat.pow_add,show k-2+2=k by omega]
  exact clear_after k (k-2) (by omega) (by omega) L h d (by omega) (by omega) x (by omega) (by omega)

theorem second_corridor (k : Nat) (hk : 1 ≤ k) (L : List Nat) (h d : Nat)
    (lo : 2^k ≤ 2*d) (hi : d < 2^k) (x : Int)
    (xl : 1+(d : Int)-(↑(2^k : Nat) : Int) < x)
    (xr : x < (↑(2^k : Nat) : Int)-d) :
    field k L (h*2^k+d) x x = false := by
  have hq : 2^k=2^(k-1)*2 := by
    rw [←Nat.pow_succ,show (k-1).succ=k by omega]
  exact clear_after k (k-1) hk (by omega) L h d (by omega) (by omega) x (by omega) (by omega)

#print axioms local_after
#print axioms first_corridor
#print axioms second_corridor
end CA.Diagonal.Pair.Echo
