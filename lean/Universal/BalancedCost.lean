/-! Dimensions of the two lookup tables and the cost of a round.

For q ≥ 2, k is the least number of bits that encode a state. A indexes
the high digit of the centre state and B the low digit. B has C output
lanes for each input, so the two row counts balance near m = √(q C).
-/
namespace CA.Balanced

def k (q : Nat) := (q - 1).log2 + 1
def C (q : Nat) := 2 * k q + 1
def m (q : Nat) := min q ((q * C q).sqrt + 1)
def n (q : Nat) := (q - 1) / m q + 1
def M (q : Nat) := max (q * q * m q) (q * q * n q * C q)
def h (q : Nat) := 2 + 16 * q + 4 * M q
def L (q : Nat) := 2 * h q

variable {q : Nat}

theorem k_pos (_hq : 2 ≤ q) : 0 < k q := Nat.succ_pos _

theorem k_lt (hq : 2 ≤ q) : k q < q := by
  have := (Nat.log2_lt (show q - 1 ≠ 0 by omega)).mpr Nat.lt_two_pow_self
  unfold k
  omega

theorem states_le_pow (hq : 2 ≤ q) : q ≤ 2 ^ k q := by
  have : q - 1 < 2 ^ k q := Nat.lt_log2_self
  omega

theorem k_minimal (hq : 2 ≤ q) {b : Nat} (fits : q ≤ 2 ^ b) : k q ≤ b :=
  (Nat.log2_lt (show q - 1 ≠ 0 by omega)).mpr (by omega)

theorem m_pos (hq : 2 ≤ q) : 0 < m q := by unfold m; omega

theorem n_pos (_hq : 2 ≤ q) : 0 < n q := Nat.succ_pos _

theorem L_pos (_hq : 2 ≤ q) : 0 < L q := by unfold L h; omega

theorem m_le_q (_hq : 2 ≤ q) : m q ≤ q := Nat.min_le_left _ _

theorem n_le_q (hq : 2 ≤ q) : n q ≤ q := by
  have := Nat.div_le_self (q - 1) (m q)
  unfold n
  omega

theorem q_le_mul (hq : 2 ≤ q) : q ≤ m q * n q := by
  have := (Nat.div_lt_iff_lt_mul (m_pos hq)).mp
    (show (q - 1) / m q < n q from Nat.lt_succ_self _)
  rw [Nat.mul_comm]
  omega

/-- Both row counts, after cancelling the common q² factor. -/
theorem split_bound (hq : 2 ≤ q) :
    m q ≤ 2 * (q * C q).sqrt ∧ n q * C q ≤ 2 * (q * C q).sqrt := by
  let s := (q * C q).sqrt
  have root : q * C q < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have small : k q + 1 ≤ s := by
    apply Nat.le_of_not_lt
    intro h
    have a : s + 1 ≤ q := by have := k_lt hq; omega
    have b : s + 1 ≤ C q := by unfold C; omega
    exact Nat.not_lt_of_ge (Nat.mul_le_mul a b) root
  constructor
  · unfold m
    omega
  by_cases cap : q ≤ s + 1
  · have one : n q = 1 := by
      rw [n, m, Nat.min_eq_left cap, Nat.div_eq_of_lt (by omega)]
    rw [one, Nat.one_mul]
    change C q ≤ 2 * s
    unfold C
    omega
  · have eq : m q = s + 1 := Nat.min_eq_right (by omega)
    have lanes : C q < s + 1 := Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show s + 1 ≤ q by omega)) root)
    have rows : (q - 1) / m q * C q < s + 1 := by
      apply Nat.lt_of_mul_lt_mul_left (a := m q)
      rw [← Nat.mul_assoc, eq]
      exact Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_div_le _ _) (Nat.sub_le _ _))) root
    rw [n, Nat.succ_mul]
    omega

theorem M_bound (hq : 2 ≤ q) : M q ≤ q * q * (2 * (q * C q).sqrt) := by
  obtain ⟨a, b⟩ := split_bound hq
  rw [M, Nat.mul_assoc (q * q) (n q)]
  exact Nat.max_le.mpr ⟨Nat.mul_le_mul_left _ a, Nat.mul_le_mul_left _ b⟩

theorem M_ge (hq : 2 ≤ q) : 6 * q ≤ M q := by
  have lanes : 3 ≤ C q := by have := k_pos hq; unfold C; omega
  calc
    6 * q = q * 2 * 1 * 3 := by grind
    _ ≤ q * q * n q * C q :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) (n_pos hq)) lanes
    _ ≤ M q := Nat.le_max_right _ _

/-- A bound on the square of the scheduled delay, which is twice the side.
This arithmetic estimate is independent of the signal dynamics. -/
theorem cost_bound (hq : 2 ≤ q) :
    (2 * L q)^2 ≤ 9408 * q^5 * (q.log2 + 1) := by
  have log : k q ≤ q.log2 + 1 := k_minimal hq (Nat.le_of_lt Nat.lt_log2_self)
  have lanes : C q ≤ 3 * (q.log2 + 1) := by unfold C; omega
  have delay : 2 * L q ≤ 28 * M q := by have := M_ge hq; unfold L h; omega
  let s := (q * C q).sqrt
  calc
    (2 * L q)^2 ≤ (28 * (q * q * (2 * s)))^2 :=
      Nat.pow_le_pow_left (Nat.le_trans delay (Nat.mul_le_mul_left _ (M_bound hq))) _
    _ = 3136 * q^4 * (s * s) := by grind
    _ ≤ 3136 * q^4 * (q * C q) := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
    _ ≤ 3136 * q^4 * (q * (3 * (q.log2 + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lanes)
    _ = 9408 * q^5 * (q.log2 + 1) := by grind

theorem side_bound (hq : 2 ≤ q) :
    (L q)^2 ≤ 2352 * q^5 * (q.log2 + 1) := by
  have delay := cost_bound hq
  rw [Nat.mul_pow, Nat.mul_assoc 9408] at delay
  rw [Nat.mul_assoc 2352]
  omega

#print axioms cost_bound
#print axioms side_bound
end CA.Balanced
