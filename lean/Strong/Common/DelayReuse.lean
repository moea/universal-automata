/-! # Reusing one power-of-two delay

Generation `k` of a word is written in slots `t + k*(D + c) + f`, where `D = 2^a` is the read
delay, `c` the constant lag from reading a field to writing its successor, and the field
offsets `f` are multiples of twelve below `L`. The echo law makes a write in slot `w` visible
in every slot `w + 2^b`. This file proves that as long as `m*c + L ≤ D` for every lag `m`
between two generations, (i) the only write that can reach a read slot at a power-of-two
delay is the field being read, at delay `D`, and (ii) no two write slots differ by a power of
two. The lag must satisfy `c % 12 ∈ {1, 2, 5, 7}`. -/
namespace CA.Echo.Reuse

theorem two_pow_pos : ∀ b : Nat, (0:Int) < 2^b
  | 0 => by decide
  | b+1 => by have := two_pow_pos b; rw [Int.pow_succ]; omega

theorem two_pow_mod12 : ∀ b : Nat,
    (2:Int)^b % 12 = 1 ∨ (2:Int)^b % 12 = 2 ∨ (2:Int)^b % 12 = 4 ∨ (2:Int)^b % 12 = 8
  | 0 => by decide
  | b+1 => by have := two_pow_mod12 b; rw [Int.pow_succ]; omega

theorem two_pow_mod3 : ∀ b : Nat, (2:Int)^b % 3 = 1 ∨ (2:Int)^b % 3 = 2
  | 0 => by decide
  | b+1 => by have := two_pow_mod3 b; rw [Int.pow_succ]; omega

theorem two_pow_add (a : Nat) : ∀ e : Nat, (2:Int)^(a+e) = 2^a * 2^e
  | 0 => by simp
  | e+1 => by
      have h := two_pow_add a e
      have : a + (e+1) = (a+e) + 1 := by omega
      rw [this, Int.pow_succ, h, Int.pow_succ, Int.mul_assoc]

theorem two_pow_le (a : Nat) : ∀ d : Nat, (2:Int)^a ≤ 2^(a+d)
  | 0 => by simp
  | d+1 => by
      have h := two_pow_le a d
      have p := two_pow_pos (a+d)
      have : a + (d+1) = (a+d) + 1 := by omega
      rw [this, Int.pow_succ]; omega

/-- Two powers of two are equal or differ by a factor of at least two. -/
theorem two_pow_cases (a b : Nat) :
    2 * (2:Int)^b ≤ 2^a ∨ b = a ∨ 2 * (2:Int)^a ≤ 2^b := by
  rcases Nat.lt_trichotomy b a with h | h | h
  · left
    have := two_pow_le (b+1) (a - (b+1))
    have e : b + 1 + (a - (b+1)) = a := by omega
    rw [e, Int.pow_succ] at this; omega
  · right; left; exact h
  · right; right
    have := two_pow_le (a+1) (b - (a+1))
    have e : a + 1 + (b - (a+1)) = b := by omega
    rw [e, Int.pow_succ] at this; omega

/-- If `X*k` lies strictly between `-X` and `X` with `X > 0`, then `k = 0`. -/
theorem small_multiple (X k : Int) (hX : 0 < X) (lo : -X < X * k) (hi : X * k < X) : k = 0 := by
  rcases Int.lt_trichotomy k 0 with h | h | h
  · have : X * k ≤ X * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · exact h
  · have : X * 1 ≤ X * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- **Clean reads within one level.** A read of field `f` of generation `k` happens in slot
`q = t + k*(D+c) + f + D`. Another write slot is `w = t + k'*(D+c) + f'`. With `m = k - k'`
and `δ = f - f'`, `q - w = m*(D+c) + δ + D`. If this is a power of two then the write is the
field being read and the delay is `D`. Generations not yet written have `m ≤ -2` and give a
negative difference, so `m ≥ -1` covers every write made before the read. -/
theorem reuse_read (a b : Nat) (c L m δ : Int)
    (hc : c % 12 = 1 ∨ c % 12 = 2 ∨ c % 12 = 5 ∨ c % 12 = 7) (hc0 : 0 < c)
    (hL : 2 * L ≤ 2^a) (hδ : δ % 12 = 0) (lo : -L < δ) (hi : δ < L)
    (hm : -1 ≤ m) (hG : m * c + L ≤ 2^a)
    (h : m * (2^a + c) + δ + 2^a = 2^b) : m = 0 ∧ δ = 0 ∧ b = a := by
  have hX := two_pow_pos a
  have hY12 := two_pow_mod12 b
  rcases Int.lt_trichotomy m 0 with hneg | hzero | hpos
  · -- the generation being written now
    have hm1 : m = -1 := by omega
    subst hm1
    exfalso; omega
  · subst hzero
    rcases two_pow_cases a b with h1 | h1 | h1
    · exfalso; omega
    · subst h1; exact ⟨rfl, by omega, rfl⟩
    · exfalso; omega
  · exfalso
    have hmX : 1 * (2:Int)^a ≤ m * 2^a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hmc : 1 * c ≤ m * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.mul_add] at h
    have hba : a < b := by
      rcases Nat.lt_or_ge a b with g | g
      · exact g
      · have := two_pow_le b (a - b)
        have e : b + (a - b) = a := by omega
        rw [e] at this; omega
    have hsplit := two_pow_add a (b - a)
    have e1 : a + (b - a) = b := by omega
    rw [e1] at hsplit
    have hE : (2:Int)^(b - a) = 2^(b - a - 1) * 2 := by
      have : b - a = (b - a - 1) + 1 := by omega
      rw [this, Int.pow_succ]
      have : b - a - 1 + 1 - 1 = b - a - 1 := by omega
      rw [this]
    have hF := two_pow_pos (b - a - 1)
    -- X * (E - (m+1)) = m*c + δ
    have key : (2:Int)^a * ((2:Int)^(b - a) - (m + 1)) = m * c + δ := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_comm ((2:Int)^a) m, ← hsplit]; omega
    have k0 := small_multiple ((2:Int)^a) ((2:Int)^(b - a) - (m + 1)) hX (by omega) (by omega)
    rw [k0, Int.mul_zero] at key
    have hm2 : m = 2 * (2:Int)^(b - a - 1) - 1 := by omega
    have hmc2 : m * c = 2 * ((2:Int)^(b - a - 1) * c) - c := by
      rw [hm2, Int.sub_mul, Int.one_mul, Int.mul_assoc]
    have par : c % 2 = 0 ∨ c % 2 = 1 := by omega
    rcases par with ev | od
    · -- an even lag: compare modulo four
      have hc2 : c = 2 * (c / 2) := by omega
      have e : (2:Int)^(b - a - 1) * c = 2 * ((2:Int)^(b - a - 1) * (c / 2)) := by
        conv => lhs; rw [hc2]
        rw [Int.mul_left_comm]
      omega
    · omega

/-- **Admissible writes within one level.** Two write slots `m ≥ 0` generations apart with
field difference `δ` differ by `m*(D+c) + δ`, which is never a power of two. -/
theorem reuse_write (a b : Nat) (c L m δ : Int)
    (hc : c % 12 = 1 ∨ c % 12 = 2 ∨ c % 12 = 5 ∨ c % 12 = 7) (hc0 : 0 < c)
    (hL : 2 * L ≤ 2^a) (hδ : δ % 12 = 0) (lo : -L < δ) (hi : δ < L)
    (hm : 0 ≤ m) (hG : m * c + L ≤ 2^a)
    (h : m * (2^a + c) + δ = 2^b) : False := by
  have hX := two_pow_pos a
  have hY12 := two_pow_mod12 b
  rcases Int.lt_trichotomy m 0 with hneg | hzero | hpos
  · omega
  · subst hzero; omega
  · have hmX : 1 * (2:Int)^a ≤ m * 2^a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hmc : 1 * c ≤ m * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.mul_add] at h
    have hba : a ≤ b := by
      rcases Nat.lt_or_ge b a with g | g
      · have := two_pow_le (b+1) (a - (b+1))
        have e : b + 1 + (a - (b+1)) = a := by omega
        rw [e, Int.pow_succ] at this; omega
      · exact g
    have hsplit := two_pow_add a (b - a)
    have e1 : a + (b - a) = b := by omega
    rw [e1] at hsplit
    have hE3 := two_pow_mod3 (b - a)
    have key : (2:Int)^a * ((2:Int)^(b - a) - m) = m * c + δ := by
      rw [Int.mul_sub, Int.mul_comm ((2:Int)^a) m, ← hsplit]; omega
    have k0 := small_multiple ((2:Int)^a) ((2:Int)^(b - a) - m) hX (by omega) (by omega)
    rw [k0, Int.mul_zero] at key
    have hmE : m = (2:Int)^(b - a) := by omega
    have prod : ((2:Int)^(b - a) * c) % 3 ≠ 0 := by
      rw [Int.mul_emod]
      have hc3 : c % 3 = 1 ∨ c % 3 = 2 := by omega
      rcases hE3 with h1 | h1 <;> rcases hc3 with h2 | h2 <;> rw [h1, h2] <;> decide
    rw [hmE] at key
    omega

/-- The number of generations one delay supports: with `G` generations, every lag satisfies
`m ≤ G - 1`, so `(G-1)*c + L ≤ 2^a` is the hypothesis used above. -/
theorem lag_bound (c L m G X : Int) (hc0 : 0 < c) (hm : m ≤ G - 1)
    (hG : (G - 1) * c + L ≤ X) : m * c + L ≤ X := by
  have : m * c ≤ (G - 1) * c := Int.mul_le_mul_of_nonneg_right hm (by omega)
  omega

/-- A number strictly between a power of two and its double is not a power of two. This is
the step that makes one dominant long delay separate two stretches of short delays. -/
theorem between_pows (s b : Nat) (x : Int) (lo : (2:Int)^s < x) (hi : x < 2 * 2^s) :
    x ≠ 2^b := by
  intro h
  rcases two_pow_cases s b with h1 | h1 | h1
  · have := two_pow_pos b; omega
  · subst h1; omega
  · omega

#print axioms reuse_read
#print axioms reuse_write
#print axioms between_pows
end CA.Echo.Reuse
