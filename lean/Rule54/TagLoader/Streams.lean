import TagLoader.Basic
/-!
# Three streams under repeated prefix sums modulo two

The loader keeps three bit streams of length `N = 2^k` side by side.  One
update replaces the concatenated `3N` bits by their running sums modulo two.
Read as an array `arr s i` (time `s`, coordinate `i`), the update is

  `arr (s+1) (i+1) = arr (s+1) i xor arr s (i+1)`,   `arr (s+1) 0 = false`.

We define the array from its last column by differencing in time with period
`4N`.  Because `4N` is a power of two, `3N` differences annihilate the last
column, so column `0` vanishes, and the columns `N`, `2N`, `3N` can be
prescribed on `N` consecutive times.  No binomial coefficient is needed.
-/
namespace TagLoader

theorem xor_cancel (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_solve {x y z : Bool} (h : x = (y ^^ z)) : y = (x ^^ z) := by
  subst h; cases y <;> cases z <;> rfl

/-- A sequence of period `P`. -/
def Periodic (P : Nat) (f : Nat → Bool) : Prop := ∀ t, f (t + P) = f t

theorem Periodic.mul {P : Nat} {f : Nat → Bool} (h : Periodic P f) (n t : Nat) :
    f (t + n * P) = f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : t + (n + 1) * P = (t + n * P) + P := by rw [Nat.succ_mul]; omega
    rw [e, h, ih]

/-- Difference with the value `s` places later. -/
def Es (s : Nat) (f : Nat → Bool) : Nat → Bool := fun t => (f t ^^ f (t + s))

/-- `m` differences. -/
def EsPow (s : Nat) : Nat → (Nat → Bool) → Nat → Bool
  | 0, f => f
  | m+1, f => Es s (EsPow s m f)

theorem EsPow_add (s m n : Nat) (f : Nat → Bool) :
    EsPow s (m + n) f = EsPow s m (EsPow s n f) := by
  induction m with
  | zero => simp [EsPow]
  | succ m ih =>
    have e : m + 1 + n = (m + n) + 1 := by omega
    rw [e]; simp [EsPow, ih]

theorem Es_Es (u : Nat) (f : Nat → Bool) : Es u (Es u f) = Es (2 * u) f := by
  funext t
  have e : t + u + u = t + 2 * u := by omega
  simp only [Es, e]
  exact xor_cancel _ _ _

/-- Squaring in characteristic two: `2^k` differences at lag `s` make one
difference at lag `2^k * s`. -/
theorem EsPow_pow2 (s : Nat) : ∀ (k : Nat) (f : Nat → Bool),
    EsPow s (2 ^ k) f = Es (2 ^ k * s) f
  | 0, f => by simp [EsPow]
  | k+1, f => by
    have e : 2 ^ (k+1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have e' : 2 ^ (k+1) * s = 2 * (2 ^ k * s) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [e', ← Es_Es, ← EsPow_pow2 s k f, ← EsPow_pow2 s k, ← EsPow_add, ← e]

theorem Periodic.es {P : Nat} {f : Nat → Bool} (h : Periodic P f) (s : Nat) :
    Periodic P (Es s f) := by
  intro t
  have e : t + P + s = (t + s) + P := by omega
  simp [Es, h t, e, h (t + s)]

theorem Periodic.esPow {P : Nat} {f : Nat → Bool} (h : Periodic P f) (s : Nat) :
    ∀ m, Periodic P (EsPow s m f)
  | 0 => h
  | m+1 => (Periodic.esPow h s m).es s

/-- With period `P`, `2^k ≤ P` backward differences compare with the value
`P - 2^k` places later. -/
theorem EsPow_pow2_periodic {P k : Nat} (hk : 2 ^ k ≤ P) {f : Nat → Bool}
    (hf : Periodic P f) (t : Nat) :
    EsPow (P - 1) (2 ^ k) f t = (f t ^^ f (t + (P - 2 ^ k))) := by
  rw [EsPow_pow2]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = m + 1 := ⟨2 ^ k - 1, by omega⟩
  rw [hm] at hk ⊢
  cases P with
  | zero => omega
  | succ P' =>
    have e : (m + 1) * (P' + 1 - 1) = (P' + 1 - (m + 1)) + m * (P' + 1) := by
      rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ]; omega
    simp only [Es, e]
    rw [← Nat.add_assoc, hf.mul]

/-! ### The prescribed last column -/

/-- The four windows of the last column.  `c` and `d` list the digits to be
delivered by the first and second stream; the third stream fires once, at the
`N`-th update. -/
def Gq (N : Nat) (c d : Nat → Bool) (q r : Nat) : Bool :=
  match q with
  | 0 => decide (r + 1 = N)
  | 1 => (decide (r + 1 = N) ^^ (c r ^^ d r))
  | 2 => (decide (r + 1 = N) ^^ c r)
  | _ => (decide (r + 1 = N) ^^ d r)

/-- The last column, of period `4N`. -/
def G0 (N : Nat) (c d : Nat → Bool) (s : Nat) : Bool := Gq N c d ((s / N) % 4) (s % N)

theorem G0_shift {N : Nat} (hN : 0 < N) (c d : Nat → Bool) (s j : Nat) :
    G0 N c d (s + j * N) = Gq N c d ((s / N + j) % 4) (s % N) := by
  simp [G0, Nat.add_mul_div_right s j hN, Nat.add_mul_mod_self_right]

theorem G0_periodic {N : Nat} (hN : 0 < N) (c d : Nat → Bool) :
    Periodic (4 * N) (G0 N c d) := by
  intro s
  have h := G0_shift hN c d s 4
  have e : (s / N + 4) % 4 = (s / N) % 4 := by omega
  rw [h, e]; rfl

theorem Gq_sum (N : Nat) (c d : Nat → Bool) (q r : Nat) :
    ((Gq N c d (q % 4) r ^^ Gq N c d ((q + 3) % 4) r) ^^
      (Gq N c d ((q + 2) % 4) r ^^ Gq N c d ((q + 1) % 4) r)) = false := by
  have h4 : q % 4 < 4 := Nat.mod_lt _ (by decide)
  have e1 : (q + 1) % 4 = (q % 4 + 1) % 4 := by omega
  have e2 : (q + 2) % 4 = (q % 4 + 2) % 4 := by omega
  have e3 : (q + 3) % 4 = (q % 4 + 3) % 4 := by omega
  rw [e1, e2, e3]
  generalize q % 4 = m at h4
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl | rfl <;>
    simp only [Gq] <;>
    cases decide (r + 1 = N) <;> cases c r <;> cases d r <;> rfl

/-! ### The array -/

/-- Entry of the array at time `s` and coordinate `i ≤ 3N`. -/
def arr (N : Nat) (c d : Nat → Bool) (s i : Nat) : Bool :=
  EsPow (4 * N - 1) (3 * N - i) (G0 N c d) s

theorem arr_last (N : Nat) (c d : Nat → Bool) (s : Nat) : arr N c d s (3 * N) = G0 N c d s := by
  simp [arr, EsPow]

/-- The update rule: each row is the running sum of the row before. -/
theorem arr_rec {N : Nat} (hN : 0 < N) (c d : Nat → Bool) (s i : Nat) (hi : i < 3 * N) :
    arr N c d (s + 1) (i + 1) = (arr N c d (s + 1) i ^^ arr N c d s (i + 1)) := by
  have e : 3 * N - i = (3 * N - (i + 1)) + 1 := by omega
  have per := (G0_periodic hN c d).esPow (4 * N - 1) (3 * N - (i + 1))
  have e2 : s + 1 + (4 * N - 1) = s + 4 * N := by omega
  apply xor_solve
  show EsPow (4 * N - 1) (3 * N - i) (G0 N c d) (s + 1) = _
  rw [e]
  simp only [EsPow, Es, arr, e2, per s]

section pow2
variable {k : Nat} (c d : Nat → Bool)

theorem pow_pos' : 0 < 2 ^ k := Nat.two_pow_pos k

/-- Column `2N`. -/
theorem arr_mid (s : Nat) :
    arr (2 ^ k) c d s (2 * 2 ^ k) = (G0 (2 ^ k) c d s ^^ G0 (2 ^ k) c d (s + 3 * 2 ^ k)) := by
  have e : 3 * 2 ^ k - 2 * 2 ^ k = 2 ^ k := by omega
  have h := EsPow_pow2_periodic (P := 4 * 2 ^ k) (k := k) (by omega)
    (G0_periodic pow_pos' c d) s
  have e' : 4 * 2 ^ k - 2 ^ k = 3 * 2 ^ k := by omega
  simp only [arr, e]
  rw [h, e']

/-- Column `N`. -/
theorem arr_first (s : Nat) :
    arr (2 ^ k) c d s (2 ^ k) = (G0 (2 ^ k) c d s ^^ G0 (2 ^ k) c d (s + 2 * 2 ^ k)) := by
  have e : 3 * 2 ^ k - 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have h := EsPow_pow2_periodic (P := 4 * 2 ^ k) (k := k + 1) (by rw [Nat.pow_succ]; omega)
    (G0_periodic pow_pos' c d) s
  have e' : 4 * 2 ^ k - 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  simp only [arr, e]
  rw [h, e']

/-- Column `0` vanishes: the running sums start from nothing. -/
theorem arr_zero (s : Nat) : arr (2 ^ k) c d s 0 = false := by
  have hN : 0 < 2 ^ k := pow_pos'
  have e : 3 * 2 ^ k - 0 = 2 ^ (k + 1) + 2 ^ k := by rw [Nat.pow_succ]; omega
  have per := (G0_periodic hN c d).esPow (4 * 2 ^ k - 1) (2 ^ k)
  have h2 := EsPow_pow2_periodic (P := 4 * 2 ^ k) (k := k + 1) (by rw [Nat.pow_succ]; omega) per s
  have h1 := fun t => EsPow_pow2_periodic (P := 4 * 2 ^ k) (k := k) (by omega)
    (G0_periodic hN c d) t
  have e' : 4 * 2 ^ k - 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have e'' : 4 * 2 ^ k - 2 ^ k = 3 * 2 ^ k := by omega
  simp only [arr, e]
  rw [EsPow_add, h2, h1, h1, e', e'']
  have s1 := G0_shift hN c d s 1
  have s2 := G0_shift hN c d s 2
  have s3 := G0_shift hN c d s 3
  have s5 := G0_shift hN c d s 5
  have s0 : G0 (2 ^ k) c d s = Gq (2 ^ k) c d ((s / 2 ^ k) % 4) (s % 2 ^ k) := rfl
  have a5 : s + 2 * 2 ^ k + 3 * 2 ^ k = s + 5 * 2 ^ k := by omega
  have m5 : (s / 2 ^ k + 5) % 4 = (s / 2 ^ k + 1) % 4 := by omega
  rw [a5, s5, s3, s2, s0, m5]
  exact Gq_sum _ c d _ _

/-- During the first `N` updates the three columns deliver `c j`, `d j` and the
release bit. -/
theorem G0_window (j m : Nat) (hj : j < 2 ^ k) :
    G0 (2 ^ k) c d (j + 4 * 2 ^ k + m * 2 ^ k) = Gq (2 ^ k) c d (m % 4) j := by
  have hN : 0 < 2 ^ k := pow_pos'
  have e : j + 4 * 2 ^ k + m * 2 ^ k = j + (4 + m) * 2 ^ k := by rw [Nat.add_mul]; omega
  have h := G0_shift hN c d j (4 + m)
  have e1 : j / 2 ^ k = 0 := Nat.div_eq_of_lt hj
  have e2 : j % 2 ^ k = j := Nat.mod_eq_of_lt hj
  have e3 : (0 + (4 + m)) % 4 = m % 4 := by omega
  rw [e, h, e1, e2, e3]

theorem deliver_third (j : Nat) (hj : j < 2 ^ k) :
    arr (2 ^ k) c d (j + 4 * 2 ^ k) (3 * 2 ^ k) = decide (j + 1 = 2 ^ k) := by
  have h := G0_window c d j 0 hj
  simp only [Nat.zero_mul, Nat.add_zero] at h
  rw [arr_last, h]; rfl

theorem deliver_second (j : Nat) (hj : j < 2 ^ k) :
    arr (2 ^ k) c d (j + 4 * 2 ^ k) (2 * 2 ^ k) = d j := by
  have h0 := G0_window c d j 0 hj
  have h3 := G0_window c d j 3 hj
  simp only [Nat.zero_mul, Nat.add_zero] at h0
  rw [arr_mid, h0, h3]
  simp only [Gq]
  cases decide (j + 1 = 2 ^ k) <;> cases d j <;> rfl

theorem deliver_first (j : Nat) (hj : j < 2 ^ k) :
    arr (2 ^ k) c d (j + 4 * 2 ^ k) (2 ^ k) = c j := by
  have h0 := G0_window c d j 0 hj
  have h2 := G0_window c d j 2 hj
  simp only [Nat.zero_mul, Nat.add_zero] at h0
  rw [arr_first, h0, h2]
  simp only [Gq]
  cases decide (j + 1 = 2 ^ k) <;> cases c j <;> rfl

end pow2

/-! ### Rows as lists -/

/-- Running sums modulo two with carry-in `p`. -/
def pxor : Bool → List Bool → List Bool
  | _, [] => []
  | p, x :: xs => (p ^^ x) :: pxor (p ^^ x) xs

/-- The carry-out: `p` plus the sum of the list. -/
def carry : Bool → List Bool → Bool
  | p, [] => p
  | p, x :: xs => carry (p ^^ x) xs

/-- The entries `f (i+1), …, f (i+n)`. -/
def seg (f : Nat → Bool) (i : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => f (i + 1) :: seg f (i + 1) n

@[simp] theorem seg_length (f : Nat → Bool) (i n : Nat) : (seg f i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [seg, ih]

theorem seg_pxor (f g : Nat → Bool) (M : Nat)
    (hrec : ∀ i, i < M → g (i + 1) = (g i ^^ f (i + 1))) :
    ∀ (n i : Nat), i + n ≤ M →
      pxor (g i) (seg f i n) = seg g i n ∧ carry (g i) (seg f i n) = g (i + n)
  | 0, i, _ => by simp [seg, pxor, carry]
  | n+1, i, h => by
    have ih := seg_pxor f g M hrec n (i + 1) (by omega)
    have r := hrec i (by omega)
    have e : i + (n + 1) = i + 1 + n := by omega
    simp only [seg, pxor, carry, ← r, ih.1, ih.2, e, and_self]

end TagLoader
