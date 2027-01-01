/-! Finite sums of natural numbers over initial segments, and the two counting facts used
by the mesh sort: a residue class modulo `s` meets `[0, z)` in `z / s` or `z / s + 1`
places, and a rotation spreads the lower parts of `s` columns evenly over `s` columns. -/
namespace CA.Mesh

theorem ifp {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a :=
  ite_eq_left h

theorem ifn {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) {a b : α} : (if c then a else b) = b :=
  ite_eq_right h

def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => sum n g + g n

theorem sum_congr {n : Nat} {g h : Nat → Nat} (H : ∀ i, i < n → g i = h i) : sum n g = sum n h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum]; rw [ih fun i hi => H i (by omega), H n (by omega)]

theorem sum_le {n : Nat} {g h : Nat → Nat} (H : ∀ i, i < n → g i ≤ h i) : sum n g ≤ sum n h := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih fun i hi => H i (by omega)) (H n (by omega))

theorem sum_add (n : Nat) (g h : Nat → Nat) : sum n (fun i => g i + h i) = sum n g + sum n h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem sum_const (n c : Nat) : sum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Nat.succ_mul]

theorem sum_zero {n : Nat} {g : Nat → Nat} (H : ∀ i, i < n → g i = 0) : sum n g = 0 := by
  rw [sum_congr H, sum_const, Nat.mul_zero]

theorem sum_split (m n : Nat) (g : Nat → Nat) : sum (m + n) g = sum m g + sum n (fun i => g (m + i)) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [← Nat.add_assoc]; simp only [sum, ih]; omega

theorem sum_mul (a s : Nat) (g : Nat → Nat) :
    sum (a * s) g = sum a (fun b => sum s (fun i => g (b * s + i))) := by
  induction a with
  | zero => simp [sum]
  | succ a ih => rw [Nat.succ_mul, sum_split, ih]; rfl

theorem sum_comm (m n : Nat) (g : Nat → Nat → Nat) :
    sum m (fun i => sum n (fun j => g i j)) = sum n (fun j => sum m (fun i => g i j)) := by
  induction m with
  | zero => simp only [sum]; rw [sum_const, Nat.mul_zero]
  | succ m ih => simp only [sum]; rw [ih, sum_add]

theorem sum_one {n a : Nat} (h : a < n) (g : Nat → Nat) : sum n (fun i => if i = a then g i else 0) = g a := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sum]
    by_cases e : a = n
    · subst e
      rw [sum_zero fun i hi => by rw [ifn (by omega)]]
      simp
    · rw [ih (by omega), ifn (by omega), Nat.add_zero]

theorem sum_one_le (n a : Nat) : sum n (fun i => if i = a then 1 else 0) ≤ 1 := by
  by_cases h : a < n
  · rw [sum_one h fun _ => 1]; exact Nat.le_refl _
  · rw [sum_zero fun i hi => by rw [ifn (by omega)]]; exact Nat.zero_le _

/-- A permutation of the index set, given with its inverse, does not change a sum. -/
theorem sum_bij {n : Nat} {d e : Nat → Nat} (hd : ∀ i, i < n → d i < n) (he : ∀ i, i < n → e i < n)
    (de : ∀ i, i < n → e (d i) = i) (ed : ∀ i, i < n → d (e i) = i) (g : Nat → Nat) :
    sum n (fun i => g (d i)) = sum n g := by
  have h1 : sum n (fun i => g (d i)) = sum n (fun i => sum n (fun p => if p = d i then g p else 0)) :=
    sum_congr fun i hi => (sum_one (hd i hi) g).symm
  rw [h1, sum_comm]
  refine sum_congr fun p hp => ?_
  have h2 : sum n (fun i => if p = d i then g p else 0) = sum n (fun i => if i = e p then g p else 0) := by
    refine sum_congr fun i hi => ?_
    by_cases h : i = e p
    · rw [ifp h, ifp (by rw [h, ed p hp])]
    · rw [ifn h, ifn (fun q => h (by rw [q, de i hi]))]
  rw [h2]
  exact sum_one (he p hp) fun _ => g p

theorem sum_cut {n m : Nat} (h : m ≤ n) {g : Nat → Nat} (H : ∀ i, m ≤ i → i < n → g i = 0) :
    sum n g = sum m g := by
  have e : n = m + (n - m) := by omega
  rw [e, sum_split, sum_zero (n := n - m) fun i hi => H (m + i) (by omega) (by omega), Nat.add_zero]

theorem count_lt (n z : Nat) : sum n (fun i => if i < z then 1 else 0) = min n z := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih]; split <;> omega

/-- Three consecutive values at most. -/
theorem count_window (n a b : Nat) : sum n (fun i => if a ≤ i ∧ i < a + b then 1 else 0) ≤ b := by
  have h : ∀ n, sum n (fun i => if a ≤ i ∧ i < a + b then 1 else 0) = min n (a + b) - a := by
    intro n
    induction n with
    | zero => simp [sum]
    | succ n ih => simp only [sum, ih]; split <;> omega
  rw [h]; omega

theorem rot_eq {s c u : Nat} (hc : c < s) (hu : u < s) :
    (c + s - u) % s = if u ≤ c then c - u else c + s - u := by
  split
  · rw [show c + s - u = (c - u) + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem rot_lt {s c u : Nat} (hs : 0 < s) : (c + s - u) % s < s := Nat.mod_lt _ hs

theorem rot_swap {s c u v : Nat} (hc : c < s) (hu : u < s) (hv : v < s) :
    v = (c + s - u) % s ↔ u = (c + s - v) % s := by
  rw [rot_eq hc hu, rot_eq hc hv]
  split <;> split <;> omega

theorem count_mod {s u : Nat} (hu : u < s) (m : Nat) :
    m / s ≤ sum m (fun i => if i % s = u then 1 else 0) ∧
      sum m (fun i => if i % s = u then 1 else 0) ≤ m / s + 1 := by
  have e : sum m (fun i => if i % s = u then 1 else 0) =
      m / s + sum (m % s) (fun i => if i = u then 1 else 0) := by
    have h : m = m / s * s + m % s := by rw [Nat.mul_comm]; exact (Nat.div_add_mod m s).symm
    have full : ∀ b, sum s (fun i => if (b * s + i) % s = u then 1 else 0) = 1 := by
      intro b
      refine (sum_congr fun i hi => ?_).trans (sum_one hu fun _ => 1)
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    have tail : sum (m % s) (fun i => if (m / s * s + i) % s = u then 1 else 0) =
        sum (m % s) (fun i => if i = u then 1 else 0) := by
      refine sum_congr fun i hi => ?_
      have := Nat.mod_lt m (show 0 < s by omega)
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have first : sum (m / s * s) (fun i => if i % s = u then 1 else 0) = m / s := by
      rw [sum_mul, sum_congr fun b _ => full b, sum_const, Nat.mul_one]
    rw [← tail]
    conv => lhs; rw [h]
    rw [sum_split, first]
  rw [e]
  have := sum_one_le (m % s) u
  omega

/-- **Rotation.** Row `i` of a strip of `s` columns is rotated by `i`. If column `j` is zero
exactly in its first `z j` rows, every column of the result has about `∑ z j / s` zeros. -/
theorem rotation {n s : Nat} (hs : 0 < s) (z : Nat → Nat) (hz : ∀ j, j < s → z j ≤ n) {c : Nat}
    (hc : c < s) :
    sum s (fun j => z j / s) ≤ sum n (fun i => if i < z ((c + s - i % s) % s) then 1 else 0) ∧
      sum n (fun i => if i < z ((c + s - i % s) % s) then 1 else 0) ≤ sum s (fun j => z j / s) + s := by
  have e : sum n (fun i => if i < z ((c + s - i % s) % s) then 1 else 0) =
      sum s (fun j => sum (z j) (fun i => if i % s = (c + s - j) % s then 1 else 0)) := by
    have h1 : sum n (fun i => if i < z ((c + s - i % s) % s) then 1 else 0) =
        sum n (fun i => sum s (fun j => if j = (c + s - i % s) % s then (if i < z j then 1 else 0) else 0)) :=
      sum_congr fun i _ => (sum_one (rot_lt hs) fun j => if i < z j then 1 else 0).symm
    rw [h1, sum_comm]
    refine sum_congr fun j hj => ?_
    rw [sum_cut (hz j hj) (g := fun i => if j = (c + s - i % s) % s then (if i < z j then 1 else 0) else 0)
      fun i hi _ => by rw [ifn (show ¬ i < z j by omega)]; split <;> rfl]
    refine sum_congr fun i hi => ?_
    have sw := rot_swap (v := j) hc (Nat.mod_lt i hs) hj
    rw [ifp hi]
    by_cases h : j = (c + s - i % s) % s
    · rw [ifp h, ifp (sw.mp h)]
    · rw [ifn h, ifn fun q => h (sw.mpr q)]
  rw [e]
  refine ⟨sum_le fun j _ => (count_mod (rot_lt hs) (z j)).1, ?_⟩
  have h := sum_le (n := s) fun j _ => (count_mod (rot_lt (c := c) (u := j) hs) (z j)).2
  rw [sum_add, sum_const, Nat.mul_one] at h
  exact h

/-- Counting the multiples: how many of `c, s + c, 2s + c, …` lie below `m`. -/
theorem count_step_le {s c : Nat} (hs : 0 < s) (m : Nat) :
    sum s (fun u => if u * s + c < m then 1 else 0) ≤ m / s + 1 := by
  have q2 : m < (m / s + 1) * s := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ m hs
  have h : sum s (fun u => if u * s + c < m then 1 else 0) ≤ sum s (fun u => if u < m / s + 1 then 1 else 0) := by
    refine sum_le fun u _ => ?_
    by_cases h : u < m / s + 1
    · rw [ifp h]; split <;> omega
    · have : (m / s + 1) * s ≤ u * s := Nat.mul_le_mul_right s (by omega)
      rw [ifn (show ¬ u * s + c < m by omega)]; exact Nat.zero_le _
  rw [count_lt] at h; omega

theorem le_count_step {s c : Nat} (hc : c < s) {m : Nat} (hm : m ≤ s * s) :
    m / s ≤ sum s (fun u => if u * s + c < m then 1 else 0) := by
  have q1 : m / s * s ≤ m := Nat.div_mul_le_self m s
  have q3 : m / s ≤ s := Nat.div_le_of_le_mul hm
  have h : sum s (fun u => if u < m / s then 1 else 0) ≤ sum s (fun u => if u * s + c < m then 1 else 0) := by
    refine sum_le fun u _ => ?_
    by_cases h : u < m / s
    · have : (u + 1) * s ≤ m / s * s := Nat.mul_le_mul_right s h
      rw [Nat.succ_mul] at this
      rw [ifp h, ifp (by omega)]; exact Nat.le_refl _
    · rw [ifn h]; exact Nat.zero_le _
  rw [count_lt] at h; omega

end CA.Mesh
