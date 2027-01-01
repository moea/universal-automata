import Universal.MeshSort
import Universal.MeshCell

/-! Records as strings of bits, and the comparison that runs down a slot.

The first `kk` bits of a record form its sort key, read as a binary number from the top. The
first `kq` of them are the tag and the key of the lookup. Bits from `kk` on are the value. One
command compares two records and exchanges them, or merges their values if they agree on the
first `kq` bits. -/
namespace CA.Mesh

abbrev Rec := Nat → Bool

def num : Nat → Rec → Nat
  | 0, _ => 0
  | n + 1, b => 2 * num n b + (b n).toNat

theorem num_congr {n : Nat} {a b : Rec} (H : ∀ i, i < n → a i = b i) : num n a = num n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [num]; rw [ih fun i hi => H i (by omega), H n (by omega)]

theorem num_lt (n : Nat) (b : Rec) : num n b < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have := Bool.toNat_lt (b n)
    simp only [num, Nat.pow_succ]; omega

theorem num_add (m d : Nat) (b : Rec) : num (m + d) b = num m b * 2 ^ d + num d fun i => b (m + i) := by
  induction d with
  | zero => simp [num]
  | succ d ih =>
    show 2 * num (m + d) b + (b (m + d)).toNat = _
    rw [ih]
    simp only [num, Nat.pow_succ]
    rw [← Nat.mul_assoc]; omega

theorem num_prefix (m d : Nat) {a b : Rec} (h : num (m + d) a ≤ num (m + d) b) : num m a ≤ num m b := by
  apply Nat.le_of_not_lt
  intro bad
  have h1 := num_lt d fun i => b (m + i)
  have h2 : (num m b + 1) * 2 ^ d ≤ num m a * 2 ^ d := Nat.mul_le_mul_right _ bad
  rw [num_add, num_add] at h
  rw [Nat.succ_mul] at h2
  omega

theorem num_le_of_le {m n : Nat} (h : m ≤ n) {a b : Rec} (l : num n a ≤ num n b) : num m a ≤ num m b := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  exact num_prefix m d l

theorem num_inj {n : Nat} {a b : Rec} (h : num n a = num n b) : ∀ i, i < n → a i = b i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [num] at h
    have e : num n a = num n b ∧ (a n).toNat = (b n).toNat := by
      have h1 := Bool.toNat_lt (a n)
      have h2 := Bool.toNat_lt (b n)
      omega
    intro i hi
    by_cases c : i = n
    · subst c
      have e2 := e.2
      revert e2
      cases a i <;> cases b i <;> simp
    · exact ih e.1 i (by omega)

/-- A number written in `n` bits, most significant first. -/
def bits (n v : Nat) : Rec := fun i => v.testBit (n - 1 - i)

theorem num_bits (n v : Nat) : num n (bits n v) = v % 2 ^ n := by
  have all : ∀ m, m ≤ n → num m (bits n v) = v % 2 ^ n / 2 ^ (n - m) := by
    intro m
    induction m with
    | zero => intro _; exact (Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos n))).symm
    | succ m ih =>
      intro h
      show 2 * num m (bits n v) + (v.testBit (n - 1 - m)).toNat = _
      rw [ih (by omega), show n - 1 - m = n - (m + 1) by omega]
      have t : v.testBit (n - (m + 1)) = (v % 2 ^ n).testBit (n - (m + 1)) := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true (show n - (m + 1) < n by omega), Bool.true_and]
      rw [t, Nat.toNat_testBit, show n - m = n - (m + 1) + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      omega
  rw [all n (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.div_one]

theorem num_bits_lt {n v : Nat} (h : v < 2 ^ n) : num n (bits n v) = v := by
  rw [num_bits, Nat.mod_eq_of_lt h]

theorem num_zero {n : Nat} {b : Rec} (h : ∀ i, i < n → b i = false) : num n b = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [num]; rw [ih fun i hi => h i (by omega), h n (by omega)]; rfl

/-! ### The comparison -/

section ripple
variable (kq kk : Nat)

/-- The comparison of `a` with `b` after row `i`. -/
def cmpAt (a b : Rec) (i : Nat) : Car :=
  ⟨decide (num (min (i + 1) kk) a < num (min (i + 1) kk) b), decide (num (min (i + 1) kk) b < num (min (i + 1) kk) a),
    decide (num (min (i + 1) kq) a = num (min (i + 1) kq) b)⟩

/-- The record kept: merged, taken from the partner, or unchanged. -/
def kept (orf : Bool) (mine oth a b : Rec) : Rec := fun i =>
  if orf = true ∧ kk ≤ i ∧ num kq a = num kq b then mine i || oth i
  else if num kk b < num kk a then oth i else mine i

/-- What the stationary layer says about row `i` of a slot. -/
structure RowSpec (S : Stat) (τ i : Nat) : Prop where
  top : S.top = decide (i = 0)
  fT : S.fT = decide (i < τ)
  fK : S.fK = decide (τ ≤ i ∧ i < kq)
  fA : S.fA = decide (kq ≤ i ∧ i < kk)

variable {kq kk}

theorem RowSpec.cmpd {S : Stat} {τ i : Nat} (h : RowSpec kq kk S τ i) (hτ : τ ≤ kq) (hq : kq ≤ kk) :
    S.cmpd = decide (i < kk) ∧ (S.fT || S.fK) = decide (i < kq) := by
  unfold Stat.cmpd
  rw [h.fT, h.fK, h.fA]
  constructor
  · by_cases a : i < τ <;> by_cases b : i < kq <;> by_cases c : i < kk <;> simp [a, b, c] <;> omega
  · by_cases a : i < τ <;> by_cases b : i < kq <;> simp [a, b] <;> omega

private theorem num_min_succ (n k : Nat) (b : Rec) :
    num (min (n + 1) k) b = if n < k then 2 * num n b + (b n).toNat else num k b := by
  by_cases h : n < k
  · rw [ifp h, Nat.min_eq_left h]; rfl
  · rw [ifn h, Nat.min_eq_right (by omega)]

private theorem next_cmp {S : Stat} {τ i : Nat} (h : RowSpec kq kk S τ i) (hτ : τ ≤ kq) (hq : kq ≤ kk)
    (a b : Rec) (c : Car)
    (hc : c = ⟨decide (num (min i kk) a < num (min i kk) b), decide (num (min i kk) b < num (min i kk) a),
      decide (num (min i kq) a = num (min i kq) b)⟩) :
    carNext S c (a i) (b i) = cmpAt kq kk a b i := by
  obtain ⟨e1, e2⟩ := h.cmpd hτ hq
  unfold carNext cmpAt
  rw [e1, e2, hc]
  simp only []
  rw [num_min_succ, num_min_succ, num_min_succ, num_min_succ]
  congr 1
  · by_cases l : i < kk
    · rw [Nat.min_eq_left (Nat.le_of_lt l), ifp l, ifp l]
      generalize num i a = u
      generalize num i b = v
      cases a i <;> cases b i <;> simp [l] <;> (try rw [Bool.eq_iff_iff]) <;> (try simp) <;> omega
    · rw [Nat.min_eq_right (by omega), ifn l, ifn l]
      simp [l]
  · by_cases l : i < kk
    · rw [Nat.min_eq_left (Nat.le_of_lt l), ifp l, ifp l]
      generalize num i a = u
      generalize num i b = v
      cases a i <;> cases b i <;> simp [l] <;> (try rw [Bool.eq_iff_iff]) <;> (try simp) <;> omega
    · rw [Nat.min_eq_right (by omega), ifn l, ifn l]
      simp [l]
  · by_cases l : i < kq
    · rw [Nat.min_eq_left (Nat.le_of_lt l), ifp l, ifp l]
      generalize num i a = u
      generalize num i b = v
      cases a i <;> cases b i <;> simp [l] <;> (try rw [Bool.eq_iff_iff]) <;> (try simp) <;> omega
    · rw [Nat.min_eq_right (by omega), ifn l, ifn l]
      simp [l]

/-- **A comparison runs down a slot.** Each cell combines its bit and the bit of its partner with
the comparison that its upper neighbour has just made. -/
theorem ripple {H τ : Nat} (hτ : τ ≤ kq) (hq : kq ≤ kk) {S : Nat → Stat} {c c' : Nat → Dyn} {n : Nat → Dyn} {oth : Rec}
    (orf act first : Bool) (spec : ∀ i, i < H → RowSpec kq kk (S i) τ i)
    (above : ∀ i, i + 1 < H → n (i + 1) = c' i)
    (step : ∀ i, i < H → c' i = ce (S i) orf act first (oth i) (c i) (n i)) :
    ∀ i, i < H → (c' i).bit = if act then
      kept kq kk orf (fun i => (c i).bit) oth (if first then fun i => (c i).bit else oth)
        (if first then oth else fun i => (c i).bit) i else (c i).bit := by
  generalize ha : (if first then fun i => (c i).bit else oth) = a
  generalize hb : (if first then oth else fun i => (c i).bit) = b
  have ai : ∀ i, (if first then (c i).bit else oth i) = a i := fun i => by rw [← ha]; split <;> rfl
  have bi : ∀ i, (if first then oth i else (c i).bit) = b i := fun i => by rw [← hb]; split <;> rfl
  have inn : ∀ i, i < H → carIn (S i) (n i) =
      ⟨decide (num (min i kk) a < num (min i kk) b), decide (num (min i kk) b < num (min i kk) a),
        decide (num (min i kq) a = num (min i kq) b)⟩ := by
    intro i
    induction i with
    | zero =>
      intro h
      unfold carIn
      rw [(spec 0 h).top, ifp (decide_eq_true rfl)]
      simp [num]
    | succ i ih =>
      intro h
      unfold carIn
      rw [(spec _ h).top, ifn (by rw [decide_eq_false (by omega)]; decide), above i h, step i (by omega)]
      have e := next_cmp (spec i (by omega)) hτ hq a b _ (ih (by omega))
      show (⟨(carNext (S i) (carIn (S i) (n i)) _ _).lt, (carNext (S i) (carIn (S i) (n i)) _ _).gt,
        (carNext (S i) (carIn (S i) (n i)) _ _).ck⟩ : Car) = _
      rw [ai, bi, e]
      rfl
  intro i hi
  rw [step i hi]
  show (if act then pick (S i) orf (carNext (S i) (carIn (S i) (n i)) _ _) (c i).bit (oth i) else (c i).bit) = _
  rw [ai, bi, next_cmp (spec i hi) hτ hq a b _ (inn i hi)]
  cases act
  · rfl
  rw [ifp rfl, ifp rfl]
  unfold pick kept cmpAt
  obtain ⟨e1, _⟩ := (spec i hi).cmpd hτ hq
  rw [e1]
  simp only []
  have mine : (a i = (c i).bit ∧ b i = oth i) ∨ (a i = oth i ∧ b i = (c i).bit) := by
    rw [← ai, ← bi]; cases first <;> simp
  by_cases l : i < kk
  · rw [ifn (by simp [l]), ifn (show ¬ (orf = true ∧ kk ≤ i ∧ _) by omega), Nat.min_eq_left l]
    by_cases g : num (i + 1) b < num (i + 1) a
    · have full : num kk b < num kk a := by
        apply Nat.lt_of_not_le
        intro h
        have := num_le_of_le (show i + 1 ≤ kk from l) h
        omega
      rw [ifp (decide_eq_true g), ifp full]
    · rw [ifn (by rw [decide_eq_false g]; decide)]
      by_cases f : num kk b < num kk a
      · rw [ifp f]
        have h := num_le_of_le (show i + 1 ≤ kk from l) (Nat.le_of_lt f)
        have same := num_inj (show num (i + 1) a = num (i + 1) b by omega) i (by omega)
        rcases mine with ⟨m1, m2⟩ | ⟨m1, m2⟩ <;> rw [← m1, ← m2, same]
      · rw [ifn f]
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    by_cases o : orf = true ∧ kk ≤ i ∧ num kq a = num kq b
    · rw [ifp o, ifp]
      simp [o.1, l, o.2.2]
    · rw [ifn o, ifn]
      · by_cases f : num kk b < num kk a
        · rw [ifp f, ifp (decide_eq_true f)]
        · rw [ifn f, ifn (by rw [decide_eq_false f]; decide)]
      · intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact o ⟨h.1.1, by omega, h.2⟩

/-! ### Exchange and merge as operations on records -/

/-- Keep the record, but merge the value of a partner with the same key. -/
def mg (kq kk : Nat) (a b : Rec) : Rec := fun i =>
  if kk ≤ i ∧ num kq a = num kq b then a i || b i else a i

theorem kept_first (a b : Rec) : kept kq kk false a b a b = lo (num kk) a b := by
  funext i
  unfold kept lo
  rw [ifn (by simp)]
  by_cases h : num kk a ≤ num kk b
  · rw [ifn (by omega), ifp h]
  · rw [ifp (by omega), ifn h]

theorem kept_second (a b : Rec) : kept kq kk false b a a b = hi (num kk) a b := by
  funext i
  unfold kept hi
  rw [ifn (by simp)]
  by_cases h : num kk a ≤ num kk b
  · rw [ifn (by omega), ifp h]
  · rw [ifp (by omega), ifn h]

theorem kept_merge_first {a b : Rec} (h : num kk a ≤ num kk b) : kept kq kk true a b a b = mg kq kk a b := by
  funext i
  unfold kept mg
  rw [ifn (show ¬ num kk b < num kk a by omega)]
  by_cases c : kk ≤ i ∧ num kq a = num kq b
  · rw [ifp ⟨rfl, c⟩, ifp c]
  · rw [ifn (fun d => c d.2), ifn c]

theorem kept_merge_second {a b : Rec} (h : num kk a ≤ num kk b) : kept kq kk true b a a b = mg kq kk b a := by
  funext i
  unfold kept mg
  rw [ifn (show ¬ num kk b < num kk a by omega)]
  by_cases c : kk ≤ i ∧ num kq a = num kq b
  · rw [ifp ⟨rfl, c⟩, ifp ⟨c.1, c.2.symm⟩]
  · rw [ifn (fun d => c d.2), ifn (fun d => c ⟨d.1, d.2.symm⟩)]

theorem mg_low {a b : Rec} {i : Nat} (h : i < kk) : mg kq kk a b i = a i := ifn (by omega)

theorem num_mg {n : Nat} (h : n ≤ kk) (a b : Rec) : num n (mg kq kk a b) = num n a :=
  num_congr fun _ hi => mg_low (by omega)

#print axioms ripple
end ripple
end CA.Mesh
