import Universal.MeshLine

/-! Sorting a mesh of `R` rows and `W = s * s` columns, `s ∣ R`, with a constant number of
row sorts, column sorts and fixed permutations of rows or columns.

The algorithm is the rotatesort of Marberg and Gafni (Algorithmica 3, 1988).
For a threshold predicate call a record zero if it lies below the threshold. Two column
sorts after rotations leave the numbers of zeros of any two columns within `2 * s`. Sorting
and rotating inside bands of `s` rows brings this down to `6`. Each snake row sort followed
by a column sort halves it, rounded up, and a last row sort finishes. -/
namespace CA.Mesh

section mesh
variable {α : Type} (key : α → Nat)

abbrev Arr (α : Type) := Nat → Nat → α

/-- The place of column `x` in row `r` when odd rows run backwards. -/
def pos (W : Nat) (sn : Bool) (r x : Nat) : Nat := if sn = true ∧ r % 2 = 1 then W - 1 - x else x

/-- Snake order. -/
def rank (W r x : Nat) : Nat := r * W + pos W true r x

/-- One round on all rows. In a row that runs backwards the right partner comes first. -/
def hstep (W : Nat) (sn : Bool) (t : Nat) (M : Arr α) : Arr α := fun r x =>
  if x % 2 = t % 2 then
    (if x + 1 < W then
      (if sn = true ∧ r % 2 = 1 then hi key (M r (x + 1)) (M r x) else lo key (M r x) (M r (x + 1)))
    else M r x)
  else
    (if x = 0 then M r x else
      (if sn = true ∧ r % 2 = 1 then lo key (M r x) (M r (x - 1)) else hi key (M r (x - 1)) (M r x)))

/-- One round on all columns. -/
def vstep (R t : Nat) (M : Arr α) : Arr α := fun r x => round key R t (fun i => M i x) r

def hrounds (W : Nat) (sn : Bool) (M : Arr α) : Nat → Arr α
  | 0 => M
  | t + 1 => hstep key W sn t (hrounds W sn M t)

def vrounds (R : Nat) (M : Arr α) : Nat → Arr α
  | 0 => M
  | t + 1 => vstep key R t (vrounds R M t)

def hsort (W : Nat) (sn : Bool) (M : Arr α) : Arr α := hrounds key W sn M (W + 2)
def vsort (R : Nat) (M : Arr α) : Arr α := vrounds key R M (R + 2)

theorem pos_lt {W : Nat} {sn : Bool} {r x : Nat} (h : x < W) : pos W sn r x < W := by
  unfold pos; split <;> omega

theorem pos_pos {W : Nat} {sn : Bool} {r x : Nat} (h : x < W) : pos W sn r (pos W sn r x) = x := by
  unfold pos; split
  · rename_i c; omega
  · rfl

theorem vrounds_line (R : Nat) (M : Arr α) (t r x : Nat) :
    vrounds key R M t r x = rounds key R (fun i => M i x) t r := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    show round key R t (fun i => vrounds key R M t i x) r = round key R t (rounds key R _ t) r
    rw [show (fun i => vrounds key R M t i x) = rounds key R (fun i => M i x) t from funext ih]

theorem hrounds_line {W : Nat} (even : W % 2 = 0) (sn : Bool) (M : Arr α) (t r x : Nat) (hx : x < W) :
    hrounds key W sn M t r x = rounds key W (fun p => M r (pos W sn r p)) t (pos W sn r x) := by
  induction t generalizing x with
  | zero => show M r x = M r (pos W sn r (pos W sn r x)); rw [pos_pos hx]
  | succ t ih =>
    show hstep key W sn t (hrounds key W sn M t) r x = round key W t (rounds key W _ t) (pos W sn r x)
    unfold hstep
    by_cases c : sn = true ∧ r % 2 = 1
    · have px : ∀ y, pos W sn r y = W - 1 - y := fun y => by unfold pos; rw [ifp c]
      by_cases e : x % 2 = t % 2
      · rw [ifp e]
        by_cases l : x + 1 < W
        · rw [ifp l, ifp c, ih x hx, ih (x + 1) l, px, px]
          have h := round_right key (L := W) (t := t) (p := W - 1 - (x + 1))
            (rounds key W (fun p => M r (pos W sn r p)) t) (by omega)
          rw [show W - 1 - (x + 1) + 1 = W - 1 - x by omega] at h
          exact h.symm
        · rw [ifn l, ih x hx, px, show W - 1 - x = 0 by omega]
          exact (round_start key _ (by omega)).symm
      · rw [ifn e]
        by_cases z : x = 0
        · rw [ifp z, ih x hx, px]
          exact (round_end key _ (by omega) (by omega)).symm
        · rw [ifn z, ifp c, ih x hx, ih (x - 1) (by omega), px, px,
            show W - 1 - (x - 1) = W - 1 - x + 1 by omega]
          exact (round_left key _ (by omega) (by omega)).symm
    · have px : ∀ y, pos W sn r y = y := fun y => by unfold pos; rw [ifn c]
      by_cases e : x % 2 = t % 2
      · rw [ifp e]
        by_cases l : x + 1 < W
        · rw [ifp l, ifn c, ih x hx, ih (x + 1) l, px, px]
          exact (round_left key _ e l).symm
        · rw [ifn l, ih x hx, px]
          exact (round_end key _ e l).symm
      · rw [ifn e]
        by_cases z : x = 0
        · rw [ifp z, ih x hx, px, z]
          exact (round_start key _ (by omega)).symm
        · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
          rw [ifn z, ifn c, ih (y + 1) hx, Nat.add_sub_cancel, ih y (by omega), px, px]
          exact (round_right key _ (by omega)).symm

/-! ### What a sort does to a threshold predicate -/

variable {key} {P : α → Bool}

/-- The numbers of zeros of a column and of a row. -/
def cz (P : α → Bool) (R : Nat) (M : Arr α) (x : Nat) : Nat := sum R fun r => nz (P (M r x))
def rz (P : α → Bool) (W : Nat) (M : Arr α) (r : Nat) : Nat := sum W fun x => nz (P (M r x))

theorem vsort_thr (up : Up key P) {R : Nat} (M : Arr α) {r : Nat} (hr : r < R) (x : Nat) :
    P (vsort key R M r x) = decide (cz P R M x ≤ r) := by
  rw [vsort, vrounds_line, rounds_threshold up _ (Nat.le_refl _) hr]; rfl

theorem hsort_thr (up : Up key P) {W : Nat} (even : W % 2 = 0) (sn : Bool) (M : Arr α) (r : Nat) {x : Nat}
    (hx : x < W) : P (hsort key W sn M r x) = decide (rz P W M r ≤ pos W sn r x) := by
  rw [hsort, hrounds_line key even sn M _ r x hx, rounds_threshold up _ (Nat.le_refl _) (pos_lt hx)]
  have h : zeros P (fun p => M r (pos W sn r p)) W = rz P W M r :=
    sum_bij (fun _ h => pos_lt h) (fun _ h => pos_lt h) (fun _ h => pos_pos h) (fun _ h => pos_pos h)
      fun x => nz (P (M r x))
  rw [h]

theorem nz_dec (a b : Nat) : nz (decide (a ≤ b)) = if b < a then 1 else 0 := by
  unfold nz
  by_cases h : a ≤ b
  · rw [ifp (decide_eq_true h), ifn (by omega)]
  · rw [ifn (by rw [decide_eq_false h]; decide), ifp (by omega)]

theorem cz_le (P : α → Bool) (R : Nat) (M : Arr α) (x : Nat) : cz P R M x ≤ R := by
  have h := sum_le (n := R) fun r _ => nz_le (P (M r x))
  rw [sum_const, Nat.mul_one] at h; exact h

theorem rz_le (P : α → Bool) (W : Nat) (M : Arr α) (r : Nat) : rz P W M r ≤ W := by
  have h := sum_le (n := W) fun x _ => nz_le (P (M r x))
  rw [sum_const, Nat.mul_one] at h; exact h

/-! ### The three permutations, by the places the records come from -/

/-- Rotate row `r` by `r` inside each group of `s` columns. -/
def i1 (s r x : Nat) : Nat := x / s * s + (x % s + s - r % s) % s
/-- Rotate row `r` by `r` groups of `s` columns. -/
def i2 (s r x : Nat) : Nat := (x / s + s - r % s) % s * s + x % s
/-- Rotate column `x` by `x` inside each band of `s` rows. -/
def i3 (s r x : Nat) : Nat := r / s * s + (r % s + s - x % s) % s

def permH (e : Nat → Nat → Nat) (M : Arr α) : Arr α := fun r x => M r (e r x)
def permV (e : Nat → Nat → Nat) (M : Arr α) : Arr α := fun r x => M (e r x) x

theorem join_lt {s a b n : Nat} (ha : a < n) (hb : b < s) : a * s + b < n * s := by
  have h : (a + 1) * s ≤ n * s := Nat.mul_le_mul_right s ha
  rw [Nat.succ_mul] at h; omega

theorem i1_lt {s r x : Nat} (hs : 0 < s) (hx : x < s * s) : i1 s r x < s * s :=
  join_lt (Nat.div_lt_of_lt_mul hx) (rot_lt hs)

theorem i2_lt {s r x : Nat} (hs : 0 < s) : i2 s r x < s * s :=
  join_lt (rot_lt hs) (Nat.mod_lt _ hs)

theorem i3_lt {s ρ r x : Nat} (hs : 0 < s) (hr : r < ρ * s) : i3 s r x < ρ * s :=
  join_lt (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)) (rot_lt hs)

/-! ### Columns whose numbers of zeros nearly agree -/

/-- All columns are sorted and their numbers of zeros lie in `[m, m + d]`. -/
def Near (P : α → Bool) (R W d : Nat) (M : Arr α) : Prop :=
  ∃ (v : Nat → Nat) (m : Nat), (∀ r x, r < R → x < W → P (M r x) = decide (v x ≤ r)) ∧
    ∀ x, x < W → m ≤ v x ∧ v x ≤ m + d

theorem near_vsort (up : Up key P) {R W d m : Nat} {M : Arr α}
    (h : ∀ x, x < W → m ≤ cz P R M x ∧ cz P R M x ≤ m + d) : Near P R W d (vsort key R M) :=
  ⟨cz P R M, m, fun _ x hr _ => vsort_thr up M hr x, h⟩

/-- The first five phases. -/
theorem phase_a (up : Up key P) {s R : Nat} (hs : 0 < s) (M : Arr α) :
    Near P R (s * s) (2 * s)
      (vsort key R (permH (i2 s) (vsort key R (permH (i1 s) (vsort key R M))))) := by
  let z := cz P R M
  let w := cz P R (permH (i1 s) (vsort key R M))
  let μ : Nat → Nat := fun j => sum s fun i => z (j * s + i) / s
  have one : ∀ x, x < s * s → μ (x / s) ≤ w x ∧ w x ≤ μ (x / s) + s := by
    intro x hx
    have e : w x = sum R (fun r => if r < z (x / s * s + (x % s + s - r % s) % s) then 1 else 0) := by
      refine sum_congr fun r hr => ?_
      show nz (P (vsort key R M r (i1 s r x))) = _
      rw [vsort_thr up M hr, nz_dec]; rfl
    rw [e]
    exact rotation hs (fun i => z (x / s * s + i)) (fun i _ => cz_le P R M _) (Nat.mod_lt x hs)
  refine near_vsort up (m := sum s fun j => μ j / s) fun x hx => ?_
  have e : cz P R (permH (i2 s) (vsort key R (permH (i1 s) (vsort key R M)))) x =
      sum R (fun r => if r < w ((x / s + s - r % s) % s * s + x % s) then 1 else 0) := by
    refine sum_congr fun r hr => ?_
    show nz (P (vsort key R (permH (i1 s) (vsort key R M)) r (i2 s r x))) = _
    rw [vsort_thr up _ hr, nz_dec]; rfl
  have xs := Nat.mod_lt x hs
  have h := rotation (n := R) hs (fun j => w (j * s + x % s)) (fun j _ => cz_le P R _ _)
    (Nat.div_lt_of_lt_mul hx)
  rw [← e] at h
  have each : ∀ j, j < s → μ j / s ≤ w (j * s + x % s) / s ∧ w (j * s + x % s) / s ≤ μ j / s + 1 := by
    intro j hj
    have h := one (j * s + x % s) (join_lt hj xs)
    rw [show (j * s + x % s) / s = j by
      rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt xs, Nat.add_zero]] at h
    have h2 := Nat.div_le_div_right (c := s) h.2
    rw [Nat.add_div_right _ hs] at h2
    exact ⟨Nat.div_le_div_right h.1, h2⟩
  have l := sum_le fun j hj => (each j hj).1
  have u := sum_le fun j hj => (each j hj).2
  rw [sum_add, sum_const, Nat.mul_one] at u
  omega

/-- Rows that are far from the boundary are constant, the others lie in three bands. -/
theorem phase_b (up : Up key P) {s ρ : Nat} (hs : 0 < s) (even : s * s % 2 = 0) {M : Arr α}
    (h : Near P (ρ * s) (s * s) (2 * s) M) :
    Near P (ρ * s) (s * s) 6
      (vsort key (ρ * s) (permH (i2 s) (hsort key (s * s) false
        (permV (i3 s) (hsort key (s * s) false M))))) := by
  obtain ⟨v, m, cols, near⟩ := h
  let y := rz P (s * s) M
  let y' := rz P (s * s) (permV (i3 s) (hsort key (s * s) false M))
  let μ : Nat → Nat := fun β => sum s fun j => y (β * s + j) / s
  have yform : ∀ r, r < ρ * s → y r = sum (s * s) fun x => if r < v x then 1 else 0 := fun r hr =>
    sum_congr fun x hx => by show nz (P (M r x)) = _; rw [cols r x hr hx, nz_dec]
  have yfull : ∀ r, r < ρ * s → r < m → y r = s * s := fun r hr h => by
    rw [yform r hr, sum_congr (h := fun _ => 1) fun x hx => ifp (by have := (near x hx).1; omega), sum_const,
      Nat.mul_one]
  have yzero : ∀ r, r < ρ * s → m + 2 * s ≤ r → y r = 0 := fun r hr h => by
    rw [yform r hr]
    exact sum_zero fun x hx => ifn (by have := (near x hx).2; omega)
  have y'form : ∀ r, r < ρ * s → y' r =
      sum (s * s) fun x => if x < y (r / s * s + (r % s + s - x % s) % s) then 1 else 0 := by
    intro r hr
    refine sum_congr fun x hx => ?_
    show nz (P (hsort key (s * s) false M (i3 s r x) x)) = _
    rw [hsort_thr up even false M _ hx, nz_dec]; rfl
  have bandrow : ∀ β i, i < s → (β * s + i) / s = β ∧ (β * s + i) % s = i := by
    intro β i hi
    rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    exact ⟨rfl, rfl⟩
  have near' : ∀ β i, β < ρ → i < s → μ β ≤ y' (β * s + i) ∧ y' (β * s + i) ≤ μ β + s := by
    intro β i hβ hi
    obtain ⟨d, e⟩ := bandrow β i hi
    rw [y'form _ (join_lt hβ hi), d, e]
    exact rotation hs (fun j => y (β * s + j)) (fun j _ => rz_le P _ _ _) hi
  have μle : ∀ β, μ β ≤ s * s := fun β => by
    have h := sum_le (n := s) fun j _ => Nat.div_le_div_right (c := s) (rz_le P (s * s) M (β * s + j))
    rw [sum_const, Nat.mul_div_cancel _ hs] at h
    exact h
  -- the contribution of one band to a column
  let T : Nat → Nat → Nat := fun x β => sum s fun i =>
    if (x / s + s - i) % s * s + x % s < y' (β * s + i) then 1 else 0
  have czT : ∀ x, x < s * s → cz P (ρ * s) (permH (i2 s) (hsort key (s * s) false
      (permV (i3 s) (hsort key (s * s) false M)))) x = sum ρ (T x) := by
    intro x hx
    unfold cz
    rw [sum_mul]
    refine sum_congr fun β _ => sum_congr fun i hi => ?_
    show nz (P (hsort key (s * s) false _ (β * s + i) (i2 s (β * s + i) x))) = _
    rw [hsort_thr up even false _ _ (i2_lt hs), nz_dec]
    unfold i2
    rw [(bandrow β i hi).2]; rfl
  have turn : ∀ x, x < s * s → ∀ G : Nat → Nat, sum s (fun i => G ((x / s + s - i) % s)) = sum s G := by
    intro x hx G
    have hq := Nat.div_lt_of_lt_mul hx
    exact sum_bij (fun _ _ => rot_lt hs) (fun _ _ => rot_lt hs)
      (fun i hi => ((rot_swap hq hi (rot_lt hs)).mp rfl).symm)
      (fun i hi => ((rot_swap hq hi (rot_lt hs)).mp rfl).symm) G
  have band : ∀ x, x < s * s → ∀ β, β < ρ → μ β / s ≤ T x β ∧
      T x β ≤ μ β / s + 2 * (if m / s ≤ β ∧ β < m / s + 3 then 1 else 0) := by
    intro x hx β hβ
    have xs := Nat.mod_lt x hs
    by_cases c : m / s ≤ β ∧ β < m / s + 3
    · rw [ifp c]
      have l : sum s (fun i => if (x / s + s - i) % s * s + x % s < μ β then 1 else 0) ≤ T x β :=
        sum_le fun i hi => by have := (near' β i hβ hi).1; split <;> split <;> omega
      have u : T x β ≤ sum s (fun i => if (x / s + s - i) % s * s + x % s < μ β + s then 1 else 0) :=
        sum_le fun i hi => by have := (near' β i hβ hi).2; split <;> split <;> omega
      rw [turn x hx fun u => if u * s + x % s < μ β then 1 else 0] at l
      rw [turn x hx fun u => if u * s + x % s < μ β + s then 1 else 0] at u
      have l' := le_count_step xs (μle β)
      have u' := count_step_le (c := x % s) hs (μ β + s)
      rw [Nat.add_div_right _ hs] at u'
      omega
    · rw [ifn c]
      by_cases low : β < m / s
      · have full : ∀ j, j < s → y (β * s + j) = s * s := fun j hj => by
          have h1 : (β + 1) * s ≤ m / s * s := Nat.mul_le_mul_right s low
          have h2 := Nat.div_mul_le_self m s
          rw [Nat.succ_mul] at h1
          exact yfull _ (join_lt hβ hj) (by omega)
        have hμ : μ β / s = s := by
          have : μ β = s * s := by
            show sum s _ = _
            rw [sum_congr (h := fun _ => s) fun j hj => by
              rw [full j hj, Nat.mul_div_cancel _ hs], sum_const]
          rw [this, Nat.mul_div_cancel _ hs]
        have hT : T x β = s := by
          show sum s _ = _
          rw [sum_congr (h := fun _ => 1) fun i hi => ifp ?_, sum_const, Nat.mul_one]
          have : y' (β * s + i) = s * s := by
            obtain ⟨d, e⟩ := bandrow β i hi
            rw [y'form _ (join_lt hβ hi), d, e, sum_congr (h := fun _ => 1) fun x hx => ifp (by
              rw [full _ (rot_lt hs)]; exact hx), sum_const, Nat.mul_one]
          rw [this]
          exact join_lt (rot_lt hs) xs
        omega
      · have none' : ∀ j, j < s → y (β * s + j) = 0 := fun j hj => by
          have h1 : (m / s + 3) * s ≤ β * s := Nat.mul_le_mul_right s (by omega)
          have h2 : m < (m / s + 1) * s := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ m hs
          rw [Nat.add_mul] at h1
          rw [Nat.succ_mul] at h2
          exact yzero _ (join_lt hβ hj) (by omega)
        have hμ : μ β = 0 := sum_zero fun j hj => by rw [none' j hj, Nat.zero_div]
        have hT : T x β = 0 := by
          refine sum_zero fun i hi => ifn ?_
          have : y' (β * s + i) = 0 := by
            obtain ⟨d, e⟩ := bandrow β i hi
            rw [y'form _ (join_lt hβ hi), d, e]
            exact sum_zero fun x _ => ifn (by rw [none' _ (rot_lt hs)]; omega)
          omega
        rw [hT, hμ, Nat.zero_div]; omega
  refine near_vsort up (m := sum ρ fun β => μ β / s) fun x hx => ?_
  rw [czT x hx]
  refine ⟨sum_le fun β hβ => (band x hx β hβ).1, ?_⟩
  have u := sum_le fun β hβ => (band x hx β hβ).2
  rw [sum_add] at u
  have w : sum ρ (fun β => 2 * (if m / s ≤ β ∧ β < m / s + 3 then 1 else 0)) =
      sum ρ (fun β => if m / s ≤ β ∧ β < m / s + 3 then 1 else 0) +
        sum ρ (fun β => if m / s ≤ β ∧ β < m / s + 3 then 1 else 0) := by
    rw [← sum_add]; exact sum_congr fun _ _ => Nat.two_mul _
  have c := count_window ρ (m / s) 3
  omega

/-- Two adjacent rows of the snake cover a column once, up to one. -/
private theorem pairs {W : Nat} (y : Nat → Nat) (hy : ∀ r, y r ≤ W) : ∀ h d, d ≤ 2 * h → ∀ N, ∃ K, ∀ x, x < W →
    K ≤ sum d (fun i => if pos W true (N + i) x < y (N + i) then 1 else 0) ∧
      sum d (fun i => if pos W true (N + i) x < y (N + i) then 1 else 0) ≤ K + (d + 1) / 2 := by
  intro h
  induction h with
  | zero => intro d hd N; exact ⟨0, fun x _ => by rw [show d = 0 by omega]; exact ⟨Nat.le_refl _, Nat.zero_le _⟩⟩
  | succ h ih =>
    intro d hd N
    by_cases small : d < 2
    · refine ⟨0, fun x _ => ⟨Nat.zero_le _, ?_⟩⟩
      have := sum_le (n := d) (g := fun i => if pos W true (N + i) x < y (N + i) then 1 else 0)
        (h := fun _ => 1) fun i _ => by split <;> omega
      rw [sum_const] at this
      omega
    · obtain ⟨e, rfl⟩ : ∃ e, d = 2 + e := ⟨d - 2, by omega⟩
      obtain ⟨K, hK⟩ := ih e (by omega) (N + 2)
      refine ⟨K + (if W ≤ y N + y (N + 1) then 1 else 0), fun x hx => ?_⟩
      have h := hK x hx
      rw [sum_split, show (fun i => if pos W true (N + (2 + i)) x < y (N + (2 + i)) then 1 else 0) =
        fun i => if pos W true (N + 2 + i) x < y (N + 2 + i) then 1 else 0 from
          funext fun i => by rw [Nat.add_assoc]]
      have two : sum 2 (fun i => if pos W true (N + i) x < y (N + i) then 1 else 0) =
          (if pos W true N x < y N then 1 else 0) + (if pos W true (N + 1) x < y (N + 1) then 1 else 0) := by
        simp only [sum, Nat.zero_add, Nat.add_zero]
      have h1 := hy N
      have h2 := hy (N + 1)
      rw [two]
      generalize sum e (fun i => if pos W true (N + 2 + i) x < y (N + 2 + i) then 1 else 0) = rest at h ⊢
      by_cases o : N % 2 = 1
      · have p1 : pos W true N x = W - 1 - x := ifp ⟨rfl, o⟩
        have p2 : pos W true (N + 1) x = x := ifn (by omega)
        rw [p1, p2]
        split <;> split <;> split <;> omega
      · have p1 : pos W true N x = x := ifn (by omega)
        have p2 : pos W true (N + 1) x = W - 1 - x := ifp ⟨rfl, by omega⟩
        rw [p1, p2]
        split <;> split <;> split <;> omega

/-- A snake row sort and a column sort halve the spread. -/
theorem phase_c (up : Up key P) {R W d : Nat} (even : W % 2 = 0) {M : Arr α} (h : Near P R W d M) :
    Near P R W ((d + 1) / 2) (vsort key R (hsort key W true M)) := by
  obtain ⟨v, m, cols, near⟩ := h
  obtain ⟨y, ya, yb⟩ : ∃ y : Nat → Nat, (∀ r, r < R → y r = rz P W M r) ∧ ∀ r, ¬ r < R → y r = 0 :=
    ⟨fun r => if r < R then rz P W M r else 0, fun r h => ifp h, fun r h => ifn h⟩
  have hy : ∀ r, y r ≤ W := fun r => by
    by_cases h : r < R
    · rw [ya r h]; exact rz_le P W M r
    · rw [yb r h]; exact Nat.zero_le _
  have yin : ∀ r, r < R → y r = sum W fun x => if r < v x then 1 else 0 := fun r hr => by
    rw [ya r hr]
    exact sum_congr fun x hx => by rw [cols r x hr hx, nz_dec]
  obtain ⟨K, hK⟩ := pairs y hy (d + 1) d (by omega) m
  refine near_vsort up (m := sum m (fun r => if r < R then 1 else 0) + K) fun x hx => ?_
  have e : cz P R (hsort key W true M) x =
      sum m (fun r => if r < R then 1 else 0) +
        sum d (fun i => if pos W true (m + i) x < y (m + i) then 1 else 0) := by
    have a1 : cz P R (hsort key W true M) x = sum R (fun r => if pos W true r x < y r then 1 else 0) := by
      refine sum_congr fun r hr => ?_
      rw [hsort_thr up even true M r hx, nz_dec, ya r hr]
    have a2 : sum R (fun r => if pos W true r x < y r then 1 else 0) =
        sum (m + d + R) (fun r => if pos W true r x < y r then 1 else 0) :=
      (sum_cut (by omega) fun r h1 _ => ifn (by rw [yb r (by omega)]; omega)).symm
    have a3 : sum (m + d + R) (fun r => if pos W true r x < y r then 1 else 0) =
        sum (m + d) (fun r => if pos W true r x < y r then 1 else 0) :=
      sum_cut (by omega) fun r h1 _ => ifn (by
        by_cases hr : r < R
        · rw [yin r hr, sum_zero fun x hx => ifn (by have := (near x hx).2; omega)]; omega
        · rw [yb r hr]; omega)
    have a4 : sum m (fun r => if pos W true r x < y r then 1 else 0) = sum m (fun r => if r < R then 1 else 0) := by
      refine sum_congr fun r hm => ?_
      by_cases hr : r < R
      · rw [ifp hr, ifp]
        rw [yin r hr, sum_congr (h := fun _ => 1) fun x hx => ifp (by have := (near x hx).1; omega), sum_const,
          Nat.mul_one]
        exact pos_lt hx
      · rw [ifn hr, ifn (by rw [yb r hr]; omega)]
    rw [a1, a2, a3, sum_split, a4]
  have := hK x hx
  rw [e]; omega

/-- The last row sort. -/
theorem phase_d (up : Up key P) {R W : Nat} (even : W % 2 = 0) {M : Arr α} (h : Near P R W 1 M) :
    ∃ Z, ∀ r x, r < R → x < W → P (hsort key W true M r x) = decide (Z ≤ rank W r x) := by
  obtain ⟨v, m, cols, near⟩ := h
  have yform : ∀ r, r < R → rz P W M r = sum W fun x => if r < v x then 1 else 0 := fun r hr =>
    sum_congr fun x hx => by rw [cols r x hr hx, nz_dec]
  refine ⟨m * W + (if m < R then rz P W M m else 0), fun r x hr hx => ?_⟩
  rw [hsort_thr up even true M r hx]
  have px := pos_lt (sn := true) (r := r) hx
  have le := rz_le P W M m
  unfold rank
  rcases Nat.lt_trichotomy r m with h | h | h
  · have full : rz P W M r = W := by
      rw [yform r hr, sum_congr (h := fun _ => 1) fun x hx => ifp (by have := (near x hx).1; omega), sum_const,
        Nat.mul_one]
    have : (r + 1) * W ≤ m * W := Nat.mul_le_mul_right W h
    rw [Nat.succ_mul] at this
    rw [full, decide_eq_false (by omega), decide_eq_false (by omega)]
  · subst h
    rw [ifp hr]
    by_cases c : rz P W M r ≤ pos W true r x
    · rw [decide_eq_true c, decide_eq_true (by omega)]
    · rw [decide_eq_false c, decide_eq_false (by omega)]
  · have none' : rz P W M r = 0 := by
      rw [yform r hr]
      exact sum_zero fun x hx => ifn (by have := (near x hx).2; omega)
    have : (m + 1) * W ≤ r * W := Nat.mul_le_mul_right W h
    rw [Nat.succ_mul] at this
    rw [none', decide_eq_true (Nat.zero_le _), decide_eq_true (by split <;> omega)]

/-! ### The algorithm -/

variable (key)

def stageA (s R : Nat) (M : Arr α) : Arr α :=
  vsort key R (permH (i2 s) (vsort key R (permH (i1 s) (vsort key R M))))

def stageB (s R : Nat) (M : Arr α) : Arr α :=
  vsort key R (permH (i2 s) (hsort key (s * s) false (permV (i3 s) (hsort key (s * s) false M))))

def stageC (s R : Nat) (M : Arr α) : Arr α := vsort key R (hsort key (s * s) true M)

/-- Seven column sorts, six row sorts, three permutations of rows and one of columns. -/
def fullsort (s R : Nat) (M : Arr α) : Arr α :=
  hsort key (s * s) true (stageC key s R (stageC key s R (stageC key s R (stageB key s R (stageA key s R M)))))

variable {key}

theorem fullsort_thr (up : Up key P) {s ρ : Nat} (hs : 0 < s) (even : s % 2 = 0) (M : Arr α) :
    ∃ Z, ∀ r x, r < ρ * s → x < s * s → P (fullsort key s (ρ * s) M r x) = decide (Z ≤ rank (s * s) r x) := by
  have e : s * s % 2 = 0 := by rw [Nat.mul_mod, even]
  exact phase_d up e (phase_c up e (phase_c up e (phase_c up e (phase_b up hs e (phase_a up hs M)))))

/-- **The mesh sort.** After `fullsort` the keys increase in snake order. -/
theorem fullsort_sorted {s ρ : Nat} (hs : 0 < s) (even : s % 2 = 0) (M : Arr α) {r x r' x' : Nat}
    (hr : r < ρ * s) (hx : x < s * s) (hr' : r' < ρ * s) (hx' : x' < s * s)
    (h : rank (s * s) r x ≤ rank (s * s) r' x') :
    key (fullsort key s (ρ * s) M r x) ≤ key (fullsort key s (ρ * s) M r' x') := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨Z, thr⟩ := fullsort_thr (up_above (key := key) (key (fullsort key s (ρ * s) M r' x'))) hs even (ρ := ρ) M
  have e1 := thr r x hr hx
  have e2 := thr r' x' hr' hx'
  rw [decide_eq_true bad] at e1
  rw [decide_eq_false (Nat.lt_irrefl _)] at e2
  have h1 := of_decide_eq_true e1.symm
  have h2 := of_decide_eq_false e2.symm
  omega

#print axioms fullsort_sorted
end mesh
end CA.Mesh
