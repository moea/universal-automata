import Universal.Readout

/-! A lower bound on the delay per simulated step.

The target moves four layers of `p` values by one cell per step, to the west, east,
north and south. Let an automaton of radius `R` over at most `2^k` symbols carry out
`n` steps of an `nx × ny` grouping of this target in `g` steps, with blocks of side
`W` and any translation. Two estimates do not depend on the grouping.

* Values that move apart horizontally have to be carried apart by the host, whatever its
  translation is: `n W ≤ R g nx` (`apart`).
* A layer that crosses a horizontal line has to pass through a strip of `R` rows:
  `n nx log p ≤ k R g W` (`across`).

Their product gives `n² log p ≤ k (R g)²` (`steps`). The bound concerns the delay for
each simulated step. It does not become weaker if many steps are simulated at once. -/
namespace CA.Layers
open BlockLower TargetGrouping Readout

/-- One value for each of the directions west, east, north and south. -/
abbrev Word (p : Nat) := Fin p × Fin p × Fin p × Fin p

/-- Every layer moves by one cell in its direction. Arguments are centre, west, east,
north, south. -/
def move {p : Nat} (_ w e n s : Word p) : Word p := (e.1, w.2.1, s.2.2.1, n.2.2.2)

theorem moved {p : Nat} (n : Nat) (c : Config (Word p)) (x y : Int) :
    iter (VN move).step n c x y =
      ((c (x + n) y).1, (c (x - n) y).2.1, (c x (y + n)).2.2.1, (c x (y - n)).2.2.2) := by
  induction n generalizing x y with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter_succ_apply, VN_step]
    simp only [move, ih]
    rw [show x + 1 + (n : Int) = x + ↑(n + 1) by omega, show x - 1 - (n : Int) = x - ↑(n + 1) by omega,
      show y + 1 + (n : Int) = y + ↑(n + 1) by omega, show y - 1 - (n : Int) = y - ↑(n + 1) by omega]

variable {A S : Type} {F : Automaton A} {nx ny n g R p : Nat} {W dx dy : Int}

/-- Rounds of a simulation of a power of a grouping, for a target that contains the layers. -/
private theorem rounds (hx : 0 < nx) (hy : 0 < ny) {h : Config S → Config S} (ι : Word p → S)
    (sub : ∀ c : Config (Word p), h (fun x y => ι (c x y)) = fun x y => ι ((VN move).step c x y))
    {φ : (Fin nx → Fin ny → S) → Config A}
    (step : ∀ C x y, iter F.step g (enc W φ C) (x + dx) (y + dy) =
      enc W φ (iter (grouped hx hy h) n C) x y) (k : Nat) (c : Config (Word p)) (x y : Int) :
    iter F.step (k * g) (enc W φ (pack nx ny fun x y => ι (c x y))) (x + k * dx) (y + k * dy) =
      enc W φ (pack nx ny fun x y => ι (iter (VN move).step (k * n) c x y)) x y := by
  have subs : ∀ n (c : Config (Word p)), iter h n (fun x y => ι (c x y)) =
      fun x y => ι (iter (VN move).step n c x y) := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro c; rw [iter, sub, ih, iter]
  have all : ∀ k, iter (corrected F g dx dy) k (enc W φ (pack nx ny fun x y => ι (c x y))) =
      enc W φ (pack nx ny fun x y => ι (iter (VN move).step (k * n) c x y)) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ k ih =>
      rw [iter_succ_apply, ih, Nat.succ_mul, iter_add]
      funext x y
      have e := step (pack nx ny fun x y => ι (iter (VN move).step (k * n) c x y)) x y
      rw [iter_grouped, subs] at e
      exact e
  rw [← all, iter_corrected]
  rfl

/-- The light cone, read backwards. -/
private theorem caused (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R) (g : Nat)
    {c d : Config A} {x y : Int} (ne : iter F.step g c x y ≠ iter F.step g d x y) :
    ∃ i j : Int, x - ↑(R * g) ≤ i ∧ i ≤ x + ↑(R * g) ∧ c i j ≠ d i j := by
  apply Classical.byContradiction
  intro none
  apply ne
  apply cone radius
  intro i j h1 h2 _ _
  apply Classical.byContradiction
  intro differ
  exact none ⟨i, j, h1, h2, differ⟩

private theorem same_block {x : Int} (hW : 0 < W) (X : Int) {i : Int} (h0 : 0 ≤ i) (h1 : i < W)
    (e : x = W * X + i) : x / W = X ∧ x % W = i := by
  subst e
  rw [Int.add_comm]
  exact ⟨by rw [Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt h0 h1, Int.zero_add],
    by rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]⟩

section
variable (hx : 0 < nx) (hy : 0 < ny) {h : Config S → Config S} (ι : Word p → S)
  (one : Function.Injective ι)
  (sub : ∀ c : Config (Word p), h (fun x y => ι (c x y)) = fun x y => ι ((VN move).step c x y))
  (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R)
  (run : RunsDrift F.step (iter (grouped hx hy h) n) W g dx dy) (hp : 2 ≤ p)

include one sub radius run hp in
/-- **Values that move apart.** -/
theorem apart : n * W ≤ ↑(R * g) * nx := by
  obtain ⟨φ, hW, _, inj, step⟩ := run
  have turn := rounds (p := p) hx hy ι sub step
  let o : Fin p := ⟨0, by omega⟩
  let i : Fin p := ⟨1, by omega⟩
  let zero : Config (Word p) := fun _ _ => (o, o, o, o)
  let both : Config (Word p) := fun x y => if x = 0 ∧ y = 0 then (i, i, o, o) else (o, o, o, o)
  -- After `W nx` rounds the two values are in the groups `±N`.
  let w := W.toNat
  have cw : (w : Int) = W := Int.toNat_of_nonneg (by omega)
  let N : Int := w * n
  have hN : 0 ≤ N := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have steps : ((w * nx * n : Nat) : Int) = nx * N := by
    simp only [N, Int.natCast_mul]; ac_rfl
  have oi : o ≠ i := by intro e; exact absurd (congrArg Fin.val e) Nat.zero_ne_one
  -- Some cell of such a block shows the value.
  have shown : ∀ X : Int, (X = N ∨ X = -N) → ∃ x y : Int, W * X ≤ x ∧ x < W * X + W ∧
      enc W φ (pack nx ny fun x y => ι (iter (VN move).step (w * nx * n) both x y)) x y ≠
      enc W φ (pack nx ny fun x y => ι (iter (VN move).step (w * nx * n) zero x y)) x y := by
    intro X hX
    have differ : pack nx ny (fun x y => ι (iter (VN move).step (w * nx * n) both x y)) X 0 ≠
        pack nx ny (fun x y => ι (iter (VN move).step (w * nx * n) zero x y)) X 0 := by
      intro e
      have e := one (congrFun (congrFun e ⟨0, hx⟩) ⟨0, hy⟩)
      rw [moved, moved] at e
      simp only [both, zero, steps, Int.natCast_zero, Int.add_zero, Int.mul_zero, and_true] at e
      rcases hX with rfl | rfl
      · have e := congrArg (fun v : Word p => v.2.1) e
        simp only [Int.sub_self, ite_true] at e
        exact oi e.symm
      · have e := congrArg (fun v : Word p => v.1) e
        simp only [Int.mul_neg, Int.add_left_neg, ite_true] at e
        exact oi e.symm
    apply Classical.byContradiction
    intro none
    apply differ
    apply inj
    intro a b ha ha' hb hb'
    apply Classical.byContradiction
    intro ne
    apply none
    obtain ⟨d1, m1⟩ := same_block hW X ha ha' rfl
    obtain ⟨d2, m2⟩ := same_block hW 0 hb hb' rfl
    refine ⟨W * X + a, W * 0 + b, by omega, by omega, ?_⟩
    simp only [enc, d1, m1, d2, m2]
    exact ne
  -- It was caused by a cell of the block at the origin.
  have cause : ∀ x y : Int,
      enc W φ (pack nx ny fun x y => ι (iter (VN move).step (w * nx * n) both x y)) x y ≠
      enc W φ (pack nx ny fun x y => ι (iter (VN move).step (w * nx * n) zero x y)) x y →
      ∃ i : Int, 0 ≤ i ∧ i < W ∧ x + ↑(w * nx) * dx - ↑(R * (w * nx * g)) ≤ i ∧
        i ≤ x + ↑(w * nx) * dx + ↑(R * (w * nx * g)) := by
    intro x y ne
    rw [← turn, ← turn] at ne
    obtain ⟨a, b, h1, h2, ne⟩ := caused radius _ ne
    have home : a / W = 0 := by
      apply Classical.byContradiction
      intro off
      apply ne
      simp only [enc]
      congr 1
      funext u v
      have hu := u.isLt
      have far : (nx : Int) * (a / W) + u.val ≠ 0 := by
        intro e
        rcases Int.lt_or_gt_of_ne off with neg | pos
        · have := Int.mul_le_mul_of_nonneg_left (show a / W ≤ -1 by omega) (Int.natCast_nonneg nx)
          omega
        · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a / W by omega) (Int.natCast_nonneg nx)
          omega
      simp only [pack, both, zero, far, false_and, ite_false]
    have lo := Int.emod_nonneg a (show W ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos a hW
    have e := Int.mul_ediv_add_emod a W
    rw [home, Int.mul_zero, Int.zero_add] at e
    exact ⟨a, by omega, by omega, h1, h2⟩
  obtain ⟨x, y, _, hi, ne⟩ := shown (-N) (.inr rfl)
  obtain ⟨x', y', lo', _, ne'⟩ := shown N (.inl rfl)
  obtain ⟨a, a0, _, _, a3⟩ := cause x y ne
  obtain ⟨a', _, a1', a2', _⟩ := cause x' y' ne'
  rw [Int.mul_neg] at hi
  have wide : W * N < W * (↑(R * g) * nx + 1) := by
    have e : ((R * (w * nx * g) : Nat) : Int) = W * (↑(R * g) * nx) := by
      rw [← cw]; simp only [Int.natCast_mul]; ac_rfl
    rw [Int.mul_add, Int.mul_one, ← e]
    omega
  have := Int.lt_of_mul_lt_mul_left wide (Int.le_of_lt hW)
  have e : N = n * W := by simp only [N, cw]; exact Int.mul_comm _ _
  omega

/-! The strip of `R` rows at a horizontal line. -/

/-- The half-plane to the south of the line (`true`) or to the north of it. -/
private def Half (s : Bool) (y : Int) : Prop := if s then 0 ≤ y else y < 0

/-- A half-plane is determined by its start and by the strip next to it. -/
private theorem strip (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R) (s : Bool)
    {c d : Config A} {M : Nat} (g : Nat) (start : ∀ x y, Half s y → c x y = d x y)
    (out : ∀ x y, x < 0 ∨ (M : Int) ≤ x → c x y = d x y)
    (record : ∀ t, t < g → ∀ x y : Int, -((R * g : Nat) : Int) ≤ x → x < M + ↑(R * g) →
      ¬ Half s y → -(R : Int) ≤ y → y < R → iter F.step t c x y = iter F.step t d x y) :
    ∀ x y, Half s y → iter F.step g c x y = iter F.step g d x y := by
  have all : ∀ t, t ≤ g → ∀ x y, Half s y → iter F.step t c x y = iter F.step t d x y := by
    intro t
    induction t with
    | zero => exact fun _ => start
    | succ t ih =>
      intro le x y hs
      rw [iter_succ_apply, iter_succ_apply]
      change F.rule _ = F.rule _
      apply congrArg F.rule
      funext k
      have near := radius _ (List.get_mem F.nbhd k)
      generalize F.nbhd.get k = q at near ⊢
      by_cases hq : Half s (y + q.2)
      · exact ih (by omega) _ _ hq
      · have bound : R * t ≤ R * g := Nat.mul_le_mul_left R (by omega)
        by_cases inside : -((R * g : Nat) : Int) ≤ x + q.1 ∧ x + q.1 < M + ↑(R * g)
        · refine record t (by omega) _ _ inside.1 inside.2 hq ?_ ?_ <;>
            (unfold Half at hs hq; cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hs hq <;> omega)
        · apply cone radius
          intro i j h1 h2 _ _
          apply out
          omega
  exact all g (Nat.le_refl g)

include one sub radius run hp in
/-- **A layer that crosses a line.** -/
theorem across (a : Coded A) (K : Nat) :
    p ^ (n * (K * nx)) ≤ a.m ^ ((K * W.toNat + 2 * (R * g)) * R * g) := by
  obtain ⟨φ, hW, _, inj, step⟩ := run
  have turn := rounds (p := p) hx hy ι sub step 1
  let w := W.toNat
  have cw : (w : Int) = W := Int.toNat_of_nonneg (by omega)
  let o : Fin p := ⟨0, by omega⟩
  -- The translation decides which layer is used.
  obtain ⟨s, hs⟩ : ∃ s : Bool, ∀ y, Half s y → Half s (y + dy) := by
    by_cases h : 0 ≤ dy
    · exact ⟨true, fun y hy => by simp only [Half, ite_true] at hy ⊢; omega⟩
    · exact ⟨false, fun y hy => by simp only [Half, Bool.false_eq_true, ite_false] at hy ⊢; omega⟩
  let put : Fin p → Word p := fun v => if s then (o, o, o, v) else (o, o, v, o)
  -- The values `u` stand in `n` rows next to the line, on the other side.
  let top : Int := if s then -(n : Int) else 0
  let word : (Fin (K * nx) → Fin n → Fin p) → Config (Word p) := fun u x y =>
    if h : (0 ≤ x ∧ x < ↑(K * nx)) ∧ 0 ≤ y - top ∧ y - top < n then
      put (u ⟨x.toNat, by omega⟩ ⟨(y - top).toNat, by omega⟩) else (o, o, o, o)
  have zero : put o = (o, o, o, o) := by simp only [put]; split <;> rfl
  let E : (Fin (K * nx) → Fin n → Fin p) → Config A := fun u => enc W φ (pack nx ny fun x y => ι (word u x y))
  let record : (Fin (K * nx) → Fin n → Fin p) → Fin g → Fin R → Fin (K * w + 2 * (R * g)) → A :=
    fun u t r i => iter F.step t.val (E u) (i.val - ↑(R * g)) (if s then r.val - R else r.val)
  let b : Coded (Fin g → Fin R → Fin (K * w + 2 * (R * g)) → A) :=
    ((a.vector (K * w + 2 * (R * g))).vector R).vector g
  have full : BlockLower.Full (((Coded.fin p).vector n).vector (K * nx)) :=
    full_vector (full_vector (show BlockLower.Full (Coded.fin p) from fun _ => rfl) n) (K * nx)
  have size := count full b record ?_
  · simpa only [b, Coded.vector_size, Coded.fin, ← Nat.pow_mul] using size
  intro u v same
  -- The groups of the half-plane are blank at the start.
  have sign : ∀ y : Int, Half s y → ∀ j : Fin ny, Half s (ny * (y / W) + j.val) := by
    intro y hy' j
    have hj := j.isLt
    unfold Half at hy' ⊢
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hy' ⊢
    · have q : y / W ≤ -1 := Int.le_sub_one_of_lt (Int.ediv_neg_of_neg_of_pos hy' hW)
      have := Int.mul_le_mul_of_nonneg_left q (Int.natCast_nonneg ny)
      omega
    · have := Int.mul_nonneg (Int.natCast_nonneg ny) (Int.ediv_nonneg hy' (Int.le_of_lt hW))
      omega
  have beside : ∀ u x y, Half s y → word u x y = (o, o, o, o) := by
    intro u x y h
    apply dite_eq_right
    unfold Half at h
    cases s <;> simp only [top, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> omega
  have start : ∀ x y, Half s y → E u x y = E v x y := by
    intro x y h
    simp only [E, enc]
    congr 1
    funext i j
    simp only [pack, beside _ _ _ (sign y h j)]
  have outside : ∀ x y, x < 0 ∨ ((K * w : Nat) : Int) ≤ x → E u x y = E v x y := by
    intro x y h
    simp only [E, enc]
    congr 1
    funext i j
    have hi := i.isLt
    have off : ∀ u, word u (nx * (x / W) + i.val) (ny * (y / W) + j.val) = (o, o, o, o) := by
      intro u
      apply dite_eq_right
      rcases h with neg | big
      · have q : x / W ≤ -1 := Int.le_sub_one_of_lt (Int.ediv_neg_of_neg_of_pos neg hW)
        have := Int.mul_le_mul_of_nonneg_left q (Int.natCast_nonneg nx)
        omega
      · have q : (K : Int) ≤ x / W := by
          apply (Int.le_ediv_iff_mul_le hW).mpr
          rw [← cw, ← Int.natCast_mul]
          exact big
        have := Int.mul_le_mul_of_nonneg_left q (Int.natCast_nonneg nx)
        rw [Int.natCast_mul, Int.mul_comm (K : Int)]
        omega
    simp only [pack, off]
  have after := strip radius s g start outside (by
    intro t ht x y h1 h2 hs' h3 h4
    have e := congrFun (congrFun (congrFun same ⟨t, ht⟩)
      ⟨(if s then y + R else y).toNat, by
        unfold Half at hs'
        cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hs' ⊢ <;> omega⟩)
      ⟨(x + ↑(R * g)).toNat, by omega⟩
    have ex : ((x + ↑(R * g)).toNat : Int) - ↑(R * g) = x := by omega
    have ey : (if s then (((if s then y + R else y).toNat : Nat) : Int) - R
        else (((if s then y + R else y).toNat : Nat) : Int)) = y := by
      unfold Half at hs'
      cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hs' ⊢ <;> omega
    simpa only [record, ex, ey] using e)
  -- After the round the values stand beyond the line.
  have shown : ∀ X Y : Int, (∀ j : Int, 0 ≤ j → j < W → Half s (W * Y + j)) →
      pack nx ny (fun x y => ι (iter (VN move).step (1 * n) (word u) x y)) X Y =
      pack nx ny (fun x y => ι (iter (VN move).step (1 * n) (word v) x y)) X Y := by
    intro X Y hY
    apply inj
    intro i j hi hi' hj hj'
    obtain ⟨d1, m1⟩ := same_block hW X hi hi' rfl
    obtain ⟨d2, m2⟩ := same_block hW Y hj hj' rfl
    have e := after (W * X + i + ((1 : Nat) : Int) * dx) (W * Y + j + ((1 : Nat) : Int) * dy)
      (by rw [Int.natCast_one, Int.one_mul]; exact hs _ (hY j hj hj'))
    rw [← Nat.one_mul g, turn, turn] at e
    simpa only [enc, d1, m1, d2, m2] using e
  funext i j
  have hi := i.isLt
  have hj := j.isLt
  -- The cell that shows `u i j`.
  let y : Int := if s then j.val else j.val - n
  have hsy : Half s y := by
    unfold Half
    cases s <;> simp only [y, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have ny0 : (ny : Int) ≠ 0 := by omega
  have nx0 : (nx : Int) ≠ 0 := by omega
  have blockY : ∀ j' : Int, 0 ≤ j' → j' < W → Half s (W * (y / ny) + j') := by
    intro j' h0 h1
    unfold Half at hsy ⊢
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hsy ⊢
    · have q : y / ny ≤ -1 := Int.le_sub_one_of_lt (Int.ediv_neg_of_neg_of_pos hsy (by omega))
      have := Int.mul_le_mul_of_nonneg_left q (Int.le_of_lt hW)
      omega
    · have := Int.mul_nonneg (Int.le_of_lt hW) (Int.ediv_nonneg hsy (Int.natCast_nonneg ny))
      omega
  have e := congrFun (congrFun (shown (i.val / (nx : Int)) (y / ny) blockY)
    ⟨((i.val : Int) % nx).toNat, by
      have := Int.emod_nonneg (i.val : Int) nx0
      have := Int.emod_lt_of_pos (i.val : Int) (show (0 : Int) < nx by omega)
      omega⟩)
    ⟨(y % ny).toNat, by
      have := Int.emod_nonneg y ny0
      have := Int.emod_lt_of_pos y (show (0 : Int) < ny by omega)
      omega⟩
  have ex : (nx : Int) * ((i.val : Int) / nx) + (((i.val : Int) % nx).toNat : Int) = i.val := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ nx0)]
    exact Int.mul_ediv_add_emod _ _
  have ey : (ny : Int) * (y / ny) + ((y % ny).toNat : Int) = y := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ ny0)]
    exact Int.mul_ediv_add_emod _ _
  have e := one e
  simp only [ex, ey, Nat.one_mul, moved] at e
  have here : ∀ u : Fin (K * nx) → Fin n → Fin p, word u i.val (j.val + top) = put (u i j) := by
    intro u
    have h : (0 ≤ (i.val : Int) ∧ (i.val : Int) < ↑(K * nx)) ∧ 0 ≤ j.val + top - top ∧
        j.val + top - top < n := by omega
    have e1 : (⟨(i.val : Int).toNat, by omega⟩ : Fin (K * nx)) = i := Fin.ext (by simp)
    have e2 : (⟨(j.val + top - top).toNat, by omega⟩ : Fin n) = j := Fin.ext (by simp only []; omega)
    simp only [word, dite_eq_left h, e1, e2]
  cases s
  · have e := congrArg (fun v : Word p => v.2.2.1) e
    have at' : y + n = j.val + top := by
      simp only [y, top, Bool.false_eq_true, ite_false]; omega
    simp only [at', here] at e
    simpa only [put, Bool.false_eq_true, ite_false] using e
  · have e := congrArg (fun v : Word p => v.2.2.2) e
    have at' : y - n = j.val + top := by
      simp only [y, top, ite_true]; omega
    simp only [at', here] at e
    simpa only [put, ite_true] using e

include one sub radius run hp in
/-- **The delay per simulated step.** -/
theorem steps (a : Coded A) {b k : Nat} (hb : 2 ^ b ≤ p) (hk : a.m ≤ 2 ^ k) :
    n ^ 2 * b ≤ k * (R * g) ^ 2 := by
  have hW : 0 < W := run.choose_spec.1
  have far := apart hx hy ι one sub radius run hp
  have far : n * W.toNat ≤ R * g * nx := by
    have e : (W.toNat : Int) = W := Int.toNat_of_nonneg (by omega)
    rw [← e] at far
    exact_mod_cast far
  have flow : b * n * nx ≤ k * (R * g) * W.toNat := by
    let K := 2 * (k * (R * g) * (R * g)) + 1
    have h := across hx hy ι one sub radius run hp a K
    have h : 2 ^ (b * (n * (K * nx))) ≤ 2 ^ (k * ((K * W.toNat + 2 * (R * g)) * R * g)) := by
      rw [Nat.pow_mul, Nat.pow_mul 2 k]
      exact Nat.le_trans (Nat.pow_le_pow_left hb _) (Nat.le_trans h (Nat.pow_le_pow_left hk _))
    have h := (Nat.pow_le_pow_iff_right (by decide)).mp h
    have e1 : b * (n * (K * nx)) = K * (b * n * nx) := by ac_rfl
    have e2 : k * ((K * W.toNat + 2 * (R * g)) * R * g) =
        K * (k * (R * g) * W.toNat) + 2 * (k * (R * g) * (R * g)) := by
      rw [Nat.mul_assoc _ R g, Nat.add_mul, Nat.mul_add]
      congr 1 <;> ac_rfl
    rw [e1, e2] at h
    have h : K * (b * n * nx) < K * (k * (R * g) * W.toNat + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have := Nat.lt_of_mul_lt_mul_left h
    omega
  have h : nx * (n ^ 2 * b) ≤ nx * (k * (R * g) ^ 2) := by
    calc
      nx * (n ^ 2 * b) = n * (b * n * nx) := by rw [Nat.pow_two]; ac_rfl
      _ ≤ n * (k * (R * g) * W.toNat) := Nat.mul_le_mul_left _ flow
      _ = k * (R * g) * (n * W.toNat) := by ac_rfl
      _ ≤ k * (R * g) * (R * g * nx) := Nat.mul_le_mul_left _ far
      _ = nx * (k * (R * g) ^ 2) := by rw [Nat.pow_two]; ac_rfl
  exact Nat.le_of_mul_le_mul_left h hx

end

/-! The layers on `q` states. -/

private def words (p : Nat) : Coded (Word p) :=
  (Coded.fin p).prod ((Coded.fin p).prod ((Coded.fin p).prod (Coded.fin p)))

private theorem words_size (p : Nat) : (words p).m = p * (p * (p * p)) := rfl

/-- The number of bits in each layer: four words of `bits q` bits fit into `q` states. -/
def bits (q : Nat) : Nat := q.log2 / 4

private theorem fits {q : Nat} (hq : 16 ≤ q) : (words (2 ^ bits q)).m ≤ q := by
  rw [words_size, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  refine Nat.le_trans (Nat.pow_le_pow_right (by decide) ?_) (Nat.log2_self_le (by omega))
  unfold bits
  omega

/-- The moving layers as a labelled cross rule on `q` states. States beyond the words are
read as the word of zeros. For fewer than sixteen states there is no layer, and the rule
is the identity. -/
def target (q : Nat) : Table q q := fun o w e n s =>
  if hq : 16 ≤ q then
    let read : Fin q → Word (2 ^ bits q) := fun i =>
      if h : i.val < (words (2 ^ bits q)).m then (words _).dec ⟨i.val, h⟩
      else (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩)
    Fin.castLE (fits hq) ((words _).enc (move (read o) (read w) (read e) (read n) (read s)))
  else o

/-- **Delay per simulated step under grouping.** Let `F` have radius at most `R` and at most
`2^k` symbols. If `g` steps of `F` carry out `n` steps of any grouping of the moving layers on
`q ≥ 16` states, with blocks of any side and any translation, then
`n² ⌊log₂ q⌋ ≤ 7 k (R g)²`. -/
theorem slowdown_per_step (F : Automaton A) (a : Coded A) {k : Nat} (hk : a.m ≤ 2 ^ k)
    (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R) {q : Nat} (hq : 16 ≤ q)
    (hx : 0 < nx) (hy : 0 < ny)
    (run : RunsDrift F.step (iter (grouped hx hy (VN (target q)).step) n) W g dx dy) :
    n ^ 2 * q.log2 ≤ 7 * k * (R * g) ^ 2 := by
  have four : 4 ≤ q.log2 := (Nat.le_log2 (by omega)).mpr hq
  have some : 1 ≤ bits q := by unfold bits; omega
  let ι : Word (2 ^ bits q) → Fin q := fun v => Fin.castLE (fits hq) ((words _).enc v)
  have one : Function.Injective ι := by
    intro u v e
    have same := congrArg Fin.val e
    have e : (words (2 ^ bits q)).enc u = (words (2 ^ bits q)).enc v := Fin.ext same
    rw [← (words (2 ^ bits q)).dec_enc u, e, (words (2 ^ bits q)).dec_enc]
  have sub : ∀ c : Config (Word (2 ^ bits q)), (VN (target q)).step (fun x y => ι (c x y)) =
      fun x y => ι ((VN move).step c x y) := by
    intro c
    funext x y
    have back : ∀ v : Word (2 ^ bits q), ((words (2 ^ bits q)).enc v).val < (words (2 ^ bits q)).m :=
      fun v => ((words _).enc v).isLt
    simp only [VN_step, target, dite_eq_left hq, ι, Fin.val_castLE, back, dite_eq_left, Fin.eta,
      (words (2 ^ bits q)).dec_enc]
  have h := steps hx hy ι one sub radius run
    (Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) some)) a (Nat.le_refl _) hk
  calc
    n ^ 2 * q.log2 ≤ n ^ 2 * (7 * bits q) := Nat.mul_le_mul_left _ (by unfold bits at some ⊢; omega)
    _ = 7 * (n ^ 2 * bits q) := by ac_rfl
    _ ≤ 7 * (k * (R * g) ^ 2) := Nat.mul_le_mul_left _ h
    _ = 7 * k * (R * g) ^ 2 := by ac_rfl

end CA.Layers
