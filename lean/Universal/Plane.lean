/-
The street automaton with crossings simulates every automaton with n states and the von Neumann neighbourhood: the macrocells of Macro.lean side by side.
The rows of the two tables are numbered by digits in base n: a row of the first table by the states of the cell, its west and its north neighbour,
a row of the second by these three and the states of the east and south neighbours.
-/
import Universal.Macro
import Universal.Blocks
namespace CA

/-- the automaton with local function f; order: own cell, west, east, north, south -/
def VN {S : Type} (f : S → S → S → S → S → S) : Automaton S :=
  ⟨[(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1)], fun w => f (w ⟨0, by decide⟩) (w ⟨1, by decide⟩) (w ⟨2, by decide⟩) (w ⟨3, by decide⟩) (w ⟨4, by decide⟩)⟩

theorem VN_step {S : Type} (f : S → S → S → S → S → S) (c : Config S) (x y : Int) :
    (VN f).step c x y = f (c x y) (c (x - 1) y) (c (x + 1) y) (c x (y - 1)) (c x (y + 1)) := by
  show f (c (x + 0) (y + 0)) (c (x + -1) (y + 0)) (c (x + 1) (y + 0)) (c (x + 0) (y + -1)) (c (x + 0) (y + 1)) = _
  simp only [Int.add_zero, Int.sub_eq_add_neg]

section
variable {n : Nat} (hn : 0 < n) (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n)

/-- a table row r stands for the states given by its digits in base n -/
def dg (n : Nat) (hn : 0 < n) : Nat → Nat → Fin n
  | 0, r => ⟨r % n, Nat.mod_lt _ hn⟩
  | k + 1, r => dg n hn k (r / n)

def code (a b c d e : Fin n) : Nat := a.val + n * (b.val + n * (c.val + n * (d.val + n * e.val)))

theorem dig_succ (a : Fin n) (m : Nat) : (a.val + n * m) % n = a.val ∧ (a.val + n * m) / n = m := by
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
  · rw [Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt), Nat.div_eq_of_lt a.isLt, Nat.zero_add]

def code3 (a b c : Fin n) : Nat := a.val + n * (b.val + n * c.val)

theorem dg_code3 (a b c : Fin n) : dg n hn 0 (code3 a b c) = a ∧ dg n hn 1 (code3 a b c) = b ∧ dg n hn 2 (code3 a b c) = c := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Fin.ext <;> simp only [dg, code3, (dig_succ _ _).1, (dig_succ _ _).2, Nat.mod_eq_of_lt c.isLt]

theorem dg_code (a b c d e : Fin n) :
    dg n hn 0 (code a b c d e) = a ∧ dg n hn 1 (code a b c d e) = b ∧ dg n hn 2 (code a b c d e) = c ∧ dg n hn 3 (code a b c d e) = d ∧ dg n hn 4 (code a b c d e) = e := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply Fin.ext <;> simp only [dg, code, (dig_succ _ _).1, (dig_succ _ _).2, Nat.mod_eq_of_lt e.isLt]

theorem code_step (a : Fin n) (m k : Nat) (h : m < k) : a.val + n * m < n * k := by
  have := Nat.mul_le_mul_left n (show m + 1 ≤ k from h)
  rw [Nat.mul_add, Nat.mul_one] at this
  have := a.isLt; omega

theorem code3_lt (a b c : Fin n) : code3 a b c < n * (n * n) := code_step a _ _ (code_step b _ _ c.isLt)

theorem code_lt (a b c d e : Fin n) : code a b c d e < n * (n * (n * (n * n))) :=
  code_step a _ _ (code_step b _ _ (code_step c _ _ (code_step d _ _ e.isLt)))

theorem code3_dg (r : Nat) (h : r < n * (n * n)) : r = code3 (dg n hn 0 r) (dg n hn 1 r) (dg n hn 2 r) := by
  have a := Nat.mod_add_div r n
  have b := Nat.mod_add_div (r / n) n
  have e : r / n / n % n = r / n / n := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul h))
  show r = r % n + n * (r / n % n + n * (r / n / n % n))
  rw [e, b, a]

theorem code_dg (r : Nat) (h : r < n * (n * (n * (n * n)))) : r = code (dg n hn 0 r) (dg n hn 1 r) (dg n hn 2 r) (dg n hn 3 r) (dg n hn 4 r) := by
  have a := Nat.mod_add_div r n
  have b := Nat.mod_add_div (r / n) n
  have c := Nat.mod_add_div (r / n / n) n
  have d := Nat.mod_add_div (r / n / n / n) n
  have e : r / n / n / n / n % n = r / n / n / n / n := by
    apply Nat.mod_eq_of_lt
    have h1 := Nat.div_lt_of_lt_mul h
    have h2 := Nat.div_lt_of_lt_mul h1
    have h3 := Nat.div_lt_of_lt_mul h2
    exact Nat.div_lt_of_lt_mul h3
  show r = r % n + n * (r / n % n + n * (r / n / n % n + n * (r / n / n / n % n + n * (r / n / n / n / n % n))))
  rw [e, d, c, b, a]

/-- The tables and the states around a cell. A row of the first table has the digits own, west, north; a row of the second has the digits own, west, north, east, south. -/
def envOf (o w e u d : Fin n) : Env where
  n := n
  A := (n * (n * n) : Nat)
  N := (n * (n * (n * (n * n))) : Nat)
  aO r := (dg n hn 0 r.toNat).val
  aW r := (dg n hn 1 r.toNat).val
  aN r := (dg n hn 2 r.toNat).val
  bR q := (code3 (dg n hn 0 q.toNat) (dg n hn 1 q.toNat) (dg n hn 2 q.toNat) : Nat)
  bE q := (dg n hn 3 q.toNat).val
  bS q := (dg n hn 4 q.toNat).val
  F q := (f (dg n hn 0 q.toNat) (dg n hn 1 q.toNat) (dg n hn 3 q.toNat) (dg n hn 2 q.toNat) (dg n hn 4 q.toNat)).val
  zO := o.val
  zW := w.val
  zE := e.val
  zN := u.val
  zS := d.val
  z' := (f o w e u d).val
  rhoA := (code3 o w u : Nat)
  rhoB := (code o w u e d : Nat)

theorem envOf_ok (o w e u d : Fin n) : (envOf hn f o w e u d).Ok where
  digA r _ _ := by simp only [envOf]; omega
  digB q _ _ := by have := code3_lt (dg n hn 0 q.toNat) (dg n hn 1 q.toNat) (dg n hn 2 q.toNat); simp only [envOf]; omega
  rhoA0 := by simp only [envOf]; omega
  rhoA1 := by have := code3_lt o w u; simp only [envOf]; omega
  rhoB0 := by simp only [envOf]; omega
  rhoB1 := by have := code_lt o w u e d; simp only [envOf]; omega
  fitsA := by
    obtain ⟨a, b, c⟩ := dg_code3 hn o w u
    simp only [envOf, Int.toNat_natCast, a, b, c, and_self]
  onlyA r h0 h1 a b c := by
    simp only [envOf] at *
    have k := code3_dg hn r.toNat (by omega)
    have t : ∀ {i j : Fin n}, ((i.val : Nat) : Int) = (j.val : Nat) → i = j := fun h => Fin.ext (by omega)
    rw [t a, t b, t c] at k
    omega
  fitsB := by
    obtain ⟨a, b, c, d', e'⟩ := dg_code hn o w u e d
    simp only [envOf, Int.toNat_natCast, a, b, c, d', e', and_self]
  onlyB q h0 h1 a b c := by
    simp only [envOf] at *
    have t : ∀ {i j : Fin n}, ((i.val : Nat) : Int) = (j.val : Nat) → i = j := fun h => Fin.ext (by omega)
    have a' : code3 (dg n hn 0 q.toNat) (dg n hn 1 q.toNat) (dg n hn 2 q.toNat) = code3 o w u := by omega
    obtain ⟨p0, p1, p2⟩ := dg_code3 hn (dg n hn 0 q.toNat) (dg n hn 1 q.toNat) (dg n hn 2 q.toNat)
    obtain ⟨q0, q1, q2⟩ := dg_code3 hn o w u
    rw [a'] at p0 p1 p2
    have k := code_dg hn q.toNat (by omega)
    rw [← p0, ← p1, ← p2, q0, q1, q2, t b, t c] at k
    omega
  big := by
    have := Nat.le_mul_of_pos_right n (Nat.mul_pos hn (Nat.mul_pos hn (Nat.mul_pos hn hn)))
    simp only [envOf]; omega

def envAt (c : Config (Fin n)) (X Y : Int) : Env := envOf hn f (c X Y) (c (X - 1) Y) (c (X + 1) Y) (c X (Y - 1)) (c X (Y + 1))

/-- half the side of a macrocell -/
def half (n : Nat) : Nat := 2 + 8 * n + 2 * (n * (n * n)) + 2 * (n * (n * (n * (n * n))))
def side (n : Nat) : Int := 2 * (half n : Nat)
def period (n : Nat) : Nat := 8 + 32 * n + 8 * (n * (n * n)) + 8 * (n * (n * (n * (n * n))))

theorem envAt_B (c : Config (Fin n)) (X Y : Int) : (envAt hn f c X Y).B = side n := by simp only [envAt, envOf, Env.B, side, half]; omega
theorem envAt_G (c : Config (Fin n)) (X Y : Int) : (envAt hn f c X Y).G = (period n : Nat) := by simp only [envAt, envOf, Env.G, period]; omega
theorem envOf_h (o w e u d : Fin n) : (envOf hn f o w e u d).h = (half n : Nat) := by simp only [envOf, Env.h, half]; omega

theorem rows_exist (n : Nat) (hn : 0 < n) (y : Int) : ∃ r : StRow, r.At (envOf hn (fun a _ _ _ _ => a) ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩) y :=
  row_total _ y
theorem cols_exist (n : Nat) (hn : 0 < n) (x : Int) : ∃ r : StCol, r.At (envOf hn (fun a _ _ _ _ => a) ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩) x :=
  col_total _ x

noncomputable def rowOf (y : Int) : StRow := (rows_exist n hn y).choose
noncomputable def colOf (x : Int) : StCol := (cols_exist n hn x).choose

theorem rowOf_at (o w e u d : Fin n) (y : Int) : (rowOf hn y).At (envOf hn f o w e u d) y := by
  have h := (rows_exist n hn y).choose_spec
  show StRow.At _ (rows_exist n hn y).choose y
  revert h; generalize (rows_exist n hn y).choose = r
  cases r <;> exact id
theorem colOf_at (o w e u d : Fin n) (x : Int) : (colOf hn x).At (envOf hn f o w e u d) x := by
  have h := (cols_exist n hn x).choose_spec
  show StCol.At _ (cols_exist n hn x).choose x
  revert h; generalize (cols_exist n hn x).choose = r
  cases r <;> exact id

/-- the kind of a tile does not depend on the states -/
def kindOf (r : StRow) (c : StCol) : Full := kindAt (envOf hn f ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩) r c
theorem kindOf_eq (o w e u d : Fin n) (r : StRow) (c : StCol) : kindAt (envOf hn f o w e u d) r c = kindOf hn f r c := by
  cases r <;> cases c <;> rfl

def dress (lx ly : Int) (k : Full) : Full := if (lx + ly) % 2 == 0 then k else k.sw

open Classical in
/-- the plane at time t of a round that starts from c -/
noncomputable def pic (c : Config (Fin n)) (t : Int) : Config (Tile Full) := fun x y =>
  let lx := x % side n
  let ly := y % side n
  let e := envAt hn f c (x / side n) (y / side n)
  ⟨dress lx ly (kindOf hn f (rowOf hn ly) (colOf hn lx)), decide (hb e (rowOf hn ly) lx t), decide (vb e (colOf hn lx) ly t)⟩

theorem side_pos (n : Nat) : 0 < side n := by simp only [side, half]; omega

theorem out_dec (k : Full) (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (outH k P Q)] [Decidable (outV k P Q)] :
    Full.out k (decide P) (decide Q) = (decide (outH k P Q), decide (outV k P Q)) := by
  refine Prod.ext (Bool.eq_iff_iff.2 ?_) (Bool.eq_iff_iff.2 ?_) <;> simp only [decide_eq_true_iff] <;> cases k <;> simp [Full.out, outH, outV]

theorem pic_step (c : Config (Fin n)) (t : Int) (t0 : 0 ≤ t) (t1 : t < (period n : Nat)) :
    streetStep Full.out (pic hn f c t) = pic hn f c (t + 1) := by
  classical
  funext x y
  have hs := side_pos n
  have hx0 := Int.emod_nonneg x (Int.ne_of_gt hs)
  have hx1 := Int.emod_lt_of_pos x hs
  have hy0 := Int.emod_nonneg y (Int.ne_of_gt hs)
  have hy1 := Int.emod_lt_of_pos y hs
  have px : x % side n % 2 = x % 2 := Int.emod_emod_of_dvd x ⟨(half n : Nat), rfl⟩
  have py : y % side n % 2 = y % 2 := Int.emod_emod_of_dvd y ⟨(half n : Nat), rfl⟩
  have ok : ∀ X Y, (envAt hn f c X Y).Ok := fun X Y => envOf_ok hn f _ _ _ _ _
  have hB : ∀ X Y, (envAt hn f c X Y).B = side n := envAt_B hn f c
  have hG : ∀ X Y, (envAt hn f c X Y).G = (period n : Nat) := envAt_G hn f c
  have rA : ∀ X Y ly, (rowOf hn ly).At (envAt hn f c X Y) ly := fun X Y ly => rowOf_at hn f _ _ _ _ _ ly
  have cA : ∀ X Y lx, (colOf hn lx).At (envAt hn f c X Y) lx := fun X Y lx => colOf_at hn f _ _ _ _ _ lx
  have hin : (if y % 2 = 0 then (pic hn f c t (x - 1) y).h else (pic hn f c t (x + 1) y).h) =
      decide (hb (envAt hn f c (x / side n) (y / side n)) (rowOf hn (y % side n)) (before (y % side n) (x % side n)) t) := by
    by_cases ev : y % 2 = 0
    · rw [ite_eq_left ev]
      simp only [before, py, ev, ite_true]
      rcases split_pred x (side n) hs with ⟨_, a, b⟩ | ⟨k, a, b⟩
      · simp only [pic, a, b]
      · simp only [pic, a, b, k]
        have := edge_west _ (ok (x / side n) (y / side n)) _ (ok (x / side n - 1) (y / side n)) rfl rfl rfl rfl _ _ t (rA _ _ (y % side n)) (by omega) t0 (by rw [hG]; exact t1)
        rw [hB] at this
        exact decide_eq_decide.2 this.symm
    · rw [ite_eq_right ev]
      simp only [before, py, ev, ite_false]
      rcases split_succ x (side n) hs with ⟨_, a, b⟩ | ⟨k, a, b⟩
      · simp only [pic, a, b]
      · simp only [pic, a, b, k]
        have := edge_east _ (ok (x / side n) (y / side n)) _ (ok (x / side n + 1) (y / side n)) rfl rfl rfl rfl _ _ t (rA _ _ (y % side n)) (by omega) t0 (by rw [hG]; exact t1)
        rw [hB] at this
        exact decide_eq_decide.2 this.symm
  have vin : (if x % 2 = 0 then (pic hn f c t x (y - 1)).v else (pic hn f c t x (y + 1)).v) =
      decide (vb (envAt hn f c (x / side n) (y / side n)) (colOf hn (x % side n)) (before (x % side n) (y % side n)) t) := by
    by_cases ev : x % 2 = 0
    · rw [ite_eq_left ev]
      simp only [before, px, ev, ite_true]
      rcases split_pred y (side n) hs with ⟨_, a, b⟩ | ⟨k, a, b⟩
      · simp only [pic, a, b]
      · simp only [pic, a, b, k]
        have := edge_north _ (ok (x / side n) (y / side n)) _ (ok (x / side n) (y / side n - 1)) rfl rfl rfl rfl _ _ t (cA _ _ (x % side n)) (by omega) t0 (by rw [hG]; exact t1)
        rw [hB] at this
        exact decide_eq_decide.2 this.symm
    · rw [ite_eq_right ev]
      simp only [before, px, ev, ite_false]
      rcases split_succ y (side n) hs with ⟨_, a, b⟩ | ⟨k, a, b⟩
      · simp only [pic, a, b]
      · simp only [pic, a, b, k]
        have := edge_south _ (ok (x / side n) (y / side n)) _ (ok (x / side n) (y / side n + 1)) rfl rfl rfl rfl _ _ t (cA _ _ (x % side n)) (by omega) t0 (by rw [hG]; exact t1)
        rw [hB] at this
        exact decide_eq_decide.2 this.symm
  have eo := ok (x / side n) (y / side n)
  have H := h_step _ eo _ _ _ _ t (rA _ _ (y % side n)) (cA _ _ (x % side n)) hx0 (by rw [hB]; exact hx1) hy0 (by rw [hB]; exact hy1) t0 (by rw [hG]; exact t1)
  have V := v_step _ eo _ _ _ _ t (rA _ _ (y % side n)) (cA _ _ (x % side n)) hx0 (by rw [hB]; exact hx1) hy0 (by rw [hB]; exact hy1) t0 (by rw [hG]; exact t1)
  have K : kindAt (envAt hn f c (x / side n) (y / side n)) (rowOf hn (y % side n)) (colOf hn (x % side n)) = kindOf hn f (rowOf hn (y % side n)) (colOf hn (x % side n)) := kindOf_eq hn f _ _ _ _ _ _ _
  have par : (x + y) % 2 = (x % side n + y % side n) % 2 := by omega
  show tileOut Full.out ((x + y) % 2 == 0) (dress (x % side n) (y % side n) _) _ _ = _
  rw [hin, vin, par, dress, tileOut_sw, out_dec]
  simp only [pic, dress]
  rw [K] at H V
  congr 1
  · exact decide_eq_decide.2 H.symm
  · exact decide_eq_decide.2 V.symm

open Classical in
/-- the tile at local place (lx, ly) of the pattern for state z -/
noncomputable def patT (z : Fin n) (lx ly : Int) : Tile Full :=
  ⟨dress lx ly (kindOf hn f (rowOf hn ly) (colOf hn lx)), decide (startH n z.val (rowOf hn ly) lx), decide (startV (half n : Nat) z.val (colOf hn lx) ly)⟩

theorem pic_zero (c : Config (Fin n)) (x y : Int) : pic hn f c 0 x y = patT hn f (c (x / side n) (y / side n)) (x % side n) (y % side n) := by
  classical
  have hs := side_pos n
  have ok := envOf_ok hn f (c (x / side n) (y / side n)) (c (x / side n - 1) (y / side n)) (c (x / side n + 1) (y / side n)) (c (x / side n) (y / side n - 1)) (c (x / side n) (y / side n + 1))
  have hB := envAt_B hn f c (x / side n) (y / side n)
  have H := h_start _ ok _ _ _ (rowOf_at hn f _ _ _ _ _ (y % side n)) (Int.emod_nonneg x (Int.ne_of_gt hs)) (Int.lt_of_lt_of_le (Int.emod_lt_of_pos x hs) (Int.le_of_eq hB.symm))
  have V := v_start _ ok _ _ _ (colOf_at hn f _ _ _ _ _ (x % side n)) (Int.emod_nonneg y (Int.ne_of_gt hs)) (Int.lt_of_lt_of_le (Int.emod_lt_of_pos y hs) (Int.le_of_eq hB.symm))
  rw [envOf_h] at V
  simp only [pic, patT]
  congr 1
  · exact decide_eq_decide.2 H
  · exact decide_eq_decide.2 V

theorem pic_end (c : Config (Fin n)) (x y : Int) : pic hn f c (period n : Nat) x y = patT hn f ((VN f).step c (x / side n) (y / side n)) (x % side n) (y % side n) := by
  classical
  have hs := side_pos n
  have ok := envOf_ok hn f (c (x / side n) (y / side n)) (c (x / side n - 1) (y / side n)) (c (x / side n + 1) (y / side n)) (c (x / side n) (y / side n - 1)) (c (x / side n) (y / side n + 1))
  have hB := envAt_B hn f c (x / side n) (y / side n)
  have hG := envAt_G hn f c (x / side n) (y / side n)
  have H := h_end _ ok _ _ _ (rowOf_at hn f _ _ _ _ _ (y % side n)) (Int.emod_nonneg x (Int.ne_of_gt hs)) (Int.lt_of_lt_of_le (Int.emod_lt_of_pos x hs) (Int.le_of_eq hB.symm))
  have V := v_end _ ok _ _ _ (colOf_at hn f _ _ _ _ _ (x % side n)) (Int.emod_nonneg y (Int.ne_of_gt hs)) (Int.lt_of_lt_of_le (Int.emod_lt_of_pos y hs) (Int.le_of_eq hB.symm))
  rw [envOf_h] at V
  rw [VN_step]
  simp only [pic, patT]
  rw [← hG]
  congr 1
  · exact decide_eq_decide.2 H
  · exact decide_eq_decide.2 V

theorem pic_run (c : Config (Fin n)) : ∀ (k t : Nat), t + k ≤ period n → iter (Street Full.out).step k (quads (pic hn f c t)) = quads (pic hn f c ((t + k : Nat) : Int)) := by
  intro k
  induction k with
  | zero => intro t _; rfl
  | succ k ih =>
    intro t h
    simp only [iter]
    rw [quads_step, pic_step hn f c t (by omega) (by omega), show ((t : Int) + 1) = ((t + 1 : Nat) : Int) by omega, ih (t + 1) (by omega)]
    congr 3; omega

theorem two_div (M x : Int) (hM : 0 < M) (a : Int) (h0 : 0 ≤ a) (h1 : a < 2) : (2 * x + a) / (2 * M) = x / M ∧ (2 * x + a) % (2 * M) = 2 * (x % M) + a := by
  have h2 := Int.emod_nonneg x (Int.ne_of_gt hM)
  have h3 := Int.emod_lt_of_pos x hM
  have h4 := Int.emod_add_mul_ediv x M
  refine (Int.ediv_emod_unique (by omega)).2 ⟨?_, by omega, by omega⟩
  have : 2 * M * (x / M) = 2 * (M * (x / M)) := Int.mul_assoc _ _ _
  omega

include hn in
theorem street_vn_exact : Runs (Street Full.out).step (VN f).step (half n : Nat) (period n) := by
  let φ : Fin n → Int → Int → Quad Full := fun z i j a b => patT hn f z (2 * i + (if a then 1 else 0)) (2 * j + (if b then 1 else 0))
  have hM : (0 : Int) < (half n : Nat) := by simp only [half]; omega
  have key : ∀ (g : Int → Int → Tile Full) (c : Config (Fin n)), (∀ x y, g x y = patT hn f (c (x / side n) (y / side n)) (x % side n) (y % side n)) → quads g = enc (half n : Nat) φ c := by
    intro g c h
    funext x y a b
    have A : (0 : Int) ≤ (if a then 1 else 0) ∧ (if a then (1 : Int) else 0) < 2 := by cases a <;> simp
    have B : (0 : Int) ≤ (if b then 1 else 0) ∧ (if b then (1 : Int) else 0) < 2 := by cases b <;> simp
    obtain ⟨a1, a2⟩ := two_div _ x hM _ A.1 A.2
    obtain ⟨b1, b2⟩ := two_div _ y hM _ B.1 B.2
    simp only [quads, h, enc, φ, side, a1, a2, b1, b2]
  refine ⟨φ, hM, by simp only [period]; omega, ?_, ?_⟩
  · intro s t h
    -- the state tile of s, in column 4 n - 1 - 2 s and row h + 2 + 2 s, shows its bit along the row
    obtain ⟨i, hi⟩ : ∃ i : Int, i = 2 * n - 1 - s.val := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j : Int, j = 2 + 4 * n + (n * (n * n) : Nat) + (n * (n * (n * (n * n))) : Nat) + s.val := ⟨_, rfl⟩
    have := s.isLt; have := t.isLt
    have e := h i j (by omega) (by simp only [half]; omega) (by omega) (by simp only [half]; omega)
    have e := congrArg (fun q : Quad Full => (q true false).h) e
    simp only [φ, patT] at e
    have e := decide_eq_decide.1 e
    simp only [Bool.false_eq_true, ite_false, eq_self, ite_true] at e
    have r := rowOf_at hn f s s s s s (2 * j + 0)
    revert e; revert r
    generalize rowOf hn (2 * j + 0) = w
    intro r e
    cases w with
    | st z =>
      simp only [StRow.At, envOf, Env.h] at r
      simp only [startH] at e
      exact Fin.ext (by omega)
    | _ => exfalso; simp only [StRow.At, envOf, Env.h, Env.B] at r; omega
  · intro c
    rw [← key (pic hn f c 0) c (pic_zero hn f c), ← key (pic hn f c (period n : Nat)) _ (pic_end hn f c)]
    have := pic_run hn f c (period n) 0 (by omega)
    simpa using this

include hn in
theorem street_simulates_vn : Simulates (Street Full.out) (VN f) :=
  (street_vn_exact hn f).sim

end
#print axioms street_simulates_vn
end CA
