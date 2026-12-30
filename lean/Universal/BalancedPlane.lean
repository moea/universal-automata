import Universal.BalancedMacro
import Universal.BalancedTable
import Universal.Crossing

/-! Tiling the infinite plane by the balanced layout. The simulated
configuration determines the pulses, while each tile's operation depends
only on its position and the target rule. Grouping four parity classes
gives a Street block of side h. Replacing each such cell by a crossing
block then gives a planar simulation. -/

namespace CA.Balanced

variable {q : Nat} (hq : 2 ≤ q) (f : Fin q → Fin q → Fin q → Fin q → Fin q → Fin q)

def envAt (c : Config (Fin q)) (X Y : Int) : Env :=
  envOf hq f (c X Y) (c (X - 1) Y) (c (X + 1) Y) (c X (Y - 1)) (c X (Y + 1))

def side (q : Nat) : Int := 2 * (h q : Int)

theorem geometry_h (q : Nat) : (geometry q).h = (h q : Int) := by
  simp only [geometry, WaveGeometry.h, h]
  omega

theorem geometry_B (q : Nat) : (geometry q).B = side q := by
  rw [WaveGeometry.B, geometry_h, side]

theorem geometry_G (q : Nat) : (geometry q).G = (2 * L q : Nat) := by
  rw [WaveGeometry.G, geometry_h, L]
  omega

def rowOf (q : Nat) (y : Int) : StRow := (classifyRow (geometry q) y).val
def colOf (q : Nat) (x : Int) : StCol := (classifyCol (geometry q) x).val

theorem rowOf_at (q : Nat) (y : Int) : (rowOf q y).At (geometry q) y :=
  (classifyRow (geometry q) y).property

theorem colOf_at (q : Nat) (x : Int) : (colOf q x).At (geometry q) x :=
  (classifyCol (geometry q) x).property

/-- Only the fixed program selects operations. -/
def kindOf : StRow → StCol → Full := kindAt (programOf hq f)

open Classical in
/-- The predicted plane at time t of a round that starts from c. -/
noncomputable def pic (c : Config (Fin q)) (t : Int) : Config (Tile Full) := fun x y =>
  let lx := x % side q
  let ly := y % side q
  let e := envAt hq f c (x / side q) (y / side q)
  ⟨dress lx ly (kindOf hq f (rowOf q ly) (colOf q lx)), decide (hb e (rowOf q ly) lx t), decide (vb e (colOf q lx) ly t)⟩

theorem side_pos (q : Nat) : 0 < side q := by simp only [side, h]; omega

private theorem envAt_ok (c : Config (Fin q)) (x y : Int) : (envAt hq f c x y).Ok :=
  envOf_ok hq f _ _ _ _ _

private theorem coord (q : Nat) (x : Int) :
    0 ≤ x % side q ∧ x % side q < (geometry q).B := by
  rw [geometry_B]
  exact ⟨Int.emod_nonneg x (Int.ne_of_gt (side_pos q)), Int.emod_lt_of_pos x (side_pos q)⟩

/-- A single operation tick, including the four possible boundary crossings. -/
theorem pic_step (c : Config (Fin q)) (t : Int) (t0 : 0 ≤ t) (t1 : t < (2 * L q : Nat)) :
    streetStep Full.out (pic hq f c t) = pic hq f c (t + 1) := by
  classical
  funext x y
  have hs := side_pos q
  have px : x % side q % 2 = x % 2 := Int.emod_emod_of_dvd x ⟨(h q : Nat), rfl⟩
  have py : y % side q % 2 = y % 2 := Int.emod_emod_of_dvd y ⟨(h q : Nat), rfl⟩
  have ok := envAt_ok hq f c
  have eo := ok (x / side q) (y / side q)
  have hB : (envAt hq f c (x / side q) (y / side q)).B = side q := geometry_B q
  have ht : t < (geometry q).G := by rw [geometry_G]; exact t1
  have hr := rowOf_at q (y % side q)
  have hc := colOf_at q (x % side q)
  have hin : (if y % 2 = 0 then (pic hq f c t (x - 1) y).h else (pic hq f c t (x + 1) y).h) =
      decide (hb (envAt hq f c (x / side q) (y / side q)) (rowOf q (y % side q))
        (before (y % side q) (x % side q)) t) := by
    by_cases ev : y % 2 = 0
    · rw [ite_eq_left ev]
      simp only [before, py, ev, ite_true]
      rcases split_pred x (side q) hs with ⟨_, a, b⟩ | ⟨k, a, b⟩
      · simp only [pic, a, b]
      · simp only [pic, a, b, k]
        have := edge_west _ eo _ (ok (x / side q - 1) (y / side q))
          rfl rfl _ _ t hr (by omega) t0 ht
        rw [hB] at this
        exact decide_eq_decide.2 this.symm
    · rw [ite_eq_right ev]
      simp only [before, py, ev, ite_false]
      rcases split_succ x (side q) hs with ⟨_, a, b⟩ | ⟨k, a, b⟩
      · simp only [pic, a, b]
      · simp only [pic, a, b, k]
        have := edge_east _ eo _ (ok (x / side q + 1) (y / side q))
          rfl rfl _ _ t hr (by omega) t0 ht
        rw [hB] at this
        exact decide_eq_decide.2 this.symm
  have vin : (if x % 2 = 0 then (pic hq f c t x (y - 1)).v else (pic hq f c t x (y + 1)).v) =
      decide (vb (envAt hq f c (x / side q) (y / side q)) (colOf q (x % side q))
        (before (x % side q) (y % side q)) t) := by
    by_cases ev : x % 2 = 0
    · rw [ite_eq_left ev]
      simp only [before, px, ev, ite_true]
      rcases split_pred y (side q) hs with ⟨_, a, b⟩ | ⟨k, a, b⟩
      · simp only [pic, a, b]
      · simp only [pic, a, b, k]
        have := edge_north _ eo _ (ok (x / side q) (y / side q - 1))
          rfl rfl _ _ t hc (by omega) t0 ht
        rw [hB] at this
        exact decide_eq_decide.2 this.symm
    · rw [ite_eq_right ev]
      simp only [before, px, ev, ite_false]
      rcases split_succ y (side q) hs with ⟨_, a, b⟩ | ⟨k, a, b⟩
      · simp only [pic, a, b]
      · simp only [pic, a, b, k]
        have := edge_south _ eo _ (ok (x / side q) (y / side q + 1))
          rfl rfl _ _ t hc (by omega) t0 ht
        rw [hB] at this
        exact decide_eq_decide.2 this.symm
  have H := h_step _ eo _ _ _ _ t hr hc (coord q x).1 (coord q x).2 (coord q y).1 (coord q y).2 t0 ht
  have V := v_step _ eo _ _ _ _ t hr hc (coord q x).1 (coord q x).2 (coord q y).1 (coord q y).2 t0 ht
  have par : (x + y) % 2 = (x % side q + y % side q) % 2 := by omega
  show tileOut Full.out ((x + y) % 2 == 0) (dress (x % side q) (y % side q) _) _ _ = _
  rw [hin, vin, par, dress, tileOut_sw, out_dec]
  simp only [pic, dress]
  congr 1
  · exact decide_eq_decide.2 H.symm
  · exact decide_eq_decide.2 V.symm

/-- The tile at local position (lx, ly) of the pattern for state z. -/
def patT (z : Fin q) (lx ly : Int) : Tile Full :=
  let bit := decide ((geometry q).stores z.val lx ly)
  ⟨dress lx ly (kindOf hq f (rowOf q ly) (colOf q lx)), bit, bit⟩

theorem pic_zero (c : Config (Fin q)) (x y : Int) :
    pic hq f c 0 x y = patT hq f (c (x / side q) (y / side q)) (x % side q) (y % side q) := by
  classical
  have ok := envAt_ok hq f c (x / side q) (y / side q)
  have H := h_start _ ok _ _ _ (rowOf_at q (y % side q)) (coord q x).1 (coord q x).2
  have V := v_start _ ok _ _ _ (colOf_at q (x % side q)) (coord q y).1 (coord q y).2
  simp only [pic, patT]
  congr 1
  · exact decide_eq_decide.2 H
  · exact decide_eq_decide.2 V

theorem pic_end (c : Config (Fin q)) (x y : Int) :
    pic hq f c (2 * L q : Nat) x y =
      patT hq f ((VN f).step c (x / side q) (y / side q)) (x % side q) (y % side q) := by
  classical
  have ok := envAt_ok hq f c (x / side q) (y / side q)
  have H := h_end _ ok _ _ _ (rowOf_at q (y % side q)) (coord q x).1 (coord q x).2
  have V := v_end _ ok _ _ _ (colOf_at q (x % side q)) (coord q y).1 (coord q y).2
  rw [VN_step, ← geometry_G]
  simp only [pic, patT]
  congr 1
  · exact decide_eq_decide.2 H
  · exact decide_eq_decide.2 V

theorem pic_run (c : Config (Fin q)) : ∀ (k t : Nat), t + k ≤ 2 * L q →
    iter (Street Full.out).step k (quads (pic hq f c t)) = quads (pic hq f c ((t + k : Nat) : Int)) := by
  intro k
  induction k with
  | zero => intro t _; rfl
  | succ k ih =>
    intro t h
    simp only [iter]
    rw [quads_step, pic_step hq f c t (by omega) (by omega),
      show ((t : Int) + 1) = ((t + 1 : Nat) : Int) by omega, ih (t + 1) (by omega)]
    congr 3; omega

/-- The initial grouped block for a single target state. -/
def waveCode : Fin q → Int → Int → Quad Full := fun z i j a b =>
  patT hq f z (2 * i + (if a then 1 else 0)) (2 * j + (if b then 1 else 0))

theorem waveRealizes : 0 < (h q : Int) ∧ 0 < 2 * L q ∧
    BlockInjective (h q : Nat) (waveCode hq f) ∧
    ∀ c, iter (Street Full.out).step (2 * L q) (enc (h q : Nat) (waveCode hq f) c) =
      enc (h q : Nat) (waveCode hq f) ((VN f).step c) := by
  let φ := waveCode hq f
  have hM : (0 : Int) < (h q : Nat) := by simp only [h]; omega
  have key : ∀ (g : Int → Int → Tile Full) (c : Config (Fin q)),
      (∀ x y, g x y = patT hq f (c (x / side q) (y / side q)) (x % side q) (y % side q)) →
      quads g = enc (h q : Nat) φ c := by
    intro g c h
    funext x y a b
    obtain ⟨a1, a2⟩ := quad_coord _ x hM a
    obtain ⟨b1, b2⟩ := quad_coord _ y hM b
    simp only [quads, h, enc, φ, waveCode, side, a1, a2, b1, b2]
  refine ⟨hM, by simp only [L, h]; omega, ?_, ?_⟩
  · intro s t heq
    -- the state tile of s, in column 4 q - 1 - 2 s and row h + 2 + 2 s, shows its bit along the row
    let i : Int := 2 * q - 1 - s.val
    let j : Int := 2 + 8 * q + 2 * M q + s.val
    have := s.isLt
    have e := heq i j (by omega) (by simp only [h]; omega) (by omega) (by simp only [h]; omega)
    have e := congrArg (fun q : Quad Full => (q true false).h) e
    simp only [waveCode, patT] at e
    have e := decide_eq_decide.1 e
    simp only [Bool.false_eq_true, ite_false, ite_true, WaveGeometry.stores,
      WaveGeometry.xZ, WaveGeometry.yStore, WaveGeometry.h, geometry] at e
    exact Fin.ext (by omega)
  · intro c
    rw [← key (pic hq f c 0) c (pic_zero hq f c), ← key (pic hq f c (2 * L q : Nat)) _ (pic_end hq f c)]
    have := pic_run hq f c (2 * L q) 0 (by omega)
    simpa using this

include hq in
/-- Exact block side and time for the street host with crossings. -/
theorem street_vn_exact :
    Runs (Street Full.out).step (VN f).step (h q : Int) (2 * L q) :=
  ⟨waveCode hq f, waveRealizes hq f⟩

include hq in
/-- Exact block side and time for the planar host. -/
theorem planar_vn_exact :
    Runs (Street Planar.out).step (VN f).step (13 * (h q : Int)) (21 * (2 * L q)) :=
  blocks13_exact.trans (street_vn_exact hq f)

#print axioms street_vn_exact
#print axioms planar_vn_exact

end CA.Balanced
