import Universal.SmallStreet
import Universal.Tiles

/-! Time-dependent seam histories for a square implementation of the full
street alphabet. The seam may vary even in the absence of a signal.
Assembly follows the overlap argument of Universal.Tiles. -/

namespace CA.BlinkTiles

structure Film where
  V : Bool → Bool → Bool → Nat → Nat
  U : Bool → Bool → Bool → Nat → Nat

def seams (F : Film) (ox oy : Bool) (p : Tile Planar) (a b : Bool) : Seams :=
  ⟨F.V ox oy (if oy then p.h else a),
   F.V (!ox) oy (if oy then a else p.h),
   F.U ox oy (if ox then p.v else b),
   F.U ox (!oy) (if ox then b else p.v)⟩

def run (T : TileSet) (F : Film) (r : Rule) (k : Planar) (ox oy h v a b : Bool) : Bool :=
  T.box.check r (seams F ox oy ⟨k, h, v⟩ a b)
    (T.pic ox oy (tileOut Planar.out (ox == oy) k a b)) T.G 0
    (T.pic ox oy ⟨k, h, v⟩ &&& T.box.inner ||| T.box.frame (seams F ox oy ⟨k, h, v⟩ a b) 0)

def boundary (F : Film) (c : Config (Tile Planar)) : Int → Int → Seams := fun i j => seams F (odd' i) (odd' j) (c i j) (inR c i j) (inC c i j)

/-- A shared edge uses one film, independently of which tile requests it. -/
theorem sharedSeams (F : Film) (c : Config (Tile Planar)) (i j : Int) :
    (boundary F c i j).right = (boundary F c (i + 1) j).left ∧
    (boundary F c i j).down = (boundary F c i (j + 1)).up := by
  constructor
  · funext t
    simp only [boundary, seams, odd_succ, inR, show i + 1 - 1 = i by omega]
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with a | a <;> simp [odd', a]
  · funext t
    simp only [boundary, seams, odd_succ, inC, show j + 1 - 1 = j by omega]
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with a | a <;> simp [odd', a]

/-- Assemble local runs using seam agreement and exact reset of the interiors. -/
theorem assembly_of_runs (T : TileSet) (F : Film) (r : Rule) (hW : 0 < T.W) (c : Config (Tile Planar))
    (runs : ∀ i j, run T F r (c i j).kind (odd' i) (odd' j)
      (c i j).h (c i j).v (inR c i j) (inC c i j) = true) :
    iter r.ca.step T.G (T.layout c) = T.layout (streetStep Planar.out c) := by
  have hb : T.box.ok = true := Shape.box_ok T.W T.W hW hW
  have bW : T.box.W = T.W := rfl
  have bH : T.box.H = T.W := rfl
  let Q := boundary F c
  let st : Int → Int → Nat → Nat := fun i j => T.box.state r (Q i j) (T.pic (odd' i) (odd' j) (c i j) &&& T.box.inner ||| T.box.frame (Q i j) 0)
  let ev : Int → Int → Nat → Int → Int → Bool := fun i j t x y => T.box.cell (st i j t) x y
  have par : ∀ i j : Int, (odd' i == odd' j) = ((i + j) % 2 == 0) := by
    intro i j
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with a | a <;> rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with b | b <;> simp [odd', a, b] <;> omega
  have good : ∀ i j, (∀ t, t ≤ T.G → T.box.seamsOk (Q i j) t (st i j t) = true) ∧ st i j T.G &&& T.box.inner = T.pic (odd' i) (odd' j) (streetStep Planar.out c i j) := by
    intro i j
    have := T.box.check_sound r (Q i j) _ _ T.G 0 (runs i j)
    rw [par] at this
    have fin := this.2
    rw [Nat.zero_add] at fin
    exact ⟨fun t ht => this.1 t (by omega) (by omega), fin⟩
  have seamV := fun i j => (sharedSeams F c i j).1
  have seamU := fun i j => (sharedSeams F c i j).2
  have vert : ∀ i j t (x y : Nat), t ≤ T.G → x < 2 → y < T.W → cellAt T.box.w (st i j t) (x + T.W) (y + 1) = cellAt T.box.w (st (i + 1) j t) x (y + 1) := by
    intro i j t x y ht hx hy
    have h1 := (good i j).1 t ht
    have h2 := (good (i + 1) j).1 t ht
    simp only [Shape.seamsOk, Bool.and_eq_true, beq_iff_eq] at h1 h2
    have e := h1.1.1.2.trans ((congrFun (seamV i j) t).trans h2.1.1.1.symm)
    have := congrArg (fun s => s.testBit ((y + 1) * T.box.w + x)) e
    simp only [Nat.testBit_and, T.box.ok_v hb x y hx hy, Bool.and_true, Nat.testBit_shiftRight, bW] at this
    unfold cellAt; rw [← this]; congr 1; omega
  have horiz : ∀ i j t (x y : Nat), t ≤ T.G → x < T.W → y < 2 → cellAt T.box.w (st i j t) (x + 1) (y + T.W) = cellAt T.box.w (st i (j + 1) t) (x + 1) y := by
    intro i j t x y ht hx hy
    have h1 := (good i j).1 t ht
    have h2 := (good i (j + 1)).1 t ht
    simp only [Shape.seamsOk, Bool.and_eq_true, beq_iff_eq] at h1 h2
    have e := h1.2.trans ((congrFun (seamU i j) t).trans h2.1.2.symm)
    have := congrArg (fun s => s.testBit (y * T.box.w + (x + 1))) e
    simp only [Nat.testBit_and, T.box.ok_u hb x y hy hx, Bool.and_true, Nat.testBit_shiftRight, bH] at this
    unfold cellAt; rw [← this]; congr 1; rw [Nat.add_mul]; omega
  have tiling : Tiling r T.W T.W T.G ev := by
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j t x y _ hx hx' hy hy'
      exact T.box.cell_next hb r _ t _ x y hx hx' hy hy'
    · intro i j t y ht hy hy'
      obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hy
      have := vert i j t 1 y (by omega) (by omega) (by omega)
      simp only [ev, Shape.cell]
      rw [show ((T.W : Int) + 1).toNat = 1 + T.W by omega, show ((y : Int) + 1).toNat = y + 1 by omega, show ((0 : Int) + 1).toNat = 1 by rfl]; exact this
    · intro i j t y ht hy hy'
      obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hy
      have := vert (i - 1) j t 0 y (by omega) (by omega) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      simp only [ev, Shape.cell]
      rw [show ((T.W : Int) - 1 + 1).toNat = 0 + T.W by omega, show ((y : Int) + 1).toNat = y + 1 by omega, show ((-1 : Int) + 1).toNat = 0 by rfl]; exact this.symm
    · intro i j t x ht hx hx'
      obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      have := horiz i j t x 1 (by omega) (by omega) (by omega)
      simp only [ev, Shape.cell]
      rw [show ((T.W : Int) + 1).toNat = 1 + T.W by omega, show ((x : Int) + 1).toNat = x + 1 by omega, show ((0 : Int) + 1).toNat = 1 by rfl]; exact this
    · intro i j t x ht hx hx'
      obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      have := horiz i (j - 1) t x 0 (by omega) (by omega) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      simp only [ev, Shape.cell]
      rw [show ((T.W : Int) - 1 + 1).toNat = 0 + T.W by omega, show ((x : Int) + 1).toNat = x + 1 by omega, show ((-1 : Int) + 1).toNat = 0 by rfl]; exact this.symm
  have begins : whole T.W T.W ev 0 = T.layout c := by
    funext x y
    have x0 := Int.emod_nonneg x (b := T.W) (by omega); have x1 := Int.emod_lt_of_pos x (b := T.W) (by omega)
    have y0 := Int.emod_nonneg y (b := T.W) (by omega); have y1 := Int.emod_lt_of_pos y (b := T.W) (by omega)
    simp only [whole, ev, TileSet.layout]
    generalize x % (T.W : Int) = a at *; generalize y % (T.W : Int) = d at *
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le x0; obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le y0
    have h1 := T.box.ok_inner hb a d (by omega) (by omega)
    have h2 := T.box.frame_inner hb (Q (x / T.W) (y / T.W)) 0 a d (by omega) (by omega)
    simp only [Shape.cell, st, Shape.state, cellAt, show ((a : Int) + 1).toNat = a + 1 by omega, show ((d : Int) + 1).toNat = d + 1 by omega,
      Nat.testBit_or, Nat.testBit_and, h1, h2, Bool.and_true, Bool.or_false]
  have ends : whole T.W T.W ev T.G = T.layout (streetStep Planar.out c) := by
    funext x y
    have x0 := Int.emod_nonneg x (b := T.W) (by omega); have x1 := Int.emod_lt_of_pos x (b := T.W) (by omega)
    have y0 := Int.emod_nonneg y (b := T.W) (by omega); have y1 := Int.emod_lt_of_pos y (b := T.W) (by omega)
    simp only [whole, ev, TileSet.layout]
    generalize x % (T.W : Int) = a at *; generalize y % (T.W : Int) = d at *
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le x0; obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le y0
    have h1 := T.box.ok_inner hb a d (by omega) (by omega)
    rw [← (good (x / T.W) (y / T.W)).2]
    simp only [Shape.cell, cellAt, show ((a : Int) + 1).toNat = a + 1 by omega, show ((d : Int) + 1).toNat = d + 1 by omega, Nat.testBit_and, h1, Bool.and_true]
  rw [← begins, tiling.whole_eq T.G (Nat.le_refl _), ends]

/-- A marked bit must lie strictly inside the tile. -/
def marked (T : TileSet) (ox oy : Bool) (p : Tile Planar) (i : Nat) (value : Bool) : Bool :=
  let m := T.mark ox oy i
  decide (m.1 < T.W ∧ m.2 < T.W ∧
    cellAt T.box.w (T.pic ox oy p) (m.1 + 1) (m.2 + 1) = value)

/-- Read both signal bits directly. The last cell is live exactly for a gate. -/
def scans (T : TileSet) (k : Planar) (ox oy h v : Bool) : Bool :=
  let p : Tile Planar := ⟨k, h, v⟩
  marked T ox oy p 0 h && marked T ox oy p 1 v &&
    marked T ox oy p 2 (decide (k = .gate))

theorem distinguishes (T : TileSet)
    (reads : ∀ k ox oy h v, scans T k ox oy h v = true) :
    T.Distinguishes (fun _ _ t => t) := by
  intro ox oy s t same
  have eq : ∀ i a b, marked T ox oy s i a = true → marked T ox oy t i b = true → a = b := by
    intro i a b ha hb
    simp only [marked, decide_eq_true_eq] at ha hb
    exact ha.2.2.symm.trans ((same _ _ ha.1 ha.2.1).trans hb.2.2)
  obtain ⟨k, h, v⟩ := s
  obtain ⟨l, u, w⟩ := t
  have hs := reads k ox oy h v
  have ht := reads l ox oy u w
  simp only [scans, Bool.and_eq_true] at hs ht
  have eh := eq 0 _ _ hs.1.1 ht.1.1
  have ev := eq 1 _ _ hs.1.2 ht.1.2
  have ek := eq 2 _ _ hs.2 ht.2
  subst u w
  cases k <;> cases l <;> first | rfl | contradiction

#print axioms distinguishes

/-- Injectivity may be witnessed by any interior pixels. -/
theorem runs_U (T : TileSet) (F : Film) (r : Rule) (hW : 0 < T.W) (hG : 0 < T.G)
    (runs : ∀ k ox oy h v a b, run T F r k ox oy h v a b = true)
    (pictures : T.Distinguishes (fun _ _ t => t)) :
    Runs r.ca.step (Street Planar.out).step (2 * T.W) T.G := by
  refine ⟨T.quadPicture, by omega, hG, T.quadInjective hW pictures, ?_⟩
  intro q
  have h := assembly_of_runs T F r hW (unquads q) (fun _ _ => runs _ _ _ _ _ _ _)
  rw [T.layout_quads hW, T.layout_quads hW, ← quads_step, quads_unquads] at h
  exact h

theorem simulates (T : TileSet) (F : Film) (r : Rule) (hW : 0 < T.W) (hG : 0 < T.G)
    (runs : ∀ k ox oy h v a b, run T F r k ox oy h v a b = true)
    (pictures : T.Distinguishes (fun _ _ t => t)) :
    Simulates r.ca (Street Planar.out) :=
  (runs_U T F r hW hG runs pictures).sim

#print axioms simulates
end CA.BlinkTiles
