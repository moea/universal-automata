/-
From patterns of cells to the street automaton U: every tile becomes a W x W square of cells, every step G steps of the rule.
A square is run alone, with its four seams given in advance. With positive side and delay and injective pictures, 128 runs suffice for U.
Any prescribed history can be used, including on a changing background.
SmallStreet and Checker reuse this argument for 64 and 40 starts.
-/
import Universal.Blocks
import Universal.Street
namespace CA

/-- is the column (row) odd? -/
def odd' (x : Int) : Bool := x % 2 == 1

structure TileSet where
  W : Nat
  G : Nat
  /-- the picture of a tile at rest, for the parities of its column and row; bit (y + 1) * (W + 2) + (x + 1) is the cell in column x, row y -/
  rest : Bool → Bool → Planar → Nat
  /-- the cells that change when the tile shows h, or v -/
  hm : Bool → Bool → Nat
  vm : Bool → Bool → Nat
  /-- the two columns at the left seam of a tile: at rest, and what changes at times 0, 1, 2, .. when a signal passes -/
  V0 : Bool → Bool → Nat
  V1 : Bool → Bool → List Nat
  /-- the two rows at the upper seam -/
  U0 : Bool → Bool → Nat
  U1 : Bool → Bool → List Nat
  /-- three cells from which the tile can be read off: cells 0 and 1 give the complements of h and v, and name tells how to read the kind from cell 2 -/
  mark : Bool → Bool → Nat → Nat × Nat
  name : Bool → Bool → Bool → Planar

namespace TileSet
variable (T : TileSet)

def box : Shape := Shape.box T.W T.W
def pic (ox oy : Bool) (t : Tile Planar) : Nat := T.rest ox oy t.kind ^^^ (if t.h then T.hm ox oy else 0) ^^^ (if t.v then T.vm ox oy else 0)
def seamV (ox oy s : Bool) (t : Nat) : Nat := T.V0 ox oy ^^^ (if s then (T.V1 ox oy).getD t 0 else 0)
def seamU (ox oy s : Bool) (t : Nat) : Nat := T.U0 ox oy ^^^ (if s then (T.U1 ox oy).getD t 0 else 0)

end TileSet

/-! General seam histories include the particle case. The constant-background
certificates below specialize them by taking a still frame and a list of changes. -/
namespace BlinkTiles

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

end BlinkTiles

namespace TileSet
variable (T : TileSet)

def wireFilm : BlinkTiles.Film := ⟨T.seamV, T.seamU⟩

def seams := BlinkTiles.seams T.wireFilm

def run := BlinkTiles.run T T.wireFilm

/-- read a tile off its picture -/
def scan (ox oy : Bool) (g : Nat → Nat → Bool) : Tile Planar :=
  ⟨T.name ox oy (g (T.mark ox oy 2).1 (T.mark ox oy 2).2), !g (T.mark ox oy 0).1 (T.mark ox oy 0).2, !g (T.mark ox oy 1).1 (T.mark ox oy 1).2⟩

def scans (k : Planar) (ox oy h v : Bool) : Bool :=
  let t := T.scan ox oy fun x y => cellAt T.box.w (T.pic ox oy ⟨k, h, v⟩) (x + 1) (y + 1)
  decide (t.kind = k) && t.h == h && t.v == v
end TileSet

/-- the two inputs of tile (x, y) -/
def inR {K : Type} (c : Config (Tile K)) (x y : Int) : Bool := if y % 2 = 0 then (c (x - 1) y).h else (c (x + 1) y).h
def inC {K : Type} (c : Config (Tile K)) (x y : Int) : Bool := if x % 2 = 0 then (c x (y - 1)).v else (c x (y + 1)).v

theorem odd_succ (x : Int) : odd' (x + 1) = !odd' x := by
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with a | a
  · simp [odd', a]; omega
  · simp [odd', a]; omega

theorem half_split (x W : Int) (hW : 0 < W) :
    odd' (x / W) = odd' (x % (2 * W) / W) ∧ x % W = x % (2 * W) % W ∧ x / W = 2 * (x / (2 * W)) + (if odd' (x % (2 * W) / W) then 1 else 0) := by
  have h0 := Int.emod_nonneg x (b := 2 * W) (by omega)
  have h1 := Int.emod_lt_of_pos x (b := 2 * W) (by omega)
  have h2 : x % (2 * W) + 2 * W * (x / (2 * W)) = x := Int.emod_add_mul_ediv x (2 * W)
  have e : x = x % (2 * W) + W * (2 * (x / (2 * W))) := by rw [← Int.mul_assoc, Int.mul_comm W 2]; exact h2.symm
  have d : x / W = x % (2 * W) / W + 2 * (x / (2 * W)) := by
    conv => lhs; rw [e]
    exact Int.add_mul_ediv_left _ _ (Int.ne_of_gt hW)
  have m : x % W = x % (2 * W) % W := by
    conv => lhs; rw [e]
    exact Int.add_mul_emod_self_left _ _ _
  have l0 : 0 ≤ x % (2 * W) / W := Int.ediv_nonneg h0 (Int.le_of_lt hW)
  have l1 : x % (2 * W) / W < 2 := Int.ediv_lt_of_lt_mul hW h1
  refine ⟨?_, m, ?_⟩
  · simp only [odd']; congr 1; omega
  · rw [d]
    rcases (show x % (2 * W) / W = 0 ∨ x % (2 * W) / W = 1 by omega) with l | l <;> rw [l] <;> simp [odd'] <;> omega

namespace TileSet
variable (T : TileSet)

/-- Replace each tile by its picture at the correct parity. -/
def layout : Config (Tile Planar) → Config Bool := fun c x y => T.box.cell (T.pic (odd' (x / T.W)) (odd' (y / T.W)) (c (x / T.W) (y / T.W))) (x % T.W) (y % T.W)

end TileSet

namespace BlinkTiles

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

end BlinkTiles

namespace TileSet
variable (T : TileSet)

def boundary := BlinkTiles.boundary T.wireFilm

theorem sharedSeams (c : Config (Tile Planar)) (i j : Int) :
    (T.boundary c i j).right = (T.boundary c (i + 1) j).left ∧
    (T.boundary c i j).down = (T.boundary c i (j + 1)).up :=
  BlinkTiles.sharedSeams T.wireFilm c i j

theorem assembly_of_runs (r : Rule) (hW : 0 < T.W) (c : Config (Tile Planar))
    (runs : ∀ i j, T.run r (c i j).kind (odd' i) (odd' j)
      (c i j).h (c i j).v (inR c i j) (inC c i j) = true) :
    iter r.ca.step T.G (T.layout c) = T.layout (streetStep Planar.out c) :=
  BlinkTiles.assembly_of_runs T T.wireFilm r hW c runs

/-- The original 128 runs allow any two bits at the start. -/
theorem assembly (r : Rule) (hW : 0 < T.W)
    (runs : ∀ k ox oy h v a b, T.run r k ox oy h v a b = true) (c : Config (Tile Planar)) :
    iter r.ca.step T.G (T.layout c) = T.layout (streetStep Planar.out c) :=
  T.assembly_of_runs r hW c (fun _ _ => runs _ _ _ _ _ _ _)

/-- The four tiles of a street cell, packed into one square. -/
def quadPicture : Quad Planar → Int → Int → Bool := fun q i j => T.box.cell (T.pic (odd' (i / T.W)) (odd' (j / T.W)) (q (odd' (i / T.W)) (odd' (j / T.W)))) (i % T.W) (j % T.W)

theorem layout_quads (hW : 0 < T.W) (d : Config (Tile Planar)) :
    T.layout d = enc (2 * T.W) T.quadPicture (quads d) := by
  funext x y
  obtain ⟨x1, x2, x3⟩ := half_split x T.W (by omega)
  obtain ⟨y1, y2, y3⟩ := half_split y T.W (by omega)
  simp only [layout, enc, quadPicture, quads]
  rw [← x3, ← y3, ← x1, ← y1, ← x2, ← y2]

/-- The pixels of one oriented tile distinguish its allowed symbols. -/
def Distinguishes {S : Type} (showTile : Bool → Bool → S → Tile Planar) : Prop :=
  ∀ i j a b, (∀ x y : Nat, x < T.W → y < T.W →
    cellAt T.box.w (T.pic i j (showTile i j a)) (x + 1) (y + 1) =
    cellAt T.box.w (T.pic i j (showTile i j b)) (x + 1) (y + 1)) → a = b

/-- Local injectivity suffices for both the full and restricted alphabets. -/
theorem quadInjective {S : Type} (hW : 0 < T.W)
    {showTile : Bool → Bool → S → Tile Planar} (localInj : T.Distinguishes showTile) :
    BlockInjective (2 * T.W) (fun s : Bool → Bool → S =>
      T.quadPicture (fun i j => showTile i j (s i j))) := by
  intro s t h
  funext ox oy
  have pt : ∀ (o : Bool) (x : Nat), x < T.W → 0 ≤ (if o then (T.W : Int) else 0) + x ∧ (if o then (T.W : Int) else 0) + x < 2 * T.W ∧
      odd' (((if o then (T.W : Int) else 0) + x) / T.W) = o ∧ ((if o then (T.W : Int) else 0) + x) % T.W = x := by
    intro o x hx
    have a : (x : Int) / T.W = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    have b : (x : Int) % T.W = x := Int.emod_eq_of_lt (by omega) (by omega)
    cases o with
    | false => simp only [Bool.false_eq_true, ite_false, Int.zero_add, a, b]; exact ⟨by omega, by omega, by decide, trivial⟩
    | true =>
      simp only [ite_true]
      rw [Int.add_ediv_of_dvd_left (Int.dvd_refl _), Int.ediv_self (by omega), a, Int.add_emod_left, b]
      exact ⟨by omega, by omega, rfl, rfl⟩
  apply localInj ox oy
  · intro x y hx hy
    obtain ⟨a1, a2, a3, a4⟩ := pt ox x hx
    obtain ⟨b1, b2, b3, b4⟩ := pt oy y hy
    have := h _ _ a1 a2 b1 b2
    simpa only [quadPicture, a3, a4, b3, b4, Shape.cell, show ((x : Int) + 1).toNat = x + 1 by omega, show ((y : Int) + 1).toNat = y + 1 by omega] using this

/-- The three marked cells in each quadrant recover its kind and both bits. -/
theorem decode (hW : 0 < T.W)
    (marks : ∀ ox oy i, i < 3 → (T.mark ox oy i).1 < T.W ∧ (T.mark ox oy i).2 < T.W)
    (reads : ∀ k ox oy h v, T.scans k ox oy h v = true) :
    BlockInjective (2 * T.W) T.quadPicture := by
  apply T.quadInjective hW (showTile := fun _ _ t => t)
  intro ox oy s t same
  have rd : ∀ p : Tile Planar, T.scan ox oy (fun x y => cellAt T.box.w (T.pic ox oy p) (x + 1) (y + 1)) = p := by
    intro p
    have := reads p.kind ox oy p.h p.v
    simp only [TileSet.scans, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    obtain ⟨⟨e1, e2⟩, e3⟩ := this
    cases p
    simp only at e1 e2 e3
    generalize T.scan ox oy _ = z at *
    cases z; simp only at e1 e2 e3; subst e1 e2 e3; rfl
  rw [← rd s, ← rd t]
  have m := marks ox oy
  simp only [TileSet.scan, same _ _ (m 0 (by omega)).1 (m 0 (by omega)).2, same _ _ (m 1 (by omega)).1 (m 1 (by omega)).2,
    same _ _ (m 2 (by omega)).1 (m 2 (by omega)).2]

end TileSet

/-- A physical tile has side W. One grouped street cell occupies side 2W. -/
theorem TileSet.runs_U (T : TileSet) (r : Rule) (hW : 0 < T.W) (hG : 0 < T.G)
    (runs : ∀ k ox oy h v a b, T.run r k ox oy h v a b = true)
    (marks : ∀ ox oy i, i < 3 → (T.mark ox oy i).1 < T.W ∧ (T.mark ox oy i).2 < T.W)
    (reads : ∀ k ox oy h v, T.scans k ox oy h v = true) : Runs r.ca.step (Street Planar.out).step (2 * T.W) T.G := by
  refine ⟨T.quadPicture, by omega, hG, T.decode hW marks reads, ?_⟩
  intro q
  have h := T.assembly r hW runs (unquads q)
  rw [T.layout_quads hW, T.layout_quads hW, ← quads_step, quads_unquads] at h
  exact h

theorem TileSet.simulates (T : TileSet) (r : Rule) (hW : 0 < T.W) (hG : 0 < T.G)
    (runs : ∀ k ox oy h v a b, T.run r k ox oy h v a b = true)
    (marks : ∀ ox oy i, i < 3 → (T.mark ox oy i).1 < T.W ∧ (T.mark ox oy i).2 < T.W)
    (reads : ∀ k ox oy h v, T.scans k ox oy h v = true) : Simulates r.ca (Street Planar.out) :=
  (T.runs_U r hW hG runs marks reads).sim

#print axioms TileSet.runs_U
end CA
