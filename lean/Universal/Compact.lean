import Universal.Plane
import Universal.CrossingBlocks

/-!
The compact cubic layout of Appendix B.1, for n ≥ 2. The table program,
row digits, winning trials and operations are those of Macro and Plane.
Only their coordinates and the resulting spacetime predicates change.

The last T column is immediately east of the last N column. Clear B
uses the odd row between the last two storage rows. These two savings
preserve the timing diagonal and remove twelve operations per side.
-/

namespace CA.Compact
open CA.WaveGeometry (xW xZ xO)

-- Coordinates of a trial depend only on the dimensions of its tables.
local instance : Coe Env WaveGeometry := ⟨fun e => e.toWaveGeometry⟩

variable (g : WaveGeometry)

/-- Half-side in operations, with A and N trial rows in the two tables. -/
def halfOps : Int := 8 * g.n + 2 * g.A + 2 * g.N - 4
def sideOps : Int := 16 * g.n + 4 * g.A + 4 * g.N - 8
def roundTicks : Int := 32 * g.n + 8 * g.A + 8 * g.N - 16

/-- The storage diagonal is x + y = sigma. -/
def sigma : Int := halfOps g + 4 * g.n - 1

-- Columns in the order of the wiring table, west to east.
def xD (z : Int) := 6 * g.n + 2 * z
def xN (u : Int) := 8 * g.n + 2 * u
-- The last T column lies immediately to the right of the last N column.
def xT (r : Int) := 10 * g.n + 2 * g.A - 3 - 2 * r
def xE (w : Int) := halfOps g + 2 * g.n - 1 - 2 * w
def xS (d : Int) := halfOps g + 4 * g.n - 1 - 2 * d

-- Rows in the order of the wiring table, north to south.
def yOwn (z : Int) := 2 * z
def yStore (z : Int) := halfOps g + 2 * z
-- Clear B uses the vacant odd row between the last two storage rows.
def yEndB := halfOps g + 2 * g.n - 3
def yB (q : Int) := halfOps g + 2 * g.n - 1 + 2 * q
def yA (r : Int) := halfOps g + 2 * g.n + 2 * g.N - 2 + 2 * r
def yEndA := sideOps g - 6 * g.n + 2
def yWest (z : Int) := sideOps g - 2 * g.n - 1 - 2 * z
def ySouth (z : Int) := sideOps g - 2 * g.n + 2 * z

/-- The one storage site for symbol z, where both outputs are on. -/
def stores (g : WaveGeometry) (z x y : Int) : Prop :=
  x = g.xZ z ∧ y = yStore g z

instance (g : WaveGeometry) (z x y : Int) : Decidable (stores g z x y) := by
  unfold stores
  infer_instance

/-- T must end strictly before E. In the cubic program N = n³,
so the strict inequality fails for the single-symbol table. -/
structure Valid (e : Env) : Prop extends e.Ok where
  room : 2 ≤ e.n ∧ e.n < e.N

def rowAt : StRow → Int → Prop
  | .own z, y => y = yOwn z ∧ 0 ≤ z ∧ z < g.n
  | .st z, y => y = yStore g z ∧ 0 ≤ z ∧ z < g.n
  | .endB, y => y = yEndB g
  | .tabB q, y => y = yB g q ∧ 0 ≤ q ∧ q < g.N
  | .tabA r, y => y = yA g r ∧ 0 ≤ r ∧ r < g.A
  | .endA, y => y = yEndA g
  | .we z, y => y = yWest g z ∧ 0 ≤ z ∧ z < g.n
  | .so z, y => y = ySouth g z ∧ 0 ≤ z ∧ z < g.n
  | .other, y =>
      ¬ (0 ≤ y ∧ y ≤ 2 * g.n - 2 ∧ y % 2 = 0) ∧  -- Own
      ¬ (halfOps g ≤ y ∧ y ≤ halfOps g + 2 * g.n - 2 ∧ y % 2 = 0) ∧  -- Store
      y ≠ halfOps g + 2 * g.n - 3 ∧  -- Clear B
      ¬ (halfOps g + 2 * g.n - 1 ≤ y ∧ y ≤ halfOps g + 2 * g.n - 3 + 2 * g.N ∧ y % 2 = 1) ∧  -- B
      ¬ (halfOps g + 2 * g.n + 2 * g.N - 2 ≤ y ∧ y ≤ sideOps g - 6 * g.n + 2 ∧ y % 2 = 0) ∧  -- A and Clear A
      ¬ (sideOps g - 4 * g.n + 1 ≤ y ∧ y ≤ sideOps g - 2 * g.n - 1 ∧ y % 2 = 1) ∧  -- West
      ¬ (sideOps g - 2 * g.n ≤ y ∧ y ≤ sideOps g - 2 ∧ y % 2 = 0)  -- South

def colAt : StCol → Int → Prop
  | .cW w, x => x = xW w ∧ 0 ≤ w ∧ w < g.n
  | .cOut z, x => x = g.xZ z ∧ 0 ≤ z ∧ z < g.n
  | .cO o, x => x = g.xO o ∧ 0 ≤ o ∧ o < g.n
  | .cD z, x => x = xD g z ∧ 0 ≤ z ∧ z < g.n
  | .cN u, x => x = xN g u ∧ 0 ≤ u ∧ u < g.n
  | .cT r, x => x = xT g r ∧ 0 ≤ r ∧ r < g.A
  | .cE w, x => x = xE g w ∧ 0 ≤ w ∧ w < g.n
  | .cS d, x => x = xS g d ∧ 0 ≤ d ∧ d < g.n
  | .other, x =>
      ¬ (2 ≤ x ∧ x ≤ 2 * g.n ∧ x % 2 = 0) ∧  -- W
      ¬ (2 * g.n + 1 ≤ x ∧ x ≤ 4 * g.n - 1 ∧ x % 2 = 1) ∧  -- Z
      ¬ (4 * g.n ≤ x ∧ x ≤ 6 * g.n - 2 ∧ x % 2 = 0) ∧  -- O
      ¬ (6 * g.n ≤ x ∧ x ≤ 10 * g.n - 2 ∧ x % 2 = 0) ∧  -- D and N
      ¬ (10 * g.n - 1 ≤ x ∧ x ≤ 10 * g.n + 2 * g.A - 3 ∧ x % 2 = 1) ∧  -- T
      ¬ (halfOps g + 1 ≤ x ∧ x ≤ halfOps g + 4 * g.n - 1 ∧ x % 2 = 1)  -- E and S

variable (e : Env)

/-- Pulse leaving column x along this row at time t. The range −1 ≤ x ≤ B
also covers incoming pulses from neighbouring squares. Eastbound legs
preserve t − x − y, westbound legs preserve t + x + y. -/
def hb : StRow → Int → Int → Prop
  | .own z, x, t => z = e.zO ∧ e.xZ z ≤ x ∧ x < e.xO z ∧
      t - x - yOwn z = sideOps e - sigma e
  | .st z, x, t =>
      (z = e.zO ∧ e.xZ z ≤ x ∧ t - x - yStore e z = -sigma e) ∨
      (z = e.zW ∧ x < xW z ∧ t - x - yStore e z = sideOps e - sigma e) ∨
      (z = e.z' ∧ e.xZ z ≤ x ∧ t - x - yStore e z = roundTicks e - sigma e)
  | .tabB q, x, t => e.xZ (e.F q) < x ∧ x ≤ xS e (e.bS q) ∧
      t + x + yB e q = roundTicks e + sigma e ∧ e.zS = e.bS q ∧
      (x ≤ xE e e.zE → e.zE = e.bE q) ∧
      (x ≤ xT e e.rhoA → e.label q e.rhoA = e.F q)
  | .tabA r, x, t => xW (e.aW r) ≤ x ∧ x < xT e r ∧
      t - x - yA e r = sideOps e - sigma e ∧ e.zW = e.aW r ∧
      (e.xO e.zO ≤ x → e.zO = e.aO r) ∧ (xN e e.zN ≤ x → e.zN = e.aN r)
  | .we z, x, t =>
      (z = e.zO ∧ x ≤ xD e z ∧ t + x + yWest e z = sideOps e + sigma e) ∨
      (z = e.zE ∧ xE e z < x ∧ t + x + yWest e z = roundTicks e + sigma e)
  | .so z, x, t => z = e.zO ∧ xD e z ≤ x ∧ x < xN e z ∧
      t - x - ySouth e z = -sigma e
  | .endB, _, _ | .endA, _, _ | .other, _, _ => False

/-- Pulse leaving row y along this column. Southbound legs preserve
t − x − y, northbound legs preserve t + x + y. -/
def vb : StCol → Int → Int → Prop
  | .cW w, y, t => w = e.zW ∧ yStore e w ≤ y ∧ y < yEndA e ∧
      t - xW w - y = sideOps e - sigma e
  | .cOut z, y, t =>
      (z = e.zO ∧ yOwn z < y ∧ y ≤ yStore e z ∧ t + e.xZ z + y = sigma e) ∨
      (z = e.z' ∧ y ≤ yB e e.rhoB ∧ t + e.xZ z + y = roundTicks e + sigma e)
  | .cO o, y, t => o = e.zO ∧ yOwn o ≤ y ∧ y < yEndA e ∧
      t - e.xO o - y = sideOps e - sigma e
  | .cD z, y, t => z = e.zO ∧ yStore e z ≤ y ∧ y < ySouth e z ∧
      t - xD e z - y = -sigma e
  | .cN u, y, t =>
      (u = e.zO ∧ ySouth e u ≤ y ∧ t - xN e u - y = -sigma e) ∨
      (u = e.zN ∧ y < yEndA e ∧ t - xN e u - y = sideOps e - sigma e)
  | .cT r, y, t => r = e.rhoA ∧ yEndB e < y ∧ y ≤ yA e r ∧
      t + xT e r + y = roundTicks e + sigma e
  | .cE w, y, t => w = e.zE ∧ yEndB e < y ∧ y ≤ yWest e w ∧
      t + xE e w + y = roundTicks e + sigma e
  | .cS d, y, t =>
      (d = e.zO ∧ y ≤ yStore e d ∧ t + xS e d + y = sideOps e + sigma e) ∨
      (d = e.zS ∧ yStore e d < y ∧ t + xS e d + y = roundTicks e + sigma e)
  | .other, _, _ => False

/-- Row and column classification uses the dimensions alone. -/
def classifyRow (y : Int) : { r : StRow // rowAt g r y } :=
  if h1 : 0 ≤ y ∧ y ≤ 2 * g.n - 2 ∧ y % 2 = 0 then
    ⟨.own (y / 2), by simp only [rowAt, yOwn]; omega⟩
  else if he : y = halfOps g + 2 * g.n - 3 then ⟨.endB, he⟩
  else if h2 : halfOps g ≤ y ∧ y ≤ halfOps g + 2 * g.n - 2 ∧ y % 2 = 0 then
    ⟨.st ((y - halfOps g) / 2), by simp only [rowAt, yStore, halfOps] at *; omega⟩
  else if h3 : halfOps g + 2 * g.n - 1 ≤ y ∧ y ≤ halfOps g + 2 * g.n - 3 + 2 * g.N ∧ y % 2 = 1 then
    ⟨.tabB ((y - halfOps g - 2 * g.n + 1) / 2), by simp only [rowAt, yB, halfOps] at *; omega⟩
  else if h4 : halfOps g + 2 * g.n + 2 * g.N - 2 ≤ y ∧ y ≤ sideOps g - 6 * g.n + 2 ∧ y % 2 = 0 then
    if h4' : y = sideOps g - 6 * g.n + 2 then ⟨.endA, h4'⟩ else
    ⟨.tabA ((y - halfOps g - 2 * g.n - 2 * g.N + 2) / 2), by simp only [rowAt, yA, halfOps, sideOps] at *; omega⟩
  else if h5 : sideOps g - 4 * g.n + 1 ≤ y ∧ y ≤ sideOps g - 2 * g.n - 1 ∧ y % 2 = 1 then
    ⟨.we ((sideOps g - 2 * g.n - 1 - y) / 2), by simp only [rowAt, yWest, sideOps] at *; omega⟩
  else if h6 : sideOps g - 2 * g.n ≤ y ∧ y ≤ sideOps g - 2 ∧ y % 2 = 0 then
    ⟨.so ((y - sideOps g + 2 * g.n) / 2), by simp only [rowAt, ySouth, sideOps] at *; omega⟩
  else ⟨.other, ⟨h1, h2, he, h3, h4, h5, h6⟩⟩

def classifyCol (x : Int) : { c : StCol // colAt g c x } :=
  if h1 : 2 ≤ x ∧ x ≤ 2 * g.n ∧ x % 2 = 0 then
    ⟨.cW ((x - 2) / 2), by simp only [colAt, xW]; omega⟩
  else if h2 : 2 * g.n + 1 ≤ x ∧ x ≤ 4 * g.n - 1 ∧ x % 2 = 1 then
    ⟨.cOut ((4 * g.n - 1 - x) / 2), by simp only [colAt, xZ]; omega⟩
  else if h3 : 4 * g.n ≤ x ∧ x ≤ 6 * g.n - 2 ∧ x % 2 = 0 then
    ⟨.cO ((x - 4 * g.n) / 2), by simp only [colAt, xO]; omega⟩
  else if h4 : 6 * g.n ≤ x ∧ x ≤ 10 * g.n - 2 ∧ x % 2 = 0 then
    if h4' : x ≤ 8 * g.n - 2 then ⟨.cD ((x - 6 * g.n) / 2), by simp only [colAt, xD]; omega⟩ else
    ⟨.cN ((x - 8 * g.n) / 2), by simp only [colAt, xN]; omega⟩
  else if h5 : 10 * g.n - 1 ≤ x ∧ x ≤ 10 * g.n + 2 * g.A - 3 ∧ x % 2 = 1 then
    ⟨.cT ((10 * g.n + 2 * g.A - 3 - x) / 2), by simp only [colAt, xT]; omega⟩
  else if h6 : halfOps g + 1 ≤ x ∧ x ≤ halfOps g + 4 * g.n - 1 ∧ x % 2 = 1 then
    if h6' : x ≤ halfOps g + 2 * g.n - 1 then ⟨.cE ((halfOps g + 2 * g.n - 1 - x) / 2), by simp only [colAt, xE, halfOps] at *; omega⟩ else
    ⟨.cS ((halfOps g + 4 * g.n - 1 - x) / 2), by simp only [colAt, xS, halfOps] at *; omega⟩
  else ⟨.other, ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Coordinates at which a pulse can be turned, copied, stopped or vetoed. -/
def rowSpecial : StRow → Int → Prop
  | .own z, x => x = e.xZ z ∨ x = e.xO z
  | .st z, x => x = xW z ∨ x = e.xZ z
  | .tabB q, x => x = e.xZ (e.F q) ∨ x = xS e (e.bS q) ∨ x = xE e e.zE ∨ x = xT e e.rhoA
  | .tabA r, x => x = xW (e.aW r) ∨ x = e.xO e.zO ∨ x = xN e e.zN ∨ x = xT e r
  | .we z, x => x = xD e z ∨ x = xE e z
  | .so z, x => x = xD e z ∨ x = xN e z
  | .endB, _ | .endA, _ | .other, _ => False

def colSpecial : StCol → Int → Prop
  | .cW w, y => y = yStore e w ∨ y = yEndA e
  | .cOut z, y => y = yOwn z ∨ y = yB e e.rhoB
  | .cO o, y => y = yOwn o ∨ y = yEndA e
  | .cD z, y => y = yStore e z ∨ y = ySouth e z
  | .cN u, y => y = ySouth e u ∨ y = yEndA e
  | .cT r, y => y = yEndB e ∨ y = yA e r
  | .cE w, y => y = yEndB e ∨ y = yWest e w
  | .cS d, y => y = yStore e d
  | .other, _ => False

local macro "tiles" : tactic => `(tactic|
  (simp only [hb, vb, kindAt, outH, outV, rowSpecial, colSpecial, rowAt, colAt,
    xW, xZ, xO, xD, xN, xT, xE, xS, yOwn, yStore, yEndB, yB, yA, yEndA, yWest, ySouth,
    stores, sigma, halfOps, sideOps, roundTicks, before] at *
   (try simp only [iff_false, false_iff, not_false_eq_true, true_and])
   (try omega)))

set_option maxHeartbeats 600000 in
/-- **Away from these tiles a pulse runs straight on.** -/
theorem hb_shift (r : StRow) (x y t : Int) (hr : rowAt e.toWaveGeometry r y) (h : ¬ rowSpecial e r x) : hb e r x (t + 1) ↔ hb e r (before y x) t := by
  cases r <;> tiles
theorem vb_shift (c : StCol) (x y t : Int) (hc : colAt e.toWaveGeometry c x) (t0 : 0 ≤ t) (h : ¬ colSpecial e c y) : vb e c y (t + 1) ↔ vb e c (before x y) t := by
  cases c <;> tiles

/-- At the end of A row r, the row has passed all its tests precisely
when it can start the northbound pulse in column T r. -/
private theorem turn_to_T (ok : Valid e) (r x y t : Int)
    (hr : rowAt e.toWaveGeometry (StRow.tabA r) y) (hc : colAt e.toWaveGeometry (StCol.cT r) x) :
    vb e (.cT r) y (t + 1) ↔ hb e (.tabA r) (before y x) t := by
  have s := ok.states
  have room := ok.room
  have fit := ok.rowA r hr.2.1 hr.2.2
  clear ok
  tiles

/-- In B, only the active column T rhoA can veto a candidate.
The test operation itself depends only on the fixed program. -/
private theorem test_at_T (ok : Valid e) (q r x y t : Int)
    (hr : rowAt e.toWaveGeometry (StRow.tabB q) y) (hc : colAt e.toWaveGeometry (StCol.cT r) x) :
    hb e (.tabB q) x (t + 1) ↔
      outH (kindAt e.toWaveProgram (.tabB q) (.cT r))
        (hb e (.tabB q) (before y x) t) (vb e (.cT r) (before x y) t) := by
  have s := ok.states
  have room := ok.room
  have digits := (ok.rowB q hr.2.1 hr.2.2).1
  clear ok
  by_cases h : r = e.rhoA
  · subst r
    simp only [kindAt]; split <;> tiles
  · simp only [kindAt]; split <;> tiles

set_option maxHeartbeats 600000 in
/-- The join at the end of B row q accepts its winning pulse or passes
one from a winning row farther south on the same output column. -/
private theorem join_at_Z (ok : Valid e) (q z x y t : Int) (hz : z = e.F q)
    (hr : rowAt e.toWaveGeometry (StRow.tabB q) y) (hc : colAt e.toWaveGeometry (StCol.cOut z) x) :
    vb e (.cOut z) y (t + 1) ↔
      hb e (.tabB q) (before y x) t ∨ vb e (.cOut z) (before x y) t := by
  have s := ok.states
  have room := ok.room
  have fit := ok.rowB q hr.2.1 hr.2.2
  clear ok
  tiles

/-- Away from the endpoints of a leg or a test column, reuse the shift
lemma. At the remaining intersections check the two outputs locally. -/
local macro "htile" : tactic => `(tactic|
  first
  | simp only [outH]
    refine hb_shift _ _ _ _ _ ?row ?other
    case row => assumption
    case other => tiles
  | tiles)
local macro "vtile" : tactic => `(tactic|
  first
  | simp only [outV]
    refine vb_shift _ _ _ _ _ ?col ?time ?other
    case col => assumption
    case time => assumption
    case other => tiles
  | tiles)

set_option maxHeartbeats 4000000 in
/-- **The pulses along the rows obey the tiles.** -/
theorem h_step (ok : Valid e) (r : StRow) (c : StCol) (x y t : Int) (hr : rowAt e.toWaveGeometry r y) (hc : colAt e.toWaveGeometry c x) (x0 : 0 ≤ x) (x1 : x < sideOps e) (y0 : 0 ≤ y) (y1 : y < sideOps e) (t0 : 0 ≤ t) (t1 : t < roundTicks e) :
    hb e r x (t + 1) ↔ outH (kindAt e.toWaveProgram r c) (hb e r (before y x) t) (vb e c (before x y) t) := by
  have s := ok.states
  have room := ok.room
  cases r with
  | tabA r =>
    have ho := (ok.rowA r hr.2.1 hr.2.2).1
    clear ok
    cases c <;> simp only [kindAt] <;> (try split) <;> htile
  | tabB q =>
    have ho := (ok.rowB q hr.2.1 hr.2.2).1
    cases c with
    | cT r => exact test_at_T e ok q r x y t hr hc
    | _ => clear ok; simp only [kindAt] <;> (try split) <;> htile
  | _ =>
    clear ok
    cases c <;> simp only [kindAt] <;> (try split) <;> htile

set_option maxHeartbeats 4000000 in
/-- **The pulses along the columns obey the tiles.** -/
theorem v_step (ok : Valid e) (r : StRow) (c : StCol) (x y t : Int) (hr : rowAt e.toWaveGeometry r y) (hc : colAt e.toWaveGeometry c x) (x0 : 0 ≤ x) (x1 : x < sideOps e) (y0 : 0 ≤ y) (y1 : y < sideOps e) (t0 : 0 ≤ t) (t1 : t < roundTicks e) :
    vb e c y (t + 1) ↔ outV (kindAt e.toWaveProgram r c) (hb e r (before y x) t) (vb e c (before x y) t) := by
  have s := ok.states
  have room := ok.room
  cases r with
  | tabA r =>
    have ho := (ok.rowA r hr.2.1 hr.2.2).1
    cases c with
    | cT r' =>
      simp only [kindAt]; split
      · subst r'; exact turn_to_T e ok r x y t hr hc
      · clear ok; vtile
    | _ => clear ok; simp only [kindAt] <;> (try split) <;> vtile
  | tabB q =>
    have ho := (ok.rowB q hr.2.1 hr.2.2).1
    cases c with
    | cOut z =>
      simp only [kindAt]; split
      · exact join_at_Z e ok q z x y t (by assumption) hr hc
      · have winner : q = e.rhoB → e.F q = e.z' := by
          intro h
          rw [h]
          exact ok.fitsB.2.2.2
        clear ok
        vtile
    | _ => clear ok; simp only [kindAt] <;> (try split) <;> vtile
  | _ =>
    clear ok
    cases c <;> simp only [kindAt] <;> (try split) <;> vtile

/-- In the first and last frame the storage row carries exactly its fork bit.
The incoming copy from the west cannot be on the row at either endpoint. -/
private theorem storage_frames (ok : Valid e) (z x y : Int)
    (hr : rowAt e.toWaveGeometry (StRow.st z) y) (x0 : 0 ≤ x) (x1 : x < sideOps e) :
    (hb e (.st z) x 0 ↔ stores e e.zO x y) ∧
    (hb e (.st z) x (roundTicks e) ↔ stores e e.z' x y) := by
  have hA := ok.rhoA0
  have hA' := ok.rhoA1
  have hN := ok.room
  simp only [rowAt, hb, stores, xW, xZ, yStore, sigma, halfOps,
    sideOps, roundTicks] at hr x1 ⊢
  omega

theorem h_start (ok : Valid e) (r : StRow) (x y : Int) (hr : rowAt e.toWaveGeometry r y) (x0 : 0 ≤ x) (x1 : x < sideOps e) : hb e r x 0 ↔ stores e e.zO x y := by
  have s := ok.states
  have room := ok.room
  cases r with
  | st z => exact (storage_frames e ok z x y hr x0 x1).1
  | tabA r => have ho := ok.rowA r hr.2.1 hr.2.2; clear ok; tiles
  | tabB q => have ho := ok.rowB q hr.2.1 hr.2.2; clear ok; tiles
  | _ => clear ok; tiles

theorem h_end (ok : Valid e) (r : StRow) (x y : Int) (hr : rowAt e.toWaveGeometry r y) (x0 : 0 ≤ x) (x1 : x < sideOps e) : hb e r x (roundTicks e) ↔ stores e e.z' x y := by
  have s := ok.states
  have room := ok.room
  cases r with
  | st z => exact (storage_frames e ok z x y hr x0 x1).2
  | tabA r => have ho := ok.rowA r hr.2.1 hr.2.2; clear ok; tiles
  | tabB q => have ho := ok.rowB q hr.2.1 hr.2.2; clear ok; tiles
  | _ => clear ok; tiles

theorem v_start (ok : Valid e) (c : StCol) (x y : Int) (hc : colAt e.toWaveGeometry c x) (y0 : 0 ≤ y) (y1 : y < sideOps e) : vb e c y 0 ↔ stores e e.zO x y := by
  have s := ok.states
  have room := ok.room
  clear ok
  cases c <;> tiles

theorem v_end (ok : Valid e) (c : StCol) (x y : Int) (hc : colAt e.toWaveGeometry c x) (y0 : 0 ≤ y) (y1 : y < sideOps e) : vb e c y (roundTicks e) ↔ stores e e.z' x y := by
  have s := ok.states
  have room := ok.room
  clear ok
  cases c <;> tiles

/-- What a square expects from its neighbours is what they show. -/
theorem edge_west (ok : Valid e) (w : Env) (okw : Valid w) (hn : w.n = e.n) (hA : w.A = e.A) (hN : w.N = e.N) (hz : w.zO = e.zW) (r : StRow) (y t : Int) (hr : rowAt e.toWaveGeometry r y) (even : y % 2 = 0) (t0 : 0 ≤ t) (t1 : t < roundTicks e) :
    hb e r (-1) t ↔ hb w r (sideOps e - 1) t := by
  have s1 := ok.states; have s2 := okw.states
  have room := ok.room
  cases r with
  | tabA r =>
    have a := (ok.rowA r hr.2.1 hr.2.2).1
    have b := (okw.rowA r hr.2.1 (by rw [hA]; exact hr.2.2)).1
    clear ok okw
    tiles
  | _ => clear ok okw; tiles

theorem edge_east (ok : Valid e) (w : Env) (okw : Valid w) (hn : w.n = e.n) (hA : w.A = e.A) (hN : w.N = e.N) (hz : w.zO = e.zE) (r : StRow) (y t : Int) (hr : rowAt e.toWaveGeometry r y) (odd : y % 2 = 1) (t0 : 0 ≤ t) (t1 : t < roundTicks e) :
    hb e r (sideOps e) t ↔ hb w r 0 t := by
  have s1 := ok.states; have s2 := okw.states
  have room := ok.room
  cases r with
  | tabB q =>
    have a := (ok.rowB q hr.2.1 hr.2.2).1
    have b := (okw.rowB q hr.2.1 (by rw [hN]; exact hr.2.2)).1
    clear ok okw
    tiles
  | _ => clear ok okw; tiles

theorem edge_north (ok : Valid e) (w : Env) (okw : Valid w) (hn : w.n = e.n) (hA : w.A = e.A) (hN : w.N = e.N) (hz : w.zO = e.zN) (c : StCol) (x t : Int) (hc : colAt e.toWaveGeometry c x) (even : x % 2 = 0) (t0 : 0 ≤ t) (t1 : t < roundTicks e) :
    vb e c (-1) t ↔ vb w c (sideOps e - 1) t := by
  have s1 := ok.states; have s2 := okw.states
  have room := ok.room
  clear ok okw
  cases c <;> tiles

/-- At the south edge the incoming S pulse has the southern symbol.
Changing coordinates from y = B to y = 0 subtracts one side from its time sum. -/
private theorem south_lane (w : Env) (hn : w.n = e.n) (hA : w.A = e.A) (hN : w.N = e.N)
    (hz : w.zO = e.zS) (d t : Int) (hd : 0 ≤ d ∧ d < e.n)
    (ha : 0 ≤ e.A) (hnonneg : 0 ≤ e.N) :
    vb e (.cS d) (sideOps e) t ↔ vb w (.cS d) 0 t := by
  simp only [vb, xS, yStore, roundTicks, sigma, halfOps, sideOps, hn, hA, hN, hz]
  omega

theorem edge_south (ok : Valid e) (w : Env) (okw : Valid w) (hn : w.n = e.n) (hA : w.A = e.A) (hN : w.N = e.N) (hz : w.zO = e.zS) (c : StCol) (x t : Int) (hc : colAt e.toWaveGeometry c x) (odd : x % 2 = 1) (t0 : 0 ≤ t) (t1 : t < roundTicks e) :
    vb e c (sideOps e) t ↔ vb w c 0 t := by
  cases c with
  | cS d =>
    exact south_lane e w hn hA hN hz d t hc.2
      (Int.le_trans ok.rhoA0 (Int.le_of_lt ok.rhoA1)) (Int.le_trans ok.rhoB0 (Int.le_of_lt ok.rhoB1))
  | _ =>
    have s1 := ok.states
    have s2 := okw.states
    have room := ok.room
    clear ok okw
    tiles

section
variable {n : Nat} (hn : 0 < n) (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n)

theorem valid (hn2 : 2 ≤ n) (o w e u d : Fin n) : Valid (envOf hn f o w e u d) where
  toOk := envOf_ok hn f o w e u d
  room := by
    have hsq := Nat.le_mul_of_pos_right n hn
    have := Nat.mul_le_mul_left n (show 2 ≤ n * n by omega)
    rw [Nat.mul_two] at this
    simp only [envOf, programOf, geometry]
    omega

/-- half the side of a macrocell -/
def half (n : Nat) : Nat := 8 * n + 4 * (n * (n * n)) - 4
def side (n : Nat) : Int := 2 * (half n : Nat)
def period (n : Nat) : Nat := 32 * n + 16 * (n * (n * n)) - 16

theorem geometry_B (n : Nat) (hn : 0 < n) : sideOps (geometry n) = side n := by
  simp only [geometry, sideOps, side, half]; omega

theorem geometry_G (n : Nat) (hn : 0 < n) : roundTicks (geometry n) = (period n : Nat) := by
  simp only [geometry, roundTicks, period]; omega

theorem geometry_h (n : Nat) (hn : 0 < n) : halfOps (geometry n) = (half n : Nat) := by
  simp only [geometry, halfOps, half]; omega

def rowOf (n : Nat) (y : Int) : StRow := (classifyRow (geometry n) y).val
def colOf (n : Nat) (x : Int) : StCol := (classifyCol (geometry n) x).val

theorem rowOf_at (n : Nat) (y : Int) : rowAt (geometry n) (rowOf n y) y :=
  (classifyRow (geometry n) y).property

theorem colOf_at (n : Nat) (x : Int) : colAt (geometry n) (colOf n x) x :=
  (classifyCol (geometry n) x).property

open Classical in
/-- the plane at time t of a round that starts from c -/
noncomputable def pic (c : Config (Fin n)) (t : Int) : Config (Tile Full) := fun x y =>
  let lx := x % side n
  let ly := y % side n
  let e := envAt hn f c (x / side n) (y / side n)
  ⟨dress lx ly (kindOf hn f (rowOf n ly) (colOf n lx)), decide (hb e (rowOf n ly) lx t), decide (vb e (colOf n lx) ly t)⟩

theorem side_pos (n : Nat) (hn : 0 < n) : 0 < side n := by simp only [side, half]; omega

theorem pic_step (hn2 : 2 ≤ n) (c : Config (Fin n)) (t : Int) (t0 : 0 ≤ t) (t1 : t < (period n : Nat)) :
    streetStep Full.out (pic hn f c t) = pic hn f c (t + 1) := by
  classical
  funext x y
  have hs := side_pos n hn
  have hx0 := Int.emod_nonneg x (Int.ne_of_gt hs)
  have hx1 := Int.emod_lt_of_pos x hs
  have hy0 := Int.emod_nonneg y (Int.ne_of_gt hs)
  have hy1 := Int.emod_lt_of_pos y hs
  have px : x % side n % 2 = x % 2 := Int.emod_emod_of_dvd x ⟨(half n : Nat), rfl⟩
  have py : y % side n % 2 = y % 2 := Int.emod_emod_of_dvd y ⟨(half n : Nat), rfl⟩
  have ok : ∀ X Y, Valid (envAt hn f c X Y) := fun X Y => valid hn f hn2 _ _ _ _ _
  have hB : ∀ X Y, sideOps (envAt hn f c X Y) = side n := fun _ _ => geometry_B n hn
  have hG : ∀ X Y, roundTicks (envAt hn f c X Y) = (period n : Nat) := fun _ _ => geometry_G n hn
  have hin : (if y % 2 = 0 then (pic hn f c t (x - 1) y).h else (pic hn f c t (x + 1) y).h) =
      decide (hb (envAt hn f c (x / side n) (y / side n)) (rowOf n (y % side n)) (before (y % side n) (x % side n)) t) := by
    by_cases ev : y % 2 = 0
    · rw [ite_eq_left ev]
      simp only [before, py, ev, ite_true]
      rcases split_pred x (side n) hs with ⟨_, a, b⟩ | ⟨k, a, b⟩
      · simp only [pic, a, b]
      · simp only [pic, a, b, k]
        have := edge_west _ (ok (x / side n) (y / side n)) _ (ok (x / side n - 1) (y / side n)) rfl rfl rfl rfl _ _ t (rowOf_at n (y % side n)) (by omega) t0 (by rw [hG]; exact t1)
        rw [hB] at this
        exact decide_eq_decide.2 this.symm
    · rw [ite_eq_right ev]
      simp only [before, py, ev, ite_false]
      rcases split_succ x (side n) hs with ⟨_, a, b⟩ | ⟨k, a, b⟩
      · simp only [pic, a, b]
      · simp only [pic, a, b, k]
        have := edge_east _ (ok (x / side n) (y / side n)) _ (ok (x / side n + 1) (y / side n)) rfl rfl rfl rfl _ _ t (rowOf_at n (y % side n)) (by omega) t0 (by rw [hG]; exact t1)
        rw [hB] at this
        exact decide_eq_decide.2 this.symm
  have vin : (if x % 2 = 0 then (pic hn f c t x (y - 1)).v else (pic hn f c t x (y + 1)).v) =
      decide (vb (envAt hn f c (x / side n) (y / side n)) (colOf n (x % side n)) (before (x % side n) (y % side n)) t) := by
    by_cases ev : x % 2 = 0
    · rw [ite_eq_left ev]
      simp only [before, px, ev, ite_true]
      rcases split_pred y (side n) hs with ⟨_, a, b⟩ | ⟨k, a, b⟩
      · simp only [pic, a, b]
      · simp only [pic, a, b, k]
        have := edge_north _ (ok (x / side n) (y / side n)) _ (ok (x / side n) (y / side n - 1)) rfl rfl rfl rfl _ _ t (colOf_at n (x % side n)) (by omega) t0 (by rw [hG]; exact t1)
        rw [hB] at this
        exact decide_eq_decide.2 this.symm
    · rw [ite_eq_right ev]
      simp only [before, px, ev, ite_false]
      rcases split_succ y (side n) hs with ⟨_, a, b⟩ | ⟨k, a, b⟩
      · simp only [pic, a, b]
      · simp only [pic, a, b, k]
        have := edge_south _ (ok (x / side n) (y / side n)) _ (ok (x / side n) (y / side n + 1)) rfl rfl rfl rfl _ _ t (colOf_at n (x % side n)) (by omega) t0 (by rw [hG]; exact t1)
        rw [hB] at this
        exact decide_eq_decide.2 this.symm
  have eo := ok (x / side n) (y / side n)
  have H := h_step _ eo _ _ _ _ t (rowOf_at n (y % side n)) (colOf_at n (x % side n)) hx0 (by rw [hB]; exact hx1) hy0 (by rw [hB]; exact hy1) t0 (by rw [hG]; exact t1)
  have V := v_step _ eo _ _ _ _ t (rowOf_at n (y % side n)) (colOf_at n (x % side n)) hx0 (by rw [hB]; exact hx1) hy0 (by rw [hB]; exact hy1) t0 (by rw [hG]; exact t1)
  have par : (x + y) % 2 = (x % side n + y % side n) % 2 := by omega
  show tileOut Full.out ((x + y) % 2 == 0) (dress (x % side n) (y % side n) _) _ _ = _
  rw [hin, vin, par, dress, tileOut_sw, out_dec]
  simp only [pic, dress]
  congr 1
  · exact decide_eq_decide.2 H.symm
  · exact decide_eq_decide.2 V.symm

/-- the tile at local place (lx, ly) of the pattern for state z -/
def patT (z : Fin n) (lx ly : Int) : Tile Full :=
  let bit := decide (stores (geometry n) z.val lx ly)
  ⟨dress lx ly (kindOf hn f (rowOf n ly) (colOf n lx)), bit, bit⟩

theorem pic_zero (hn2 : 2 ≤ n) (c : Config (Fin n)) (x y : Int) : pic hn f c 0 x y = patT hn f (c (x / side n) (y / side n)) (x % side n) (y % side n) := by
  classical
  have hs := side_pos n hn
  have ok := valid hn f hn2 (c (x / side n) (y / side n)) (c (x / side n - 1) (y / side n)) (c (x / side n + 1) (y / side n)) (c (x / side n) (y / side n - 1)) (c (x / side n) (y / side n + 1))
  have hB := geometry_B n hn
  have H := h_start _ ok _ _ _ (rowOf_at n (y % side n)) (Int.emod_nonneg x (Int.ne_of_gt hs)) (Int.lt_of_lt_of_le (Int.emod_lt_of_pos x hs) (Int.le_of_eq hB.symm))
  have V := v_start _ ok _ _ _ (colOf_at n (x % side n)) (Int.emod_nonneg y (Int.ne_of_gt hs)) (Int.lt_of_lt_of_le (Int.emod_lt_of_pos y hs) (Int.le_of_eq hB.symm))
  simp only [pic, patT]
  congr 1
  · exact decide_eq_decide.2 H
  · exact decide_eq_decide.2 V

theorem pic_end (hn2 : 2 ≤ n) (c : Config (Fin n)) (x y : Int) : pic hn f c (period n : Nat) x y = patT hn f ((VN f).step c (x / side n) (y / side n)) (x % side n) (y % side n) := by
  classical
  have hs := side_pos n hn
  have ok := valid hn f hn2 (c (x / side n) (y / side n)) (c (x / side n - 1) (y / side n)) (c (x / side n + 1) (y / side n)) (c (x / side n) (y / side n - 1)) (c (x / side n) (y / side n + 1))
  have hB := geometry_B n hn
  have hG := geometry_G n hn
  have H := h_end _ ok _ _ _ (rowOf_at n (y % side n)) (Int.emod_nonneg x (Int.ne_of_gt hs)) (Int.lt_of_lt_of_le (Int.emod_lt_of_pos x hs) (Int.le_of_eq hB.symm))
  have V := v_end _ ok _ _ _ (colOf_at n (x % side n)) (Int.emod_nonneg y (Int.ne_of_gt hs)) (Int.lt_of_lt_of_le (Int.emod_lt_of_pos y hs) (Int.le_of_eq hB.symm))
  rw [VN_step]
  simp only [pic, patT]
  rw [← hG]
  congr 1
  · exact decide_eq_decide.2 H
  · exact decide_eq_decide.2 V

theorem pic_run (hn2 : 2 ≤ n) (c : Config (Fin n)) : ∀ (k t : Nat), t + k ≤ period n → iter (Street Full.out).step k (quads (pic hn f c t)) = quads (pic hn f c ((t + k : Nat) : Int)) := by
  intro k
  induction k with
  | zero => intro t _; rfl
  | succ k ih =>
    intro t h
    simp only [iter]
    rw [quads_step, pic_step hn f hn2 c t (by omega) (by omega), show ((t : Int) + 1) = ((t + 1 : Nat) : Int) by omega, ih (t + 1) (by omega)]
    congr 3; omega

/-- The initial grouped block for a single target state. -/
def waveCode : Fin n → Int → Int → Quad Full := fun z i j a b => patT hn f z (2 * i + (if a then 1 else 0)) (2 * j + (if b then 1 else 0))

theorem waveRealizes (hn2 : 2 ≤ n) : 0 < (half n : Int) ∧ 0 < period n ∧
    BlockInjective (half n : Nat) (waveCode hn f) ∧
    ∀ c, iter (Street Full.out).step (period n) (enc (half n : Nat) (waveCode hn f) c) =
      enc (half n : Nat) (waveCode hn f) ((VN f).step c) := by
  let φ := waveCode hn f
  have hM : (0 : Int) < (half n : Nat) := by simp only [half]; omega
  have key : ∀ (g : Int → Int → Tile Full) (c : Config (Fin n)), (∀ x y, g x y = patT hn f (c (x / side n) (y / side n)) (x % side n) (y % side n)) → quads g = enc (half n : Nat) φ c := by
    intro g c h
    funext x y a b
    obtain ⟨a1, a2⟩ := quad_coord _ x hM a
    obtain ⟨b1, b2⟩ := quad_coord _ y hM b
    simp only [quads, h, enc, φ, waveCode, side, a1, a2, b1, b2]
  refine ⟨hM, by simp only [period]; omega, ?_, ?_⟩
  · intro s t h
    -- The state tile of s is in column 4 n - 1 - 2 s and row h + 2 s.
    obtain ⟨i, hi⟩ : ∃ i : Int, i = 2 * n - 1 - s.val := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j : Int, j = 4 * n + 2 * (n * (n * n) : Nat) - 2 + s.val := ⟨_, rfl⟩
    have := s.isLt; have := t.isLt
    have e := h i j (by omega) (by simp only [half]; omega) (by omega) (by simp only [half]; omega)
    have e := congrArg (fun q : Quad Full => (q true false).h) e
    simp only [waveCode, patT] at e
    have e := decide_eq_decide.1 e
    simp only [Bool.false_eq_true, ite_false, ite_true, stores,
      WaveGeometry.xZ, yStore, halfOps, geometry] at e
    exact Fin.ext (by omega)
  · intro c
    rw [← key (pic hn f c 0) c (pic_zero hn f hn2 c), ← key (pic hn f c (period n : Nat)) _ (pic_end hn f hn2 c)]
    have := pic_run hn f hn2 c (period n) 0 (by omega)
    simpa using this


include hn in
theorem street_vn_exact (hn2 : 2 ≤ n) :
    Runs (Street Full.out).step (VN f).step (half n : Nat) (period n) :=
  ⟨waveCode hn f, waveRealizes hn f hn2⟩

end

/-- Side and delay in the two-operation street automaton U. -/
theorem planar_vn_exact {n : Nat} (hn : 2 ≤ n)
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n) :
    Runs (Street Planar.out).step (VN f).step (13 * (half n : Int)) (21 * period n) :=
  blocks13_exact.trans (street_vn_exact (by omega) f hn)

theorem planar_binary_exact (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2) :
    Runs (Street Planar.out).step (VN f).step 572 3696 :=
  planar_vn_exact (by decide) f

/-- A clears even columns on an even row and B clears odd columns on an
odd row. Both use onlyA. Vetoes and joins also retain their port order. -/
private theorem omits (p : WaveProgram) (r : StRow) (c : StCol) (x y : Int)
    (hr : rowAt p.toWaveGeometry r y) (hc : colAt p.toWaveGeometry c x) :
    let k := dress x y (kindAt p r c)
    k ≠ .andA ∧ k ≠ .andB ∧ k ≠ .joinA ∧ k ≠ .vetoB ∧ k ≠ .onlyB := by
  cases r <;> cases c <;> simp only [kindAt, dress, beq_iff_eq] <;>
    (repeat' split) <;> simp [Full.sw]
  all_goals
    simp only [rowAt, colAt, xW, xZ, xO, xN, xT, xE, yEndA, yEndB, yB, yA,
      halfOps, sideOps] at hr hc
    omega

theorem wave_kinds {n : Nat} (hn : 0 < n)
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n) (z : Fin n) (x y : Int) :
    let k := (patT hn f z x y).kind
    k ≠ .andA ∧ k ≠ .andB ∧ k ≠ .joinA ∧ k ≠ .vetoB ∧ k ≠ .onlyB :=
  omits (programOf hn f) _ _ _ _ (rowOf_at n y) (colOf_at n x)

private def atXY (x y : Int) : Full :=
  (patT (n := 2) (by decide) (fun _ _ _ _ _ => 0) 0 x y).kind

/-- All eight remaining operations occur in the constant-zero binary layout. -/
theorem eight_examples :
    atXY 10 0 = .cross ∧ atXY 12 44 = .forkA ∧ atXY 51 44 = .forkB ∧
    atXY 7 47 = .joinB ∧ atXY 2 78 = .onlyA ∧ atXY 33 62 = .turnA ∧
    atXY 8 0 = .turnB ∧ atXY 33 49 = .vetoA := by
  decide +kernel

end CA.Compact
