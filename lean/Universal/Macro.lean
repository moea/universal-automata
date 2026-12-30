/-
The macrocell is a square of B x B operation sites that does the work of one cell of an automaton with n states and the von Neumann neighbourhood.
A state z lights both outputs at column 4 n − 1 − 2 z and row h + 2 + 2 z. Here h is half the side.
The first wave runs east or south and preserves t − x − y. The second runs west or north and preserves t + x + y.
In the first wave the states of the west neighbour, the cell itself and the north neighbour meet in a table with A rows. The row that fits turns north.
In the second wave it meets the states of the east and south neighbours in a table with N rows, which ends in the column of the new state. A round takes 2 B steps.
All turns from the first wave to the second are on the line x + y = B + 4 n + 1, half a square beyond the state tiles.
This file says where every pulse is at every time (hb, vb) and proves that this obeys the tiles, one tile and one step at a time (h_step, v_step).
At an incompatible column a veto suppresses the row while preserving the column.
Only one lane per bundle is live. The tests in hb refer to the observed lane,
whereas the choice of operation in kindAt depends only on the fixed table.
All positions are linear in n, A and N, so omega does the arithmetic.
-/
import Universal.Full
namespace CA

def Full.sw : Full → Full
  | .cross => .cross | .forkA => .forkB | .forkB => .forkA | .andA => .andB | .andB => .andA | .joinA => .joinB | .joinB => .joinA
  | .onlyA => .onlyB | .onlyB => .onlyA | .turnA => .turnB | .turnB => .turnA
  | .vetoA => .vetoB | .vetoB => .vetoA

theorem tileOut_sw (e : Bool) (k : Full) (h v : Bool) :
    tileOut Full.out e (if e then k else k.sw) h v = ⟨if e then k else k.sw, (Full.out k h v).1, (Full.out k h v).2⟩ := by
  cases e <;> cases k <;> cases h <;> cases v <;> rfl

/-- outputs along the row and along the column, for propositions -/
def outH : Full → Prop → Prop → Prop
  | .cross, P, _ | .forkA, P, _ | .andB, P, _ | .onlyA, P, _ => P
  | .forkB, _, Q | .turnA, _, Q => Q
  | .andA, P, Q => P ∧ Q
  | .joinA, P, Q => P ∨ Q
  | .joinB, _, _ | .onlyB, _, _ | .turnB, _, _ => False
  | .vetoA, P, Q => P ∧ ¬ Q
  | .vetoB, P, _ => P
def outV : Full → Prop → Prop → Prop
  | .cross, _, Q | .forkB, _, Q | .andA, _, Q | .onlyB, _, Q => Q
  | .forkA, P, _ | .turnB, P, _ => P
  | .andB, P, Q => P ∧ Q
  | .joinB, P, Q => P ∨ Q
  | .joinA, _, _ | .onlyA, _, _ | .turnA, _, _ => False
  | .vetoA, _, Q => Q
  | .vetoB, P, Q => Q ∧ ¬ P

/-- Rows with something on them. own z: the cell's own copy of state z steps east; st z: the row of the state tile of z; tabB q and tabA r: the rows of the two tables;
endB and endA: the columns of a table end here; we z: the copy for the west neighbour runs west; so z: the copy for the south neighbour steps east. -/
inductive StRow where
  | own (z : Int) | st (z : Int) | endB | tabB (q : Int) | tabA (r : Int) | endA | we (z : Int) | so (z : Int) | other
/-- Columns with something on them. cW, cO, cN: the states of the west neighbour, the cell and the north neighbour come down these, through the first table;
cOut z: the column of the state tile of z; cD z: the copy of state z for the south and west neighbours comes down; cT r: row r of the first table turns north;
cE, cS: the states of the east and south neighbours come up these, through the second table. -/
inductive StCol where
  | cW (w : Int) | cOut (z : Int) | cO (o : Int) | cD (z : Int) | cN (u : Int) | cT (r : Int) | cE (w : Int) | cS (d : Int) | other

/-- Dimensions of a square before fixing a transition table. In the cubic
layout each of the two row counts A and N is n³. -/
structure WaveGeometry where
  n : Int
  A : Int
  N : Int

namespace WaveGeometry

variable (g : WaveGeometry)

/-- Half-side and side are measured in operations. G counts operation ticks per round. -/
def h : Int := 2 + 8 * g.n + 2 * g.A + 2 * g.N
def B : Int := 4 + 16 * g.n + 4 * g.A + 4 * g.N
def G : Int := 8 + 32 * g.n + 8 * g.A + 8 * g.N

/-- The storage diagonal is x + y = sigma. -/
def sigma : Int := g.h + 4 * g.n + 1

-- Columns in the order of the wiring table, west to east.
def xW (w : Int) := 2 + 2 * w
def xZ (z : Int) := 4 * g.n - 1 - 2 * z
def xO (o : Int) := 4 * g.n + 2 * o
def xD (z : Int) := 6 * g.n + 2 + 2 * z
def xN (u : Int) := 8 * g.n + 2 + 2 * u
def xT (r : Int) := 10 * g.n + 2 * g.A + 1 - 2 * r
def xE (w : Int) := g.h + 2 * g.n - 1 - 2 * w
def xS (d : Int) := g.h + 4 * g.n - 1 - 2 * d

-- Rows in the order of the wiring table, north to south.
def yOwn (z : Int) := 2 + 2 * z
def yStore (z : Int) := g.h + 2 + 2 * z
def yEndB := g.h + 2 * g.n + 2
def yB (q : Int) := g.h + 2 * g.n + 3 + 2 * q
def yA (r : Int) := g.h + 2 * g.n + 2 * g.N + 2 + 2 * r
def yEndA := g.B - 6 * g.n
def yWest (z : Int) := g.B - 2 * g.n - 1 - 2 * z
def ySouth (z : Int) := g.B - 2 * g.n + 2 * z

end WaveGeometry
open WaveGeometry

/-- The one storage site for symbol z, where both outputs are on. -/
def WaveGeometry.stores (g : WaveGeometry) (z x y : Int) : Prop :=
  x = g.xZ z ∧ y = g.yStore z

instance (g : WaveGeometry) (z x y : Int) : Decidable (g.stores z x y) := by
  unfold WaveGeometry.stores
  infer_instance

/-- The fixed tables. Row r of A stands for aW r, aO r and aN r.
Row q of B stands for bE q, bS q and the candidate output F q.
An active column r vetoes candidate q when label q r differs from F q. -/
structure WaveProgram extends WaveGeometry where
  aW : Int → Int
  aO : Int → Int
  aN : Int → Int
  label : Int → Int → Int
  bE : Int → Int
  bS : Int → Int
  F : Int → Int

/-- One evaluation of the program. Only the pulse histories use these
five observed states, the new state and the two winning row numbers. -/
structure Env extends WaveProgram where
  zO : Int
  zW : Int
  zE : Int
  zN : Int
  zS : Int
  z' : Int
  rhoA : Int
  rhoB : Int

structure WaveProgram.Valid (p : WaveProgram) : Prop where
  digA : ∀ r, 0 ≤ r → r < p.A → 0 ≤ p.aW r ∧ p.aW r < p.n ∧ 0 ≤ p.aO r ∧ p.aO r < p.n ∧ 0 ≤ p.aN r ∧ p.aN r < p.n
  digB : ∀ q, 0 ≤ q → q < p.N → 0 ≤ p.bE q ∧ p.bE q < p.n ∧ 0 ≤ p.bS q ∧ p.bS q < p.n ∧ 0 ≤ p.F q ∧ p.F q < p.n
  /-- The second table is at least as high as a group of columns is wide. -/
  big : p.n ≤ p.N

/-- The selected rows are exactly the rows that fit this neighbourhood. -/
structure Env.Ok (e : Env) : Prop extends e.toWaveProgram.Valid where
  rhoA0 : 0 ≤ e.rhoA
  rhoA1 : e.rhoA < e.A
  rhoB0 : 0 ≤ e.rhoB
  rhoB1 : e.rhoB < e.N
  fitsA : e.aW e.rhoA = e.zW ∧ e.aO e.rhoA = e.zO ∧ e.aN e.rhoA = e.zN
  onlyA : ∀ r, 0 ≤ r → r < e.A → e.aW r = e.zW → e.aO r = e.zO → e.aN r = e.zN → r = e.rhoA
  fitsB : e.label e.rhoB e.rhoA = e.F e.rhoB ∧ e.bE e.rhoB = e.zE ∧ e.bS e.rhoB = e.zS ∧ e.F e.rhoB = e.z'
  onlyB : ∀ q, 0 ≤ q → q < e.N → e.label q e.rhoA = e.F q → e.bE q = e.zE → e.bS q = e.zS → q = e.rhoB

variable (g : WaveGeometry)

def StRow.At : StRow → Int → Prop
  | .own z, y => y = yOwn z ∧ 0 ≤ z ∧ z < g.n
  | .st z, y => y = g.yStore z ∧ 0 ≤ z ∧ z < g.n
  | .endB, y => y = g.yEndB
  | .tabB q, y => y = g.yB q ∧ 0 ≤ q ∧ q < g.N
  | .tabA r, y => y = g.yA r ∧ 0 ≤ r ∧ r < g.A
  | .endA, y => y = g.yEndA
  | .we z, y => y = g.yWest z ∧ 0 ≤ z ∧ z < g.n
  | .so z, y => y = g.ySouth z ∧ 0 ≤ z ∧ z < g.n
  | .other, y =>
      ¬ (2 ≤ y ∧ y ≤ 2 * g.n ∧ y % 2 = 0) ∧  -- Own
      ¬ (g.h + 2 ≤ y ∧ y ≤ g.h + 2 * g.n + 2 ∧ y % 2 = 0) ∧  -- Store and Clear B
      ¬ (g.h + 2 * g.n + 3 ≤ y ∧ y ≤ g.h + 2 * g.n + 1 + 2 * g.N ∧ y % 2 = 1) ∧  -- B
      ¬ (g.h + 2 * g.n + 2 * g.N + 2 ≤ y ∧ y ≤ g.B - 6 * g.n ∧ y % 2 = 0) ∧  -- A and Clear A
      ¬ (g.B - 4 * g.n + 1 ≤ y ∧ y ≤ g.B - 2 * g.n - 1 ∧ y % 2 = 1) ∧  -- West
      ¬ (g.B - 2 * g.n ≤ y ∧ y ≤ g.B - 2 ∧ y % 2 = 0)  -- South

def StCol.At : StCol → Int → Prop
  | .cW w, x => x = xW w ∧ 0 ≤ w ∧ w < g.n
  | .cOut z, x => x = g.xZ z ∧ 0 ≤ z ∧ z < g.n
  | .cO o, x => x = g.xO o ∧ 0 ≤ o ∧ o < g.n
  | .cD z, x => x = g.xD z ∧ 0 ≤ z ∧ z < g.n
  | .cN u, x => x = g.xN u ∧ 0 ≤ u ∧ u < g.n
  | .cT r, x => x = g.xT r ∧ 0 ≤ r ∧ r < g.A
  | .cE w, x => x = g.xE w ∧ 0 ≤ w ∧ w < g.n
  | .cS d, x => x = g.xS d ∧ 0 ≤ d ∧ d < g.n
  | .other, x =>
      ¬ (2 ≤ x ∧ x ≤ 2 * g.n ∧ x % 2 = 0) ∧  -- W
      ¬ (2 * g.n + 1 ≤ x ∧ x ≤ 4 * g.n - 1 ∧ x % 2 = 1) ∧  -- Z
      ¬ (4 * g.n ≤ x ∧ x ≤ 6 * g.n - 2 ∧ x % 2 = 0) ∧  -- O
      ¬ (6 * g.n + 2 ≤ x ∧ x ≤ 10 * g.n ∧ x % 2 = 0) ∧  -- D and N
      ¬ (10 * g.n + 3 ≤ x ∧ x ≤ 10 * g.n + 2 * g.A + 1 ∧ x % 2 = 1) ∧  -- T
      ¬ (g.h + 1 ≤ x ∧ x ≤ g.h + 4 * g.n - 1 ∧ x % 2 = 1)  -- E and S

/-- The operation at a row and column, with the horizontal input on port A.
Only the fixed program is available here. -/
def kindAt (p : WaveProgram) : StRow → StCol → Full
  | .own z, .cOut z' => if z = z' then .turnA else .cross
  | .own z, .cO z' => if z = z' then .turnB else .cross
  | .st z, .cW z' => if z = z' then .turnB else .cross
  | .st z, .cOut z' => if z = z' then .forkB else .cross
  | .st z, .cD z' => if z = z' then .forkA else .cross
  | .st z, .cS z' => if z = z' then .forkA else .cross
  | .endB, .cT _ | .endB, .cE _ => .onlyA
  | .tabB q, .cS d => if d = p.bS q then .forkB else .cross
  | .tabB q, .cE w => if w = p.bE q then .cross else .vetoA
  | .tabB q, .cT r => if p.label q r = p.F q then .cross else .vetoA
  | .tabB q, .cOut z => if z = p.F q then .joinB else .cross
  | .tabA r, .cW w => if w = p.aW r then .forkB else .cross
  | .tabA r, .cO o => if o = p.aO r then .cross else .vetoA
  | .tabA r, .cN u => if u = p.aN r then .cross else .vetoA
  | .tabA r, .cT r' => if r = r' then .turnB else .cross
  | .endA, .cW _ | .endA, .cO _ | .endA, .cN _ => .onlyA
  | .we z, .cD z' => if z = z' then .forkB else .cross
  | .we z, .cE z' => if z = z' then .turnB else .cross
  | .so z, .cD z' => if z = z' then .turnA else .cross
  | .so z, .cN z' => if z = z' then .turnB else .cross
  | _, _ => .cross

variable (e : Env)

/-- Pulse leaving column x along this row at time t. The range −1 ≤ x ≤ B
also covers incoming pulses from neighbouring squares. Eastbound legs
preserve t − x − y, westbound legs preserve t + x + y. -/
def hb : StRow → Int → Int → Prop
  | .own z, x, t => z = e.zO ∧ e.xZ z ≤ x ∧ x < e.xO z ∧
      t - x - yOwn z = e.B - e.sigma
  | .st z, x, t =>
      (z = e.zO ∧ e.xZ z ≤ x ∧ t - x - e.yStore z = -e.sigma) ∨
      (z = e.zW ∧ x < xW z ∧ t - x - e.yStore z = e.B - e.sigma) ∨
      (z = e.z' ∧ e.xZ z ≤ x ∧ t - x - e.yStore z = e.G - e.sigma)
  | .tabB q, x, t => e.xZ (e.F q) < x ∧ x ≤ e.xS (e.bS q) ∧
      t + x + e.yB q = e.G + e.sigma ∧ e.zS = e.bS q ∧
      (x ≤ e.xE e.zE → e.zE = e.bE q) ∧
      (x ≤ e.xT e.rhoA → e.label q e.rhoA = e.F q)
  | .tabA r, x, t => xW (e.aW r) ≤ x ∧ x < e.xT r ∧
      t - x - e.yA r = e.B - e.sigma ∧ e.zW = e.aW r ∧
      (e.xO e.zO ≤ x → e.zO = e.aO r) ∧ (e.xN e.zN ≤ x → e.zN = e.aN r)
  | .we z, x, t =>
      (z = e.zO ∧ x ≤ e.xD z ∧ t + x + e.yWest z = e.B + e.sigma) ∨
      (z = e.zE ∧ e.xE z < x ∧ t + x + e.yWest z = e.G + e.sigma)
  | .so z, x, t => z = e.zO ∧ e.xD z ≤ x ∧ x < e.xN z ∧
      t - x - e.ySouth z = -e.sigma
  | .endB, _, _ | .endA, _, _ | .other, _, _ => False

/-- Pulse leaving row y along this column. Southbound legs preserve
t − x − y, northbound legs preserve t + x + y. -/
def vb : StCol → Int → Int → Prop
  | .cW w, y, t => w = e.zW ∧ e.yStore w ≤ y ∧ y < e.yEndA ∧
      t - xW w - y = e.B - e.sigma
  | .cOut z, y, t =>
      (z = e.zO ∧ yOwn z < y ∧ y ≤ e.yStore z ∧ t + e.xZ z + y = e.sigma) ∨
      (z = e.z' ∧ y ≤ e.yB e.rhoB ∧ t + e.xZ z + y = e.G + e.sigma)
  | .cO o, y, t => o = e.zO ∧ yOwn o ≤ y ∧ y < e.yEndA ∧
      t - e.xO o - y = e.B - e.sigma
  | .cD z, y, t => z = e.zO ∧ e.yStore z ≤ y ∧ y < e.ySouth z ∧
      t - e.xD z - y = -e.sigma
  | .cN u, y, t =>
      (u = e.zO ∧ e.ySouth u ≤ y ∧ t - e.xN u - y = -e.sigma) ∨
      (u = e.zN ∧ y < e.yEndA ∧ t - e.xN u - y = e.B - e.sigma)
  | .cT r, y, t => r = e.rhoA ∧ e.yEndB < y ∧ y ≤ e.yA r ∧
      t + e.xT r + y = e.G + e.sigma
  | .cE w, y, t => w = e.zE ∧ e.yEndB < y ∧ y ≤ e.yWest w ∧
      t + e.xE w + y = e.G + e.sigma
  | .cS d, y, t =>
      (d = e.zO ∧ y ≤ e.yStore d ∧ t + e.xS d + y = e.B + e.sigma) ∨
      (d = e.zS ∧ e.yStore d < y ∧ t + e.xS d + y = e.G + e.sigma)
  | .other, _, _ => False

/-- where the input comes from: even rows run east, even columns run south -/
def before (c p : Int) : Int := if c % 2 = 0 then p - 1 else p + 1

/-- Row and column classification uses the dimensions alone. -/
def classifyRow (y : Int) : { r : StRow // r.At g y } :=
  if h1 : 2 ≤ y ∧ y ≤ 2 * g.n ∧ y % 2 = 0 then
    ⟨.own ((y - 2) / 2), by simp only [StRow.At, yOwn]; omega⟩
  else if h2 : g.h + 2 ≤ y ∧ y ≤ g.h + 2 * g.n + 2 ∧ y % 2 = 0 then
    if h2' : y = g.h + 2 * g.n + 2 then ⟨.endB, h2'⟩ else
    ⟨.st ((y - g.h - 2) / 2), by simp only [StRow.At, yStore, WaveGeometry.h] at *; omega⟩
  else if h3 : g.h + 2 * g.n + 3 ≤ y ∧ y ≤ g.h + 2 * g.n + 1 + 2 * g.N ∧ y % 2 = 1 then
    ⟨.tabB ((y - g.h - 2 * g.n - 3) / 2), by simp only [StRow.At, yB, WaveGeometry.h] at *; omega⟩
  else if h4 : g.h + 2 * g.n + 2 * g.N + 2 ≤ y ∧ y ≤ g.B - 6 * g.n ∧ y % 2 = 0 then
    if h4' : y = g.B - 6 * g.n then ⟨.endA, h4'⟩ else
    ⟨.tabA ((y - g.h - 2 * g.n - 2 * g.N - 2) / 2), by simp only [StRow.At, yA, WaveGeometry.h, WaveGeometry.B] at *; omega⟩
  else if h5 : g.B - 4 * g.n + 1 ≤ y ∧ y ≤ g.B - 2 * g.n - 1 ∧ y % 2 = 1 then
    ⟨.we ((g.B - 2 * g.n - 1 - y) / 2), by simp only [StRow.At, yWest, WaveGeometry.B] at *; omega⟩
  else if h6 : g.B - 2 * g.n ≤ y ∧ y ≤ g.B - 2 ∧ y % 2 = 0 then
    ⟨.so ((y - g.B + 2 * g.n) / 2), by simp only [StRow.At, ySouth, WaveGeometry.B] at *; omega⟩
  else ⟨.other, ⟨h1, h2, h3, h4, h5, h6⟩⟩

def classifyCol (x : Int) : { c : StCol // c.At g x } :=
  if h1 : 2 ≤ x ∧ x ≤ 2 * g.n ∧ x % 2 = 0 then
    ⟨.cW ((x - 2) / 2), by simp only [StCol.At, xW]; omega⟩
  else if h2 : 2 * g.n + 1 ≤ x ∧ x ≤ 4 * g.n - 1 ∧ x % 2 = 1 then
    ⟨.cOut ((4 * g.n - 1 - x) / 2), by simp only [StCol.At, xZ]; omega⟩
  else if h3 : 4 * g.n ≤ x ∧ x ≤ 6 * g.n - 2 ∧ x % 2 = 0 then
    ⟨.cO ((x - 4 * g.n) / 2), by simp only [StCol.At, xO]; omega⟩
  else if h4 : 6 * g.n + 2 ≤ x ∧ x ≤ 10 * g.n ∧ x % 2 = 0 then
    if h4' : x ≤ 8 * g.n then ⟨.cD ((x - 6 * g.n - 2) / 2), by simp only [StCol.At, xD]; omega⟩ else
    ⟨.cN ((x - 8 * g.n - 2) / 2), by simp only [StCol.At, xN]; omega⟩
  else if h5 : 10 * g.n + 3 ≤ x ∧ x ≤ 10 * g.n + 2 * g.A + 1 ∧ x % 2 = 1 then
    ⟨.cT ((10 * g.n + 2 * g.A + 1 - x) / 2), by simp only [StCol.At, xT]; omega⟩
  else if h6 : g.h + 1 ≤ x ∧ x ≤ g.h + 4 * g.n - 1 ∧ x % 2 = 1 then
    if h6' : x ≤ g.h + 2 * g.n - 1 then ⟨.cE ((g.h + 2 * g.n - 1 - x) / 2), by simp only [StCol.At, xE, WaveGeometry.h] at *; omega⟩ else
    ⟨.cS ((g.h + 4 * g.n - 1 - x) / 2), by simp only [StCol.At, xS, WaveGeometry.h] at *; omega⟩
  else ⟨.other, ⟨h1, h2, h3, h4, h5, h6⟩⟩

theorem row_total (y : Int) : ∃ r : StRow, r.At g y :=
  ⟨(classifyRow g y).val, (classifyRow g y).property⟩

theorem col_total (x : Int) : ∃ c : StCol, c.At g x :=
  ⟨(classifyCol g x).val, (classifyCol g x).property⟩

/-- facts about the tables that omega needs, for one row of the first table and for one row of the second -/
theorem Env.Ok.rowA {e : Env} (ok : e.Ok) (r : Int) (h0 : 0 ≤ r) (h1 : r < e.A) :
    (0 ≤ e.aW r ∧ e.aW r < e.n ∧ 0 ≤ e.aO r ∧ e.aO r < e.n ∧ 0 ≤ e.aN r ∧ e.aN r < e.n) ∧
    ((e.aW r = e.zW ∧ e.aO r = e.zO ∧ e.aN r = e.zN) → r = e.rhoA) ∧
    (r = e.rhoA → e.aW r = e.zW ∧ e.aO r = e.zO ∧ e.aN r = e.zN) :=
  ⟨ok.digA r h0 h1, fun h => ok.onlyA r h0 h1 h.1 h.2.1 h.2.2, fun h => by subst h; exact ok.fitsA⟩

theorem Env.Ok.rowB {e : Env} (ok : e.Ok) (q : Int) (h0 : 0 ≤ q) (h1 : q < e.N) :
    (0 ≤ e.bE q ∧ e.bE q < e.n ∧ 0 ≤ e.bS q ∧ e.bS q < e.n ∧ 0 ≤ e.F q ∧ e.F q < e.n) ∧
    ((e.label q e.rhoA = e.F q ∧ e.bE q = e.zE ∧ e.bS q = e.zS) → q = e.rhoB) ∧
    (q = e.rhoB → e.label q e.rhoA = e.F q ∧ e.bE q = e.zE ∧ e.bS q = e.zS ∧ e.F q = e.z') :=
  ⟨ok.digB q h0 h1, fun h => ok.onlyB q h0 h1 h.1 h.2.1 h.2.2, fun h => by subst h; exact ok.fitsB⟩

/-- the present states and the new one are states, the rows that fit are rows, and the second table is not smaller than n -/
theorem Env.Ok.states {e : Env} (ok : e.Ok) : (0 ≤ e.zO ∧ e.zO < e.n) ∧ (0 ≤ e.zW ∧ e.zW < e.n) ∧ (0 ≤ e.zE ∧ e.zE < e.n) ∧ (0 ≤ e.zN ∧ e.zN < e.n) ∧ (0 ≤ e.zS ∧ e.zS < e.n) ∧ (0 ≤ e.z' ∧ e.z' < e.n) ∧
    (0 ≤ e.rhoA ∧ e.rhoA < e.A) ∧ (0 ≤ e.rhoB ∧ e.rhoB < e.N) ∧ e.n ≤ e.N := by
  have hA := ok.digA _ ok.rhoA0 ok.rhoA1
  have hB := ok.digB _ ok.rhoB0 ok.rhoB1
  obtain ⟨a, b, c⟩ := ok.fitsA
  obtain ⟨_, d, f, g⟩ := ok.fitsB
  have := ok.rhoA0; have := ok.rhoA1; have := ok.rhoB0; have := ok.rhoB1; have := ok.big
  rw [a, b, c] at hA; rw [d, f, g] at hB; omega

/-- Coordinates at which a pulse can be turned, copied, stopped or vetoed. -/
def rowSpecial : StRow → Int → Prop
  | .own z, x => x = e.xZ z ∨ x = e.xO z
  | .st z, x => x = xW z ∨ x = e.xZ z
  | .tabB q, x => x = e.xZ (e.F q) ∨ x = e.xS (e.bS q) ∨ x = e.xE e.zE ∨ x = e.xT e.rhoA
  | .tabA r, x => x = xW (e.aW r) ∨ x = e.xO e.zO ∨ x = e.xN e.zN ∨ x = e.xT r
  | .we z, x => x = e.xD z ∨ x = e.xE z
  | .so z, x => x = e.xD z ∨ x = e.xN z
  | .endB, _ | .endA, _ | .other, _ => False

def colSpecial : StCol → Int → Prop
  | .cW w, y => y = e.yStore w ∨ y = e.yEndA
  | .cOut z, y => y = yOwn z ∨ y = e.yB e.rhoB
  | .cO o, y => y = yOwn o ∨ y = e.yEndA
  | .cD z, y => y = e.yStore z ∨ y = e.ySouth z
  | .cN u, y => y = e.ySouth u ∨ y = e.yEndA
  | .cT r, y => y = e.yEndB ∨ y = e.yA r
  | .cE w, y => y = e.yEndB ∨ y = e.yWest w
  | .cS d, y => y = e.yStore d
  | .other, _ => False

local macro "tiles" : tactic => `(tactic|
  (simp only [hb, vb, kindAt, outH, outV, rowSpecial, colSpecial, StRow.At, StCol.At,
    xW, xZ, xO, xD, xN, xT, xE, xS, yOwn, yStore, yEndB, yB, yA, yEndA, yWest, ySouth,
    WaveGeometry.stores, WaveGeometry.sigma, WaveGeometry.h, WaveGeometry.B, WaveGeometry.G, before] at *
   (try simp only [iff_false, false_iff, not_false_eq_true, true_and])
   (try omega)))

set_option maxHeartbeats 600000 in
/-- **Away from these tiles a pulse runs straight on.** -/
theorem hb_shift (r : StRow) (x y t : Int) (hr : r.At e.toWaveGeometry y) (h : ¬ rowSpecial e r x) : hb e r x (t + 1) ↔ hb e r (before y x) t := by
  cases r <;> tiles
theorem vb_shift (c : StCol) (x y t : Int) (hc : c.At e.toWaveGeometry x) (t0 : 0 ≤ t) (h : ¬ colSpecial e c y) : vb e c y (t + 1) ↔ vb e c (before x y) t := by
  cases c <;> tiles

/-- At the end of A row r, the row has passed all its tests precisely
when it can start the northbound pulse in column T r. -/
private theorem turn_to_T (ok : e.Ok) (r x y t : Int)
    (hr : (StRow.tabA r).At e.toWaveGeometry y) (hc : (StCol.cT r).At e.toWaveGeometry x) :
    vb e (.cT r) y (t + 1) ↔ hb e (.tabA r) (before y x) t := by
  have s := ok.states
  have fit := ok.rowA r hr.2.1 hr.2.2
  clear ok
  tiles

/-- In B, only the active column T rhoA can veto a candidate.
The test operation itself depends only on the fixed program. -/
private theorem test_at_T (ok : e.Ok) (q r x y t : Int)
    (hr : (StRow.tabB q).At e.toWaveGeometry y) (hc : (StCol.cT r).At e.toWaveGeometry x) :
    hb e (.tabB q) x (t + 1) ↔
      outH (kindAt e.toWaveProgram (.tabB q) (.cT r))
        (hb e (.tabB q) (before y x) t) (vb e (.cT r) (before x y) t) := by
  have s := ok.states
  have digits := (ok.rowB q hr.2.1 hr.2.2).1
  clear ok
  by_cases h : r = e.rhoA
  · subst r
    simp only [kindAt]; split <;> tiles
  · simp only [kindAt]; split <;> tiles

set_option maxHeartbeats 600000 in
/-- The join at the end of B row q accepts its winning pulse or passes
one from a winning row farther south on the same output column. -/
private theorem join_at_Z (ok : e.Ok) (q z x y t : Int) (hz : z = e.F q)
    (hr : (StRow.tabB q).At e.toWaveGeometry y) (hc : (StCol.cOut z).At e.toWaveGeometry x) :
    vb e (.cOut z) y (t + 1) ↔
      hb e (.tabB q) (before y x) t ∨ vb e (.cOut z) (before x y) t := by
  have s := ok.states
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
theorem h_step (ok : e.Ok) (r : StRow) (c : StCol) (x y t : Int) (hr : r.At e.toWaveGeometry y) (hc : c.At e.toWaveGeometry x) (x0 : 0 ≤ x) (x1 : x < e.B) (y0 : 0 ≤ y) (y1 : y < e.B) (t0 : 0 ≤ t) (t1 : t < e.G) :
    hb e r x (t + 1) ↔ outH (kindAt e.toWaveProgram r c) (hb e r (before y x) t) (vb e c (before x y) t) := by
  have s := ok.states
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
theorem v_step (ok : e.Ok) (r : StRow) (c : StCol) (x y t : Int) (hr : r.At e.toWaveGeometry y) (hc : c.At e.toWaveGeometry x) (x0 : 0 ≤ x) (x1 : x < e.B) (y0 : 0 ≤ y) (y1 : y < e.B) (t0 : 0 ≤ t) (t1 : t < e.G) :
    vb e c y (t + 1) ↔ outV (kindAt e.toWaveProgram r c) (hb e r (before y x) t) (vb e c (before x y) t) := by
  have s := ok.states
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
private theorem storage_frames (ok : e.Ok) (z x y : Int)
    (hr : (StRow.st z).At e.toWaveGeometry y) (x0 : 0 ≤ x) (x1 : x < e.B) :
    (hb e (.st z) x 0 ↔ e.stores e.zO x y) ∧
    (hb e (.st z) x e.G ↔ e.stores e.z' x y) := by
  have hA := ok.rhoA0
  have hA' := ok.rhoA1
  have hN := ok.big
  simp only [StRow.At, hb, WaveGeometry.stores, xW, xZ, yStore, sigma, WaveGeometry.h,
    WaveGeometry.B, WaveGeometry.G] at hr x1 ⊢
  omega

theorem h_start (ok : e.Ok) (r : StRow) (x y : Int) (hr : r.At e.toWaveGeometry y) (x0 : 0 ≤ x) (x1 : x < e.B) : hb e r x 0 ↔ e.stores e.zO x y := by
  have s := ok.states
  cases r with
  | st z => exact (storage_frames e ok z x y hr x0 x1).1
  | tabA r => have ho := ok.rowA r hr.2.1 hr.2.2; clear ok; tiles
  | tabB q => have ho := ok.rowB q hr.2.1 hr.2.2; clear ok; tiles
  | _ => clear ok; tiles

theorem h_end (ok : e.Ok) (r : StRow) (x y : Int) (hr : r.At e.toWaveGeometry y) (x0 : 0 ≤ x) (x1 : x < e.B) : hb e r x e.G ↔ e.stores e.z' x y := by
  have s := ok.states
  cases r with
  | st z => exact (storage_frames e ok z x y hr x0 x1).2
  | tabA r => have ho := ok.rowA r hr.2.1 hr.2.2; clear ok; tiles
  | tabB q => have ho := ok.rowB q hr.2.1 hr.2.2; clear ok; tiles
  | _ => clear ok; tiles

theorem v_start (ok : e.Ok) (c : StCol) (x y : Int) (hc : c.At e.toWaveGeometry x) (y0 : 0 ≤ y) (y1 : y < e.B) : vb e c y 0 ↔ e.stores e.zO x y := by
  have s := ok.states
  clear ok
  cases c <;> tiles

theorem v_end (ok : e.Ok) (c : StCol) (x y : Int) (hc : c.At e.toWaveGeometry x) (y0 : 0 ≤ y) (y1 : y < e.B) : vb e c y e.G ↔ e.stores e.z' x y := by
  have s := ok.states
  clear ok
  cases c <;> tiles

/-- What a square expects from its neighbours is what they show. -/
theorem edge_west (ok : e.Ok) (w : Env) (okw : w.Ok) (hn : w.n = e.n) (hA : w.A = e.A) (hN : w.N = e.N) (hz : w.zO = e.zW) (r : StRow) (y t : Int) (hr : r.At e.toWaveGeometry y) (even : y % 2 = 0) (t0 : 0 ≤ t) (t1 : t < e.G) :
    hb e r (-1) t ↔ hb w r (e.B - 1) t := by
  have s1 := ok.states; have s2 := okw.states
  cases r with
  | tabA r =>
    have a := (ok.rowA r hr.2.1 hr.2.2).1
    have b := (okw.rowA r hr.2.1 (by rw [hA]; exact hr.2.2)).1
    clear ok okw
    tiles
  | _ => clear ok okw; tiles

theorem edge_east (ok : e.Ok) (w : Env) (okw : w.Ok) (hn : w.n = e.n) (hA : w.A = e.A) (hN : w.N = e.N) (hz : w.zO = e.zE) (r : StRow) (y t : Int) (hr : r.At e.toWaveGeometry y) (odd : y % 2 = 1) (t0 : 0 ≤ t) (t1 : t < e.G) :
    hb e r e.B t ↔ hb w r 0 t := by
  have s1 := ok.states; have s2 := okw.states
  cases r with
  | tabB q =>
    have a := (ok.rowB q hr.2.1 hr.2.2).1
    have b := (okw.rowB q hr.2.1 (by rw [hN]; exact hr.2.2)).1
    clear ok okw
    tiles
  | _ => clear ok okw; tiles

theorem edge_north (ok : e.Ok) (w : Env) (okw : w.Ok) (hn : w.n = e.n) (hA : w.A = e.A) (hN : w.N = e.N) (hz : w.zO = e.zN) (c : StCol) (x t : Int) (hc : c.At e.toWaveGeometry x) (even : x % 2 = 0) (t0 : 0 ≤ t) (t1 : t < e.G) :
    vb e c (-1) t ↔ vb w c (e.B - 1) t := by
  have s1 := ok.states; have s2 := okw.states
  clear ok okw
  cases c <;> tiles

/-- At the south edge the incoming S pulse has the southern symbol.
Changing coordinates from y = B to y = 0 subtracts one side from its time sum. -/
private theorem south_lane (w : Env) (hn : w.n = e.n) (hA : w.A = e.A) (hN : w.N = e.N)
    (hz : w.zO = e.zS) (d t : Int) (hd : 0 ≤ d ∧ d < e.n)
    (ha : 0 ≤ e.A) (hnonneg : 0 ≤ e.N) :
    vb e (.cS d) e.B t ↔ vb w (.cS d) 0 t := by
  simp only [vb, xS, yStore, WaveGeometry.G, sigma, WaveGeometry.h, WaveGeometry.B, hn, hA, hN, hz]
  omega

theorem edge_south (ok : e.Ok) (w : Env) (okw : w.Ok) (hn : w.n = e.n) (hA : w.A = e.A) (hN : w.N = e.N) (hz : w.zO = e.zS) (c : StCol) (x t : Int) (hc : c.At e.toWaveGeometry x) (odd : x % 2 = 1) (t0 : 0 ≤ t) (t1 : t < e.G) :
    vb e c e.B t ↔ vb w c 0 t := by
  cases c with
  | cS d =>
    exact south_lane e w hn hA hN hz d t hc.2
      (Int.le_trans ok.rhoA0 (Int.le_of_lt ok.rhoA1)) (Int.le_trans ok.rhoB0 (Int.le_of_lt ok.rhoB1))
  | _ =>
    have s1 := ok.states
    have s2 := okw.states
    clear ok okw
    tiles

#print axioms h_step
#print axioms v_step
end CA
