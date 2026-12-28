/-
The macrocell: a square of B x B street tiles that does the work of one cell of an automaton with n states and the von Neumann neighbourhood.
A state z is a place: the state tile, in column 4 n - 1 - 2 z and row h + 2 + 2 z, shows both its bits. Here h is half the side.
Pulses that run east or south are the first wave: for them t - x - y does not change. Pulses that run west or north are the second wave: for them t + x + y does not change.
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

/-- The tables and what this square sees. Row r of the first table stands for the states aW r, aO r, aN r. Row q of the second stands for east bE q, south bS q and candidate output F q.
At column r a vertical pulse kills that candidate if label q r differs from F q. zO .. zS are the present states, rhoA and rhoB the rows that fit, z' the new state. -/
structure Env where
  n : Int
  A : Int
  N : Int
  aW : Int → Int
  aO : Int → Int
  aN : Int → Int
  label : Int → Int → Int
  bE : Int → Int
  bS : Int → Int
  F : Int → Int
  zO : Int
  zW : Int
  zE : Int
  zN : Int
  zS : Int
  z' : Int
  rhoA : Int
  rhoB : Int

structure Env.Ok (e : Env) : Prop where
  digA : ∀ r, 0 ≤ r → r < e.A → 0 ≤ e.aW r ∧ e.aW r < e.n ∧ 0 ≤ e.aO r ∧ e.aO r < e.n ∧ 0 ≤ e.aN r ∧ e.aN r < e.n
  digB : ∀ q, 0 ≤ q → q < e.N → 0 ≤ e.bE q ∧ e.bE q < e.n ∧ 0 ≤ e.bS q ∧ e.bS q < e.n ∧ 0 ≤ e.F q ∧ e.F q < e.n
  rhoA0 : 0 ≤ e.rhoA
  rhoA1 : e.rhoA < e.A
  rhoB0 : 0 ≤ e.rhoB
  rhoB1 : e.rhoB < e.N
  fitsA : e.aW e.rhoA = e.zW ∧ e.aO e.rhoA = e.zO ∧ e.aN e.rhoA = e.zN
  onlyA : ∀ r, 0 ≤ r → r < e.A → e.aW r = e.zW → e.aO r = e.zO → e.aN r = e.zN → r = e.rhoA
  fitsB : e.label e.rhoB e.rhoA = e.F e.rhoB ∧ e.bE e.rhoB = e.zE ∧ e.bS e.rhoB = e.zS ∧ e.F e.rhoB = e.z'
  onlyB : ∀ q, 0 ≤ q → q < e.N → e.label q e.rhoA = e.F q → e.bE q = e.zE → e.bS q = e.zS → q = e.rhoB
  /-- the second table is at least as high as a group of columns is wide -/
  big : e.n ≤ e.N

variable (e : Env)

/-- half the side of the square, the side, and the steps for one step of the simulated automaton -/
def Env.h : Int := 2 + 8 * e.n + 2 * e.A + 2 * e.N
def Env.B : Int := 4 + 16 * e.n + 4 * e.A + 4 * e.N
def Env.G : Int := 8 + 32 * e.n + 8 * e.A + 8 * e.N

def StRow.At : StRow → Int → Prop
  | .own z, y => y = 2 + 2 * z ∧ 0 ≤ z ∧ z < e.n
  | .st z, y => y = e.h + 2 + 2 * z ∧ 0 ≤ z ∧ z < e.n
  | .endB, y => y = e.h + 2 * e.n + 2
  | .tabB q, y => y = e.h + 2 * e.n + 3 + 2 * q ∧ 0 ≤ q ∧ q < e.N
  | .tabA r, y => y = e.h + 2 * e.n + 2 * e.N + 2 + 2 * r ∧ 0 ≤ r ∧ r < e.A
  | .endA, y => y = e.B - 6 * e.n
  | .we z, y => y = e.B - 2 * e.n - 1 - 2 * z ∧ 0 ≤ z ∧ z < e.n
  | .so z, y => y = e.B - 2 * e.n + 2 * z ∧ 0 ≤ z ∧ z < e.n
  | .other, y => ¬ (2 ≤ y ∧ y ≤ 2 * e.n ∧ y % 2 = 0) ∧ ¬ (e.h + 2 ≤ y ∧ y ≤ e.h + 2 * e.n + 2 ∧ y % 2 = 0) ∧ ¬ (e.h + 2 * e.n + 3 ≤ y ∧ y ≤ e.h + 2 * e.n + 1 + 2 * e.N ∧ y % 2 = 1) ∧
      ¬ (e.h + 2 * e.n + 2 * e.N + 2 ≤ y ∧ y ≤ e.B - 6 * e.n ∧ y % 2 = 0) ∧ ¬ (e.B - 4 * e.n + 1 ≤ y ∧ y ≤ e.B - 2 * e.n - 1 ∧ y % 2 = 1) ∧ ¬ (e.B - 2 * e.n ≤ y ∧ y ≤ e.B - 2 ∧ y % 2 = 0)

def StCol.At : StCol → Int → Prop
  | .cW w, x => x = 2 + 2 * w ∧ 0 ≤ w ∧ w < e.n
  | .cOut z, x => x = 4 * e.n - 1 - 2 * z ∧ 0 ≤ z ∧ z < e.n
  | .cO o, x => x = 4 * e.n + 2 * o ∧ 0 ≤ o ∧ o < e.n
  | .cD z, x => x = 6 * e.n + 2 + 2 * z ∧ 0 ≤ z ∧ z < e.n
  | .cN u, x => x = 8 * e.n + 2 + 2 * u ∧ 0 ≤ u ∧ u < e.n
  | .cT r, x => x = 10 * e.n + 2 * e.A + 1 - 2 * r ∧ 0 ≤ r ∧ r < e.A
  | .cE w, x => x = e.h + 2 * e.n - 1 - 2 * w ∧ 0 ≤ w ∧ w < e.n
  | .cS d, x => x = e.h + 4 * e.n - 1 - 2 * d ∧ 0 ≤ d ∧ d < e.n
  | .other, x => ¬ (2 ≤ x ∧ x ≤ 2 * e.n ∧ x % 2 = 0) ∧ ¬ (2 * e.n + 1 ≤ x ∧ x ≤ 4 * e.n - 1 ∧ x % 2 = 1) ∧ ¬ (4 * e.n ≤ x ∧ x ≤ 6 * e.n - 2 ∧ x % 2 = 0) ∧
      ¬ (6 * e.n + 2 ≤ x ∧ x ≤ 10 * e.n ∧ x % 2 = 0) ∧ ¬ (10 * e.n + 3 ≤ x ∧ x ≤ 10 * e.n + 2 * e.A + 1 ∧ x % 2 = 1) ∧ ¬ (e.h + 1 ≤ x ∧ x ≤ e.h + 4 * e.n - 1 ∧ x % 2 = 1)

/-- the kind of a tile, with a the input along the row -/
def kindAt : StRow → StCol → Full
  | .own z, .cOut z' => if z = z' then .turnA else .cross
  | .own z, .cO z' => if z = z' then .turnB else .cross
  | .st z, .cW z' => if z = z' then .turnB else .cross
  | .st z, .cOut z' => if z = z' then .forkB else .cross
  | .st z, .cD z' => if z = z' then .forkA else .cross
  | .st z, .cS z' => if z = z' then .forkA else .cross
  | .endB, .cT _ | .endB, .cE _ => .onlyA
  | .tabB q, .cS d => if d = e.bS q then .forkB else .cross
  | .tabB q, .cE w => if w = e.bE q then .cross else .vetoA
  | .tabB q, .cT r => if e.label q r = e.F q then .cross else .vetoA
  | .tabB q, .cOut z => if z = e.F q then .joinB else .cross
  | .tabA r, .cW w => if w = e.aW r then .forkB else .cross
  | .tabA r, .cO o => if o = e.aO r then .cross else .vetoA
  | .tabA r, .cN u => if u = e.aN r then .cross else .vetoA
  | .tabA r, .cT r' => if r = r' then .turnB else .cross
  | .endA, .cW _ | .endA, .cO _ | .endA, .cN _ => .onlyA
  | .we z, .cD z' => if z = z' then .forkB else .cross
  | .we z, .cE z' => if z = z' then .turnB else .cross
  | .so z, .cD z' => if z = z' then .turnA else .cross
  | .so z, .cN z' => if z = z' then .turnB else .cross
  | _, _ => .cross

/-- Is there a pulse leaving column x along this row at time t? Good for -1 ≤ x ≤ B, so that the edges of the neighbouring squares are included.
On the rows that run east t - x is fixed, on those that run west t + x. -/
def hb : StRow → Int → Int → Prop
  | .own z, x, t => z = e.zO ∧ 4 * e.n - 1 - 2 * z ≤ x ∧ x < 4 * e.n + 2 * z ∧ t = e.h + x - (4 * e.n - 1 - 2 * z)
  | .st z, x, t => (z = e.zO ∧ 4 * e.n - 1 - 2 * z ≤ x ∧ t = x - (4 * e.n - 1 - 2 * z)) ∨ (z = e.zW ∧ x < 2 + 2 * z ∧ t = x + e.B - (4 * e.n - 1 - 2 * z)) ∨
      (z = e.z' ∧ 4 * e.n - 1 - 2 * z ≤ x ∧ t = x - (4 * e.n - 1 - 2 * z) + e.G)
  | .tabB q, x, t => 4 * e.n - 1 - 2 * e.F q < x ∧ x ≤ e.h + 4 * e.n - 1 - 2 * e.bS q ∧ t = 4 * e.h + 2 * e.n - 2 - 2 * q - x ∧ e.zS = e.bS q ∧
      (x ≤ e.h + 2 * e.n - 1 - 2 * e.zE → e.zE = e.bE q) ∧ (x ≤ 10 * e.n + 2 * e.A + 1 - 2 * e.rhoA → e.label q e.rhoA = e.F q)
  | .tabA r, x, t => 2 + 2 * e.aW r ≤ x ∧ x < 10 * e.n + 2 * e.A + 1 - 2 * r ∧ t = x + 2 * e.h - 2 * e.n + 2 * e.N + 1 + 2 * r ∧ e.zW = e.aW r ∧
      (4 * e.n + 2 * e.zO ≤ x → e.zO = e.aO r) ∧ (8 * e.n + 2 + 2 * e.zN ≤ x → e.zN = e.aN r)
  | .we z, x, t => (z = e.zO ∧ x ≤ 6 * e.n + 2 + 2 * z ∧ t = e.h + 6 * e.n + 2 + 2 * z - x) ∨ (z = e.zE ∧ e.h + 2 * e.n - 1 - 2 * z < x ∧ t = e.B + e.h + 6 * e.n + 2 + 2 * z - x)
  | .so z, x, t => z = e.zO ∧ 6 * e.n + 2 + 2 * z ≤ x ∧ x < 8 * e.n + 2 + 2 * z ∧ t = x + e.h - 6 * e.n + 2 * z - 1
  | .endB, _, _ | .endA, _, _ | .other, _, _ => False

/-- the same for pulses leaving row y along a column: on the columns that run south t - y is fixed, on those that run north t + y -/
def vb : StCol → Int → Int → Prop
  | .cW w, y, t => w = e.zW ∧ e.h + 2 + 2 * w ≤ y ∧ y < e.B - 6 * e.n ∧ t = y + e.h + 2 * w + 1 - 4 * e.n
  | .cOut z, y, t => (z = e.zO ∧ 2 + 2 * z < y ∧ y ≤ e.h + 2 + 2 * z ∧ t = e.h + 2 + 2 * z - y) ∨ (z = e.z' ∧ y ≤ e.h + 2 * e.n + 3 + 2 * e.rhoB ∧ t = 5 * e.h + 2 + 2 * z - y)
  | .cO o, y, t => o = e.zO ∧ 2 + 2 * o ≤ y ∧ y < e.B - 6 * e.n ∧ t = y + e.h + 2 * o - 1
  | .cD z, y, t => z = e.zO ∧ e.h + 2 + 2 * z ≤ y ∧ y < e.B - 2 * e.n + 2 * z ∧ t = y + 2 * e.n + 1 + 2 * z - e.h
  | .cN u, y, t => (u = e.zO ∧ e.B - 2 * e.n + 2 * u ≤ y ∧ t = y + 4 * e.n + 1 + 2 * u - e.h) ∨ (u = e.zN ∧ y < e.B - 6 * e.n ∧ t = y + e.h + 4 * e.n + 1 + 2 * u)
  | .cT r, y, t => r = e.rhoA ∧ e.h + 2 * e.n + 2 < y ∧ y ≤ e.h + 2 * e.n + 2 * e.N + 2 + 2 * r ∧ t = 5 * e.h - 6 * e.n - 2 * e.A + 2 * r - y
  | .cE w, y, t => w = e.zE ∧ e.h + 2 * e.n + 2 < y ∧ y ≤ e.B - 2 * e.n - 1 - 2 * w ∧ t = 4 * e.h + 2 * e.n + 2 + 2 * w - y
  | .cS d, y, t => (d = e.zO ∧ y ≤ e.h + 2 + 2 * d ∧ t = 2 * e.h + 2 + 2 * d - y) ∨ (d = e.zS ∧ e.h + 2 + 2 * d < y ∧ t = 4 * e.h + 2 + 2 * d - y)
  | .other, _, _ => False

/-- where the input comes from: even rows run east, even columns run south -/
def before (c p : Int) : Int := if c % 2 = 0 then p - 1 else p + 1

/-- every tile of the square is in one row class and one column class -/
def classifyRow (y : Int) : { r : StRow // r.At e y } :=
  if h1 : 2 ≤ y ∧ y ≤ 2 * e.n ∧ y % 2 = 0 then
    ⟨.own ((y - 2) / 2), by simp only [StRow.At]; omega⟩
  else if h2 : e.h + 2 ≤ y ∧ y ≤ e.h + 2 * e.n + 2 ∧ y % 2 = 0 then
    if h2' : y = e.h + 2 * e.n + 2 then ⟨.endB, h2'⟩ else
    ⟨.st ((y - e.h - 2) / 2), by simp only [StRow.At, Env.h] at *; omega⟩
  else if h3 : e.h + 2 * e.n + 3 ≤ y ∧ y ≤ e.h + 2 * e.n + 1 + 2 * e.N ∧ y % 2 = 1 then
    ⟨.tabB ((y - e.h - 2 * e.n - 3) / 2), by simp only [StRow.At, Env.h] at *; omega⟩
  else if h4 : e.h + 2 * e.n + 2 * e.N + 2 ≤ y ∧ y ≤ e.B - 6 * e.n ∧ y % 2 = 0 then
    if h4' : y = e.B - 6 * e.n then ⟨.endA, h4'⟩ else
    ⟨.tabA ((y - e.h - 2 * e.n - 2 * e.N - 2) / 2), by simp only [StRow.At, Env.h, Env.B] at *; omega⟩
  else if h5 : e.B - 4 * e.n + 1 ≤ y ∧ y ≤ e.B - 2 * e.n - 1 ∧ y % 2 = 1 then
    ⟨.we ((e.B - 2 * e.n - 1 - y) / 2), by simp only [StRow.At, Env.B] at *; omega⟩
  else if h6 : e.B - 2 * e.n ≤ y ∧ y ≤ e.B - 2 ∧ y % 2 = 0 then
    ⟨.so ((y - e.B + 2 * e.n) / 2), by simp only [StRow.At, Env.B] at *; omega⟩
  else ⟨.other, ⟨h1, h2, h3, h4, h5, h6⟩⟩

def classifyCol (x : Int) : { c : StCol // c.At e x } :=
  if h1 : 2 ≤ x ∧ x ≤ 2 * e.n ∧ x % 2 = 0 then
    ⟨.cW ((x - 2) / 2), by simp only [StCol.At]; omega⟩
  else if h2 : 2 * e.n + 1 ≤ x ∧ x ≤ 4 * e.n - 1 ∧ x % 2 = 1 then
    ⟨.cOut ((4 * e.n - 1 - x) / 2), by simp only [StCol.At]; omega⟩
  else if h3 : 4 * e.n ≤ x ∧ x ≤ 6 * e.n - 2 ∧ x % 2 = 0 then
    ⟨.cO ((x - 4 * e.n) / 2), by simp only [StCol.At]; omega⟩
  else if h4 : 6 * e.n + 2 ≤ x ∧ x ≤ 10 * e.n ∧ x % 2 = 0 then
    if h4' : x ≤ 8 * e.n then ⟨.cD ((x - 6 * e.n - 2) / 2), by simp only [StCol.At]; omega⟩ else
    ⟨.cN ((x - 8 * e.n - 2) / 2), by simp only [StCol.At]; omega⟩
  else if h5 : 10 * e.n + 3 ≤ x ∧ x ≤ 10 * e.n + 2 * e.A + 1 ∧ x % 2 = 1 then
    ⟨.cT ((10 * e.n + 2 * e.A + 1 - x) / 2), by simp only [StCol.At]; omega⟩
  else if h6 : e.h + 1 ≤ x ∧ x ≤ e.h + 4 * e.n - 1 ∧ x % 2 = 1 then
    if h6' : x ≤ e.h + 2 * e.n - 1 then ⟨.cE ((e.h + 2 * e.n - 1 - x) / 2), by simp only [StCol.At, Env.h] at *; omega⟩ else
    ⟨.cS ((e.h + 4 * e.n - 1 - x) / 2), by simp only [StCol.At, Env.h] at *; omega⟩
  else ⟨.other, ⟨h1, h2, h3, h4, h5, h6⟩⟩

theorem row_total (y : Int) : ∃ r : StRow, r.At e y :=
  ⟨(classifyRow e y).val, (classifyRow e y).property⟩

theorem col_total (x : Int) : ∃ c : StCol, c.At e x :=
  ⟨(classifyCol e x).val, (classifyCol e x).property⟩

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

/-- the columns where something happens to the pulse of a row, and the rows where something happens to the pulse of a column -/
def rowSpecial : StRow → Int → Prop
  | .own z, x => x = 4 * e.n - 1 - 2 * z ∨ x = 4 * e.n + 2 * z
  | .st z, x => x = 2 + 2 * z ∨ x = 4 * e.n - 1 - 2 * z
  | .tabB q, x => x = 4 * e.n - 1 - 2 * e.F q ∨ x = e.h + 4 * e.n - 1 - 2 * e.bS q ∨ x = e.h + 2 * e.n - 1 - 2 * e.zE ∨ x = 10 * e.n + 2 * e.A + 1 - 2 * e.rhoA
  | .tabA r, x => x = 2 + 2 * e.aW r ∨ x = 4 * e.n + 2 * e.zO ∨ x = 8 * e.n + 2 + 2 * e.zN ∨ x = 10 * e.n + 2 * e.A + 1 - 2 * r
  | .we z, x => x = 6 * e.n + 2 + 2 * z ∨ x = e.h + 2 * e.n - 1 - 2 * z
  | .so z, x => x = 6 * e.n + 2 + 2 * z ∨ x = 8 * e.n + 2 + 2 * z
  | .endB, _ | .endA, _ | .other, _ => False
def colSpecial : StCol → Int → Prop
  | .cW w, y => y = e.h + 2 + 2 * w ∨ y = e.B - 6 * e.n
  | .cOut z, y => y = 2 + 2 * z ∨ y = e.h + 2 * e.n + 3 + 2 * e.rhoB
  | .cO o, y => y = 2 + 2 * o ∨ y = e.B - 6 * e.n
  | .cD z, y => y = e.h + 2 + 2 * z ∨ y = e.B - 2 * e.n + 2 * z
  | .cN u, y => y = e.B - 2 * e.n + 2 * u ∨ y = e.B - 6 * e.n
  | .cT r, y => y = e.h + 2 * e.n + 2 ∨ y = e.h + 2 * e.n + 2 * e.N + 2 + 2 * r
  | .cE w, y => y = e.h + 2 * e.n + 2 ∨ y = e.B - 2 * e.n - 1 - 2 * w
  | .cS d, y => y = e.h + 2 + 2 * d
  | .other, _ => False

macro "tiles" : tactic => `(tactic| (simp only [hb, vb, kindAt, outH, outV, rowSpecial, colSpecial, StRow.At, StCol.At, Env.h, Env.B, Env.G, before] at *; (try simp only [iff_false, not_false_eq_true, true_and]); (try omega)))

set_option maxHeartbeats 600000 in
/-- **Away from these tiles a pulse runs straight on.** -/
theorem hb_shift (r : StRow) (x y t : Int) (hr : r.At e y) (h : ¬ rowSpecial e r x) : hb e r x (t + 1) ↔ hb e r (before y x) t := by
  cases r <;> tiles
theorem vb_shift (c : StCol) (x y t : Int) (hc : c.At e x) (t0 : 0 ≤ t) (h : ¬ colSpecial e c y) : vb e c y (t + 1) ↔ vb e c (before x y) t := by
  cases c <;> tiles

/-- one tile: if its row runs straight on, hb_shift does it; otherwise omega looks at the tile -/
macro "htile" : tactic => `(tactic| first | (simp only [outH]; refine hb_shift _ _ _ _ _ ?a ?b; (case a => assumption); (case b => tiles)) | tiles)
macro "vtile" : tactic => `(tactic| first | (simp only [outV]; refine vb_shift _ _ _ _ _ ?a ?b ?c; (case a => assumption); (case b => assumption); (case c => tiles)) | tiles)

set_option maxHeartbeats 4000000 in
/-- **The pulses along the rows obey the tiles.** -/
theorem h_step (ok : e.Ok) (r : StRow) (c : StCol) (x y t : Int) (hr : r.At e y) (hc : c.At e x) (x0 : 0 ≤ x) (x1 : x < e.B) (y0 : 0 ≤ y) (y1 : y < e.B) (t0 : 0 ≤ t) (t1 : t < e.G) :
    hb e r x (t + 1) ↔ outH (kindAt e r c) (hb e r (before y x) t) (vb e c (before x y) t) := by
  have s := ok.states
  cases r with
  | tabA r =>
    have ho := (ok.rowA r hr.2.1 hr.2.2).1
    clear ok
    cases c <;> simp only [kindAt] <;> (try split) <;> htile
  | tabB q =>
    have ho := (ok.rowB q hr.2.1 hr.2.2).1
    clear ok
    cases c with
    | cT r =>
      by_cases h : r = e.rhoA
      · subst r
        simp only [kindAt]; split <;> tiles
      · simp only [kindAt]; split <;> tiles
    | _ => simp only [kindAt] <;> (try split) <;> htile
  | _ =>
    clear ok
    cases c <;> simp only [kindAt] <;> (try split) <;> htile

set_option maxHeartbeats 4000000 in
/-- **The pulses along the columns obey the tiles.** -/
theorem v_step (ok : e.Ok) (r : StRow) (c : StCol) (x y t : Int) (hr : r.At e y) (hc : c.At e x) (x0 : 0 ≤ x) (x1 : x < e.B) (y0 : 0 ≤ y) (y1 : y < e.B) (t0 : 0 ≤ t) (t1 : t < e.G) :
    vb e c y (t + 1) ↔ outV (kindAt e r c) (hb e r (before y x) t) (vb e c (before x y) t) := by
  have s := ok.states
  have fB := ok.fitsB
  cases r with
  | tabA r =>
    have ho := ok.rowA r hr.2.1 hr.2.2
    clear ok
    cases c <;> simp only [kindAt] <;> (try split) <;> vtile
  | tabB q =>
    have ho := ok.rowB q hr.2.1 hr.2.2
    clear ok
    cases c <;> simp only [kindAt] <;> (try split) <;> vtile
  | _ =>
    clear ok
    cases c <;> simp only [kindAt] <;> (try split) <;> vtile

/-- The square at the start of a round: the state tile of z shows both its bits, and nothing else is there. -/
def startH (n z : Int) : StRow → Int → Prop
  | .st z', x => z' = z ∧ x = 4 * n - 1 - 2 * z
  | _, _ => False
def startV (h z : Int) : StCol → Int → Prop
  | .cOut z', y => z' = z ∧ y = h + 2 + 2 * z
  | _, _ => False

instance (n z : Int) (r : StRow) (x : Int) : Decidable (startH n z r x) := by
  cases r <;> unfold startH <;> infer_instance

instance (h z : Int) (c : StCol) (y : Int) : Decidable (startV h z c y) := by
  cases c <;> unfold startV <;> infer_instance

theorem h_start (ok : e.Ok) (r : StRow) (x y : Int) (hr : r.At e y) (x0 : 0 ≤ x) (x1 : x < e.B) : hb e r x 0 ↔ startH e.n e.zO r x := by
  have s := ok.states
  cases r with
  | tabA r => have ho := ok.rowA r hr.2.1 hr.2.2; clear ok; simp only [startH]; tiles
  | tabB q => have ho := ok.rowB q hr.2.1 hr.2.2; clear ok; simp only [startH]; tiles
  | _ => clear ok; simp only [startH] <;> tiles

theorem h_end (ok : e.Ok) (r : StRow) (x y : Int) (hr : r.At e y) (x0 : 0 ≤ x) (x1 : x < e.B) : hb e r x e.G ↔ startH e.n e.z' r x := by
  have s := ok.states
  cases r with
  | tabA r => have ho := ok.rowA r hr.2.1 hr.2.2; clear ok; simp only [startH]; tiles
  | tabB q => have ho := ok.rowB q hr.2.1 hr.2.2; clear ok; simp only [startH]; tiles
  | _ => clear ok; simp only [startH] <;> tiles

theorem v_start (ok : e.Ok) (c : StCol) (x y : Int) (hc : c.At e x) (y0 : 0 ≤ y) (y1 : y < e.B) : vb e c y 0 ↔ startV e.h e.zO c y := by
  have s := ok.states
  clear ok
  cases c <;> simp only [startV] <;> tiles

theorem v_end (ok : e.Ok) (c : StCol) (x y : Int) (hc : c.At e x) (y0 : 0 ≤ y) (y1 : y < e.B) : vb e c y e.G ↔ startV e.h e.z' c y := by
  have s := ok.states
  clear ok
  cases c <;> simp only [startV] <;> tiles

/-- What a square expects from its neighbours is what they show. -/
theorem edge_west (ok : e.Ok) (w : Env) (okw : w.Ok) (hn : w.n = e.n) (hA : w.A = e.A) (hN : w.N = e.N) (hz : w.zO = e.zW) (r : StRow) (y t : Int) (hr : r.At e y) (even : y % 2 = 0) (t0 : 0 ≤ t) (t1 : t < e.G) :
    hb e r (-1) t ↔ hb w r (e.B - 1) t := by
  have s1 := ok.states; have s2 := okw.states
  cases r with
  | tabA r =>
    have a := (ok.rowA r hr.2.1 hr.2.2).1
    have b := (okw.rowA r hr.2.1 (by rw [hA]; exact hr.2.2)).1
    clear ok okw
    tiles
  | _ => clear ok okw; tiles

theorem edge_east (ok : e.Ok) (w : Env) (okw : w.Ok) (hn : w.n = e.n) (hA : w.A = e.A) (hN : w.N = e.N) (hz : w.zO = e.zE) (r : StRow) (y t : Int) (hr : r.At e y) (odd : y % 2 = 1) (t0 : 0 ≤ t) (t1 : t < e.G) :
    hb e r e.B t ↔ hb w r 0 t := by
  have s1 := ok.states; have s2 := okw.states
  cases r with
  | tabB q =>
    have a := (ok.rowB q hr.2.1 hr.2.2).1
    have b := (okw.rowB q hr.2.1 (by rw [hN]; exact hr.2.2)).1
    clear ok okw
    tiles
  | _ => clear ok okw; tiles

theorem edge_north (ok : e.Ok) (w : Env) (okw : w.Ok) (hn : w.n = e.n) (hA : w.A = e.A) (hN : w.N = e.N) (hz : w.zO = e.zN) (c : StCol) (x t : Int) (hc : c.At e x) (even : x % 2 = 0) (t0 : 0 ≤ t) (t1 : t < e.G) :
    vb e c (-1) t ↔ vb w c (e.B - 1) t := by
  have s1 := ok.states; have s2 := okw.states
  clear ok okw
  cases c <;> tiles

theorem edge_south (ok : e.Ok) (w : Env) (okw : w.Ok) (hn : w.n = e.n) (hA : w.A = e.A) (hN : w.N = e.N) (hz : w.zO = e.zS) (c : StCol) (x t : Int) (hc : c.At e x) (odd : x % 2 = 1) (t0 : 0 ≤ t) (t1 : t < e.G) :
    vb e c e.B t ↔ vb w c 0 t := by
  have s1 := ok.states; have s2 := okw.states
  clear ok okw
  cases c <;> tiles

#print axioms h_step
#print axioms v_step
end CA
