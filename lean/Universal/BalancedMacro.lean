import Universal.BalancedSpec

/-! A balanced two-wave layout. The high and low digits of the central state
travel separately, on O and J. The second table sends one pulse per bit
and one unconditional pulse. Decoder rows start at the latter, move west
until vetoed, and only the matching row reaches its storage column.
All turns reversing the wave lie on the diagonal x+y = B+4n+1. -/
namespace CA.Balanced

/-- In addition to the storage and neighbour paths, `back` turns the
second local copy by one column and `dec` reconstructs a state.
Each end row absorbs the vertical signals of its band. -/
inductive StRow where
  | own (z : Int) | st (z : Int) | endR | dec (z : Int) | endB
  | tabB (q : Int) | tabA (r : Int) | endA
  | we (z : Int) | so (z : Int) | back (z : Int) | other

/-- W, O and N cross the first table. E, J and S cross the second.
T carries the first table's result, R the output rails. -/
inductive StCol where
  | cW (w : Int) | cOut (z : Int) | cO (o : Int) | cR (c : Int)
  | cJ (z : Int) | cCopy (z : Int) | cD (z : Int) | cN (u : Int)
  | cT (r : Int) | cE (w : Int) | cS (d : Int) | other

namespace WaveGeometry
variable (g : WaveGeometry)

def h : Int := 2 + 16 * g.n + 4 * g.M
def B : Int := 2 * g.h
def G : Int := 4 * g.h
def sigma : Int := g.h + 4 * g.n + 1

def xW (w : Int) := 2 + 2 * w
def xZ (z : Int) := 4 * g.n - 1 - 2 * z
def xO (o : Int) := 4 * g.n + 2 * o
def xR (c : Int) := 4 * g.n + 1 + 2 * c
def xJ (z : Int) := 8 * g.n + 1 + 2 * z
def xCopy (z : Int) := 8 * g.n + 2 + 2 * z
def xD (z : Int) := 10 * g.n + 2 + 2 * z
def xN (u : Int) := 12 * g.n + 2 + 2 * u
def xT (r : Int) := 14 * g.n + 2 * g.M + 1 - 2 * r
def xE (w : Int) := g.h + 2 * g.n - 1 - 2 * w
def xS (d : Int) := g.h + 4 * g.n - 1 - 2 * d

def yOwn (z : Int) := 2 + 2 * z
def yStore (z : Int) := g.h + 2 + 2 * z
def yEndR := g.h + 2 * g.n + 2
def yDec (z : Int) := g.h + 2 * g.n + 3 + 2 * z
def yEndB := g.h + 6 * g.n + 2
def yB (q : Int) := g.h + 6 * g.n + 3 + 2 * q
def yA (r : Int) := g.h + 6 * g.n + 2 * g.M + 2 + 2 * r
def yEndA := g.B - 10 * g.n
def yWest (z : Int) := g.B - 6 * g.n - 1 - 2 * z
def ySouth (z : Int) := g.B - 6 * g.n + 2 * z
def yBack (z : Int) := g.B - 4 * g.n - 1 - 2 * z

end WaveGeometry
open CA.Balanced.WaveGeometry

/-- The one storage site for symbol z, where both outputs are on. -/
def WaveGeometry.stores (g : WaveGeometry) (z x y : Int) : Prop :=
  x = g.xZ z ∧ y = g.yStore z

instance (g : WaveGeometry) (z x y : Int) : Decidable (g.stores z x y) := by
  unfold WaveGeometry.stores
  infer_instance

variable (g : WaveGeometry)

def StRow.At : StRow → Int → Prop
  | .own i, y => y = yOwn i ∧ 0 ≤ i ∧ i < g.n
  | .st i, y => y = g.yStore i ∧ 0 ≤ i ∧ i < g.n
  | .endR, y => y = g.yEndR
  | .dec i, y => y = g.yDec i ∧ 0 ≤ i ∧ i < g.n
  | .endB, y => y = g.yEndB
  | .tabB i, y => y = g.yB i ∧ 0 ≤ i ∧ i < g.N
  | .tabA i, y => y = g.yA i ∧ 0 ≤ i ∧ i < g.A
  | .endA, y => y = g.yEndA
  | .we i, y => y = g.yWest i ∧ 0 ≤ i ∧ i < g.n
  | .so i, y => y = g.ySouth i ∧ 0 ≤ i ∧ i < g.n
  | .back i, y => y = g.yBack i ∧ 0 ≤ i ∧ i < g.n
  | .other, y =>
      ¬ (2 ≤ y ∧ y ≤ 2 * g.n ∧ y % 2 = 0) ∧
      ¬ (g.h + 2 ≤ y ∧ y ≤ g.h + 2 * g.n ∧ y % 2 = 0) ∧
      y ≠ g.yEndR ∧
      ¬ (g.h + 2 * g.n + 3 ≤ y ∧ y ≤ g.h + 4 * g.n + 1 ∧ y % 2 = 1) ∧
      y ≠ g.yEndB ∧
      ¬ (g.h + 6 * g.n + 3 ≤ y ∧ y ≤ g.h + 6 * g.n + 1 + 2 * g.N ∧ y % 2 = 1) ∧
      ¬ (g.h + 6 * g.n + 2 * g.M + 2 ≤ y ∧ y ≤ g.h + 6 * g.n + 2 * g.M + 2 * g.A ∧ y % 2 = 0) ∧
      y ≠ g.yEndA ∧
      ¬ (g.B - 8 * g.n + 1 ≤ y ∧ y ≤ g.B - 6 * g.n - 1 ∧ y % 2 = 1) ∧
      ¬ (g.B - 6 * g.n ≤ y ∧ y ≤ g.B - 4 * g.n - 2 ∧ y % 2 = 0) ∧
      ¬ (g.B - 6 * g.n + 1 ≤ y ∧ y ≤ g.B - 4 * g.n - 1 ∧ y % 2 = 1)

/-- The classifiers construct a row and column with their coordinate
proofs, including the unused space in the shorter table's band. -/
def classifyRow (y : Int) : { r : StRow // r.At g y } :=
  if h1 : 2 ≤ y ∧ y ≤ 2 * g.n ∧ y % 2 = 0 then
    ⟨.own ((y - 2) / 2), by
      simp only [StRow.At, yOwn] at h1 ⊢
      omega⟩
  else if h2 : g.h + 2 ≤ y ∧ y ≤ g.h + 2 * g.n ∧ y % 2 = 0 then
    ⟨.st ((y - (g.h + 2)) / 2), by
      simp only [StRow.At, yStore, WaveGeometry.h] at h2 ⊢
      omega⟩
  else if h3 : y = g.yEndR then
    ⟨.endR, h3⟩
  else if h4 : g.h + 2 * g.n + 3 ≤ y ∧ y ≤ g.h + 4 * g.n + 1 ∧ y % 2 = 1 then
    ⟨.dec ((y - (g.h + 2 * g.n + 3)) / 2), by
      simp only [StRow.At, yDec, WaveGeometry.h] at h4 ⊢
      omega⟩
  else if h5 : y = g.yEndB then
    ⟨.endB, h5⟩
  else if h6 : g.h + 6 * g.n + 3 ≤ y ∧ y ≤ g.h + 6 * g.n + 1 + 2 * g.N ∧ y % 2 = 1 then
    ⟨.tabB ((y - (g.h + 6 * g.n + 3)) / 2), by
      simp only [StRow.At, yB, WaveGeometry.h] at h6 ⊢
      omega⟩
  else if h7 : g.h + 6 * g.n + 2 * g.M + 2 ≤ y ∧ y ≤ g.h + 6 * g.n + 2 * g.M + 2 * g.A ∧ y % 2 = 0 then
    ⟨.tabA ((y - (g.h + 6 * g.n + 2 * g.M + 2)) / 2), by
      simp only [StRow.At, yA, WaveGeometry.h] at h7 ⊢
      omega⟩
  else if h8 : y = g.yEndA then
    ⟨.endA, h8⟩
  else if h9 : g.B - 8 * g.n + 1 ≤ y ∧ y ≤ g.B - 6 * g.n - 1 ∧ y % 2 = 1 then
    ⟨.we ((g.B - 6 * g.n - 1 - y) / 2), by
      simp only [StRow.At, yWest, WaveGeometry.B, WaveGeometry.h] at h9 ⊢
      omega⟩
  else if h10 : g.B - 6 * g.n ≤ y ∧ y ≤ g.B - 4 * g.n - 2 ∧ y % 2 = 0 then
    ⟨.so ((y - (g.B - 6 * g.n)) / 2), by
      simp only [StRow.At, ySouth, WaveGeometry.B, WaveGeometry.h] at h10 ⊢
      omega⟩
  else if h11 : g.B - 6 * g.n + 1 ≤ y ∧ y ≤ g.B - 4 * g.n - 1 ∧ y % 2 = 1 then
    ⟨.back ((g.B - 4 * g.n - 1 - y) / 2), by
      simp only [StRow.At, yBack, WaveGeometry.B, WaveGeometry.h] at h11 ⊢
      omega⟩
  else ⟨.other, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

def StCol.At : StCol → Int → Prop
  | .cW i, x => x = xW i ∧ 0 ≤ i ∧ i < g.n
  | .cOut i, x => x = g.xZ i ∧ 0 ≤ i ∧ i < g.n
  | .cO i, x => x = g.xO i ∧ 0 ≤ i ∧ i < g.n
  | .cR i, x => x = g.xR i ∧ 0 ≤ i ∧ i ≤ g.K
  | .cJ i, x => x = g.xJ i ∧ 0 ≤ i ∧ i < g.n
  | .cCopy i, x => x = g.xCopy i ∧ 0 ≤ i ∧ i < g.n
  | .cD i, x => x = g.xD i ∧ 0 ≤ i ∧ i < g.n
  | .cN i, x => x = g.xN i ∧ 0 ≤ i ∧ i < g.n
  | .cT i, x => x = g.xT i ∧ 0 ≤ i ∧ i < g.A
  | .cE i, x => x = g.xE i ∧ 0 ≤ i ∧ i < g.n
  | .cS i, x => x = g.xS i ∧ 0 ≤ i ∧ i < g.n
  | .other, x =>
      ¬ (2 ≤ x ∧ x ≤ 2 * g.n ∧ x % 2 = 0) ∧
      ¬ (2 * g.n + 1 ≤ x ∧ x ≤ 4 * g.n - 1 ∧ x % 2 = 1) ∧
      ¬ (4 * g.n ≤ x ∧ x ≤ 6 * g.n - 2 ∧ x % 2 = 0) ∧
      ¬ (4 * g.n + 1 ≤ x ∧ x ≤ 4 * g.n + 1 + 2 * g.K ∧ x % 2 = 1) ∧
      ¬ (8 * g.n + 1 ≤ x ∧ x ≤ 10 * g.n - 1 ∧ x % 2 = 1) ∧
      ¬ (8 * g.n + 2 ≤ x ∧ x ≤ 10 * g.n ∧ x % 2 = 0) ∧
      ¬ (10 * g.n + 2 ≤ x ∧ x ≤ 12 * g.n ∧ x % 2 = 0) ∧
      ¬ (12 * g.n + 2 ≤ x ∧ x ≤ 14 * g.n ∧ x % 2 = 0) ∧
      ¬ (14 * g.n + 2 * g.M + 3 - 2 * g.A ≤ x ∧ x ≤ 14 * g.n + 2 * g.M + 1 ∧ x % 2 = 1) ∧
      ¬ (g.h + 1 ≤ x ∧ x ≤ g.h + 2 * g.n - 1 ∧ x % 2 = 1) ∧
      ¬ (g.h + 2 * g.n + 1 ≤ x ∧ x ≤ g.h + 4 * g.n - 1 ∧ x % 2 = 1)

def classifyCol (x : Int) : { r : StCol // r.At g x } :=
  if h1 : 2 ≤ x ∧ x ≤ 2 * g.n ∧ x % 2 = 0 then
    ⟨.cW ((x - 2) / 2), by
      simp only [StCol.At, xW] at h1 ⊢
      omega⟩
  else if h2 : 2 * g.n + 1 ≤ x ∧ x ≤ 4 * g.n - 1 ∧ x % 2 = 1 then
    ⟨.cOut ((4 * g.n - 1 - x) / 2), by
      simp only [StCol.At, xZ] at h2 ⊢
      omega⟩
  else if h3 : 4 * g.n ≤ x ∧ x ≤ 6 * g.n - 2 ∧ x % 2 = 0 then
    ⟨.cO ((x - (4 * g.n)) / 2), by
      simp only [StCol.At, xO] at h3 ⊢
      omega⟩
  else if h4 : 4 * g.n + 1 ≤ x ∧ x ≤ 4 * g.n + 1 + 2 * g.K ∧ x % 2 = 1 then
    ⟨.cR ((x - (4 * g.n + 1)) / 2), by
      simp only [StCol.At, xR] at h4 ⊢
      omega⟩
  else if h5 : 8 * g.n + 1 ≤ x ∧ x ≤ 10 * g.n - 1 ∧ x % 2 = 1 then
    ⟨.cJ ((x - (8 * g.n + 1)) / 2), by
      simp only [StCol.At, xJ] at h5 ⊢
      omega⟩
  else if h6 : 8 * g.n + 2 ≤ x ∧ x ≤ 10 * g.n ∧ x % 2 = 0 then
    ⟨.cCopy ((x - (8 * g.n + 2)) / 2), by
      simp only [StCol.At, xCopy] at h6 ⊢
      omega⟩
  else if h7 : 10 * g.n + 2 ≤ x ∧ x ≤ 12 * g.n ∧ x % 2 = 0 then
    ⟨.cD ((x - (10 * g.n + 2)) / 2), by
      simp only [StCol.At, xD] at h7 ⊢
      omega⟩
  else if h8 : 12 * g.n + 2 ≤ x ∧ x ≤ 14 * g.n ∧ x % 2 = 0 then
    ⟨.cN ((x - (12 * g.n + 2)) / 2), by
      simp only [StCol.At, xN] at h8 ⊢
      omega⟩
  else if h9 : 14 * g.n + 2 * g.M + 3 - 2 * g.A ≤ x ∧ x ≤ 14 * g.n + 2 * g.M + 1 ∧ x % 2 = 1 then
    ⟨.cT ((14 * g.n + 2 * g.M + 1 - x) / 2), by
      simp only [StCol.At, xT] at h9 ⊢
      omega⟩
  else if h10 : g.h + 1 ≤ x ∧ x ≤ g.h + 2 * g.n - 1 ∧ x % 2 = 1 then
    ⟨.cE ((g.h + 2 * g.n - 1 - x) / 2), by
      simp only [StCol.At, xE, WaveGeometry.h] at h10 ⊢
      omega⟩
  else if h11 : g.h + 2 * g.n + 1 ≤ x ∧ x ≤ g.h + 4 * g.n - 1 ∧ x % 2 = 1 then
    ⟨.cS ((g.h + 4 * g.n - 1 - x) / 2), by
      simp only [StCol.At, xS, WaveGeometry.h] at h11 ⊢
      omega⟩
  else ⟨.other, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

/-- The operation at a row and column, with the horizontal input on port A.
Only the fixed program is available here. -/
def kindAt (p : WaveProgram) : StRow → StCol → Full
  | .own z, .cOut z' => if z = z' then .turnA else .cross
  | .own z, .cO z' => if z = z' then .forkA else .cross
  | .own z, .cCopy z' => if z = z' then .turnB else .cross
  | .st z, .cW z' => if z = z' then .turnB else .cross
  | .st z, .cOut z' => if z = z' then .forkB else .cross
  | .st z, .cD z' => if z = z' then .forkA else .cross
  | .st z, .cS z' => if z = z' then .forkA else .cross
  | .endR, .cR _ => .onlyA
  | .dec z, .cR c => if c = p.K then .forkB else if p.rail z c = 1 then .cross else .vetoA
  | .dec z, .cOut z' => if z = z' then .joinB else .cross
  | .endB, .cT _ | .endB, .cE _ | .endB, .cJ _ => .onlyA
  | .tabB q, .cS d => if d = p.bS q then .forkB else .cross
  | .tabB q, .cE w => if w = p.bE q then .cross else .vetoA
  | .tabB q, .cT r => if p.label q r = 1 then .cross else .vetoA
  | .tabB q, .cJ z => if p.lo z = p.bO q then .cross else .vetoA
  | .tabB q, .cR z => if z = p.F q then .joinB else .cross
  | .tabA r, .cW w => if w = p.aW r then .forkB else .cross
  | .tabA r, .cO o => if p.hi o = p.aO r then .cross else .vetoA
  | .tabA r, .cN u => if u = p.aN r then .cross else .vetoA
  | .tabA r, .cT r' => if r = r' then .turnB else .cross
  | .endA, .cW _ | .endA, .cO _ | .endA, .cN _ => .onlyA
  | .we z, .cD z' => if z = z' then .forkB else .cross
  | .we z, .cE z' => if z = z' then .turnB else .cross
  | .so z, .cD z' => if z = z' then .turnA else .cross
  | .so z, .cN z' => if z = z' then .turnB else .cross
  | .back z, .cCopy z' => if z = z' then .turnA else .cross
  | .back z, .cJ z' => if z = z' then .turnB else .cross
  | _, _ => .cross

variable (e : Env)

/-- Pulse leaving column x along this row at time t. The range −1 ≤ x ≤ B
also covers incoming pulses from neighbouring squares. Eastbound legs
preserve t − x − y, westbound legs preserve t + x + y. -/
def hb : StRow → Int → Int → Prop
  | .own z, x, t => z = e.zO ∧ e.xZ z ≤ x ∧ x < e.xCopy z ∧
      t - x - yOwn z = e.B - e.sigma
  | .st z, x, t =>
      (z = e.zO ∧ e.xZ z ≤ x ∧ t - x - e.yStore z = -e.sigma) ∨
      (z = e.zW ∧ x < xW z ∧ t - x - e.yStore z = e.B - e.sigma) ∨
      (z = e.z' ∧ e.xZ z ≤ x ∧ t - x - e.yStore z = e.G - e.sigma)
  | .dec z, x, t => e.xZ z < x ∧ x ≤ e.xR e.K ∧
      t + x + e.yDec z = e.G + e.sigma ∧ (e.stop z = -1 ∨ e.xR (e.stop z) < x)
  | .tabB q, x, t => e.xR (e.F q) < x ∧ x ≤ e.xS (e.bS q) ∧
      t + x + e.yB q = e.G + e.sigma ∧ e.zS = e.bS q ∧
      (x ≤ e.xE e.zE → e.zE = e.bE q) ∧
      (x ≤ e.xT e.rhoA → e.label q e.rhoA = 1) ∧
      (x ≤ e.xJ e.zO → e.lo e.zO = e.bO q)
  | .tabA r, x, t => xW (e.aW r) ≤ x ∧ x < e.xT r ∧
      t - x - e.yA r = e.B - e.sigma ∧ e.zW = e.aW r ∧
      (e.xO e.zO ≤ x → e.hi e.zO = e.aO r) ∧ (e.xN e.zN ≤ x → e.zN = e.aN r)
  | .we z, x, t =>
      (z = e.zO ∧ x ≤ e.xD z ∧ t + x + e.yWest z = e.B + e.sigma) ∨
      (z = e.zE ∧ e.xE z < x ∧ t + x + e.yWest z = e.G + e.sigma)
  | .so z, x, t => z = e.zO ∧ e.xD z ≤ x ∧ x < e.xN z ∧
      t - x - e.ySouth z = -e.sigma
  | .back z, x, t => z = e.zO ∧ e.xJ z < x ∧ x ≤ e.xCopy z ∧
      t + x + e.yBack z = e.G + e.sigma
  | .endR, _, _ | .endB, _, _ | .endA, _, _ | .other, _, _ => False

/-- Pulse leaving row y along this column. Southbound legs preserve
t − x − y, northbound legs preserve t + x + y. -/
def vb : StCol → Int → Int → Prop
  | .cW w, y, t => w = e.zW ∧ e.yStore w ≤ y ∧ y < e.yEndA ∧
      t - xW w - y = e.B - e.sigma
  | .cOut z, y, t =>
      (z = e.zO ∧ yOwn z < y ∧ y ≤ e.yStore z ∧ t + e.xZ z + y = e.sigma) ∨
      (z = e.z' ∧ y ≤ e.yDec z ∧ t + e.xZ z + y = e.G + e.sigma)
  | .cO o, y, t => o = e.zO ∧ yOwn o ≤ y ∧ y < e.yEndA ∧
      t - e.xO o - y = e.B - e.sigma
  | .cR c, y, t => e.rail e.z' c = 1 ∧ e.yEndR < y ∧ y ≤ e.yB (e.rhoB c) ∧
      t + e.xR c + y = e.G + e.sigma
  | .cCopy z, y, t => z = e.zO ∧ yOwn z ≤ y ∧ y < e.yBack z ∧
      t - e.xCopy z - y = e.B - e.sigma
  | .cJ z, y, t => z = e.zO ∧ e.yEndB < y ∧ y ≤ e.yBack z ∧
      t + e.xJ z + y = e.G + e.sigma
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

/-- Coordinates at which a pulse can be turned, copied, stopped or vetoed. -/
def rowSpecial : StRow → Int → Prop
  | .own z, x => x = e.xZ z ∨ x = e.xCopy z
  | .st z, x => x = xW z ∨ x = e.xZ z
  | .back z, x => x = e.xJ z ∨ x = e.xCopy z
  | .dec z, x => x = e.xZ z ∨ x = e.xR e.K ∨ (e.stop z ≠ -1 ∧ x = e.xR (e.stop z))
  | .tabB q, x => x = e.xR (e.F q) ∨ x = e.xS (e.bS q) ∨ x = e.xE e.zE ∨ x = e.xT e.rhoA ∨ x = e.xJ e.zO
  | .tabA r, x => x = xW (e.aW r) ∨ x = e.xO e.zO ∨ x = e.xN e.zN ∨ x = e.xT r
  | .we z, x => x = e.xD z ∨ x = e.xE z
  | .so z, x => x = e.xD z ∨ x = e.xN z
  | .endR, _ | .endB, _ | .endA, _ | .other, _ => False

def colSpecial : StCol → Int → Prop
  | .cW w, y => y = e.yStore w ∨ y = e.yEndA
  | .cOut z, y => y = yOwn z ∨ y = e.yDec z
  | .cR c, y => y = e.yEndR ∨ y = e.yB (e.rhoB c)
  | .cCopy z, y => y = yOwn z ∨ y = e.yBack z
  | .cJ z, y => y = e.yEndB ∨ y = e.yBack z
  | .cO o, y => y = yOwn o ∨ y = e.yEndA
  | .cD z, y => y = e.yStore z ∨ y = e.ySouth z
  | .cN u, y => y = e.ySouth u ∨ y = e.yEndA
  | .cT r, y => y = e.yEndB ∨ y = e.yA r
  | .cE w, y => y = e.yEndB ∨ y = e.yWest w
  | .cS d, y => y = e.yStore d
  | .other, _ => False

local macro "tiles" : tactic => `(tactic|
  (simp only [hb, vb, kindAt, outH, outV, rowSpecial, colSpecial, StRow.At, StCol.At,
    xW, xZ, xO, xR, xJ, xCopy, yEndR, yDec, yBack, xD, xN, xT, xE, xS, yOwn, yStore, yEndB, yB, yA, yEndA, yWest, ySouth,
    WaveGeometry.stores, WaveGeometry.sigma, WaveGeometry.h, WaveGeometry.B, WaveGeometry.G, before] at *
   (try simp only [iff_false, false_iff, not_false_eq_true, true_and])
   (try omega)))

set_option maxHeartbeats 1500000 in
/-- **Away from these tiles a pulse runs straight on.** -/
theorem hb_shift (r : StRow) (x y t : Int)
    (hr : r.At e.toWaveGeometry y) (h : ¬ rowSpecial e r x) :
    hb e r x (t + 1) ↔ hb e r (before y x) t := by
  cases r <;> tiles

theorem vb_shift (c : StCol) (x y t : Int)
    (hc : c.At e.toWaveGeometry x) (t0 : 0 ≤ t) (h : ¬ colSpecial e c y) :
    vb e c y (t + 1) ↔ vb e c (before x y) t := by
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

/-- The join accepts the winning pulse of this rail, or passes one
from a winning row farther south. -/
private theorem join_at_R (ok : e.Ok) (q x y t : Int)
    (hr : (StRow.tabB q).At e.toWaveGeometry y) (hc : (StCol.cR (e.F q)).At e.toWaveGeometry x) :
    vb e (.cR (e.F q)) y (t + 1) ↔
      hb e (.tabB q) (before y x) t ∨ vb e (.cR (e.F q)) (before x y) t := by
  have s := ok.states
  have fit := ok.rowB q hr.2.1 hr.2.2
  clear ok
  tiles

/-- A decoder row starts on rail K. Its first disagreement encountered
from the right blocks the pulse, preserving the vertical rail. -/
private theorem decode_rail (ok : e.Ok) (z c x y t : Int)
    (hr : (StRow.dec z).At e.toWaveGeometry y) (hc : (StCol.cR c).At e.toWaveGeometry x) :
    hb e (.dec z) x (t + 1) ↔
      outH (kindAt e.toWaveProgram (.dec z) (.cR c))
        (hb e (.dec z) (before y x) t) (vb e (.cR c) (before x y) t) := by
  have s := ok.states
  have fit := ok.decode z hr.2.1 hr.2.2
  have sel := ok.selected c hc.2.1 hc.2.2
  by_cases h : c = e.K
  · subst c
    have start := ok.start
    clear ok
    simp only [kindAt, ite_true]
    tiles
  · have bad := ok.veto z c hr.2.1 hr.2.2 hc.2.1 (by have := hc.2.2; omega)
    clear ok
    simp only [kindAt, h, ite_false]
    split <;> tiles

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

set_option maxHeartbeats 8000000 in
/-- **The pulses along the rows obey the tiles.** -/
theorem h_step (ok : e.Ok) (r : StRow) (c : StCol) (x y t : Int)
    (hr : r.At e.toWaveGeometry y) (hc : c.At e.toWaveGeometry x)
    (x0 : 0 ≤ x) (x1 : x < e.B) (y0 : 0 ≤ y) (y1 : y < e.B) (t0 : 0 ≤ t) (t1 : t < e.G) :
    hb e r x (t + 1) ↔ outH (kindAt e.toWaveProgram r c) (hb e r (before y x) t) (vb e c (before x y) t) := by
  have s := ok.states
  cases r with
  | dec z =>
    have fit := ok.decode z hr.2.1 hr.2.2
    cases c with
    | cR c => exact decode_rail e ok z c x y t hr hc
    | _ => clear ok; simp only [kindAt] <;> (try split) <;> htile
  | tabA r =>
    have ho := (ok.rowA r hr.2.1 hr.2.2).1
    clear ok
    cases c with
    | cO o =>
      by_cases he : o = e.zO
      · subst o; simp only [kindAt]; split <;> htile
      · simp only [kindAt]; split <;> htile
    | _ => simp only [kindAt] <;> (try split) <;> htile
  | tabB q =>
    have ho := (ok.rowB q hr.2.1 hr.2.2).1
    cases c with
    | cJ z =>
      clear ok
      by_cases he : z = e.zO
      · subst z; simp only [kindAt]; split <;> htile
      · simp only [kindAt]; split <;> htile
    | cT r => exact test_at_T e ok q r x y t hr hc
    | _ => clear ok; simp only [kindAt] <;> (try split) <;> htile
  | _ =>
    clear ok
    cases c <;> simp only [kindAt] <;> (try split) <;> htile

set_option maxHeartbeats 8000000 in
/-- **The pulses along the columns obey the tiles.** -/
theorem v_step (ok : e.Ok) (r : StRow) (c : StCol) (x y t : Int)
    (hr : r.At e.toWaveGeometry y) (hc : c.At e.toWaveGeometry x)
    (x0 : 0 ≤ x) (x1 : x < e.B) (y0 : 0 ≤ y) (y1 : y < e.B) (t0 : 0 ≤ t) (t1 : t < e.G) :
    vb e c y (t + 1) ↔ outV (kindAt e.toWaveProgram r c) (hb e r (before y x) t) (vb e c (before x y) t) := by
  have s := ok.states
  cases c with
  | cR c =>
    have sel := ok.selected c hc.2.1 hc.2.2
    cases r with
    | tabB q =>
      simp only [kindAt]
      split
      · subst c; exact join_at_R e ok q x y t hr hc
      · have winner : q = e.rhoB c → e.F q = c := by
          intro h
          rw [h]
          exact sel.2.2
        clear ok
        vtile
    | _ => clear ok; simp only [kindAt] <;> (repeat' split) <;> vtile
  | cT j =>
    cases r with
    | tabA i =>
      simp only [kindAt]; split
      · subst j; exact turn_to_T e ok i x y t hr hc
      · clear ok; vtile
    | _ => clear ok; simp only [kindAt] <;> (try split) <;> vtile
  | cOut z =>
    cases r with
    | dec i =>
      have fit := ok.decode i hr.2.1 hr.2.2
      clear ok
      simp only [kindAt]; split <;> vtile
    | _ => clear ok; simp only [kindAt] <;> (try split) <;> vtile
  | _ =>
    clear ok
    cases r <;> simp only [kindAt] <;> (try split) <;> vtile

/-- In the first and last frame the storage row carries exactly its fork bit.
The incoming copy from the west cannot be on the row at either endpoint. -/
private theorem storage_frames (ok : e.Ok) (z x y : Int)
    (hr : (StRow.st z).At e.toWaveGeometry y) (x0 : 0 ≤ x) (x1 : x < e.B) :
    (hb e (.st z) x 0 ↔ e.stores e.zO x y) ∧
    (hb e (.st z) x e.G ↔ e.stores e.z' x y) := by
  have s := ok.states
  simp only [StRow.At, hb, WaveGeometry.stores, xW, xZ, yStore, sigma, WaveGeometry.h,
    WaveGeometry.B, WaveGeometry.G] at hr x1 ⊢
  omega

theorem h_start (ok : e.Ok) (r : StRow) (x y : Int)
    (hr : r.At e.toWaveGeometry y) (x0 : 0 ≤ x) (x1 : x < e.B) :
    hb e r x 0 ↔ e.stores e.zO x y := by
  have s := ok.states
  cases r with
  | st z => exact (storage_frames e ok z x y hr x0 x1).1
  | tabA r => have ho := ok.rowA r hr.2.1 hr.2.2; clear ok; tiles
  | tabB q => have ho := ok.rowB q hr.2.1 hr.2.2; clear ok; tiles
  | _ => clear ok; tiles

theorem h_end (ok : e.Ok) (r : StRow) (x y : Int)
    (hr : r.At e.toWaveGeometry y) (x0 : 0 ≤ x) (x1 : x < e.B) :
    hb e r x e.G ↔ e.stores e.z' x y := by
  have s := ok.states
  cases r with
  | st z => exact (storage_frames e ok z x y hr x0 x1).2
  | tabA r => have ho := ok.rowA r hr.2.1 hr.2.2; clear ok; tiles
  | tabB q => have ho := ok.rowB q hr.2.1 hr.2.2; clear ok; tiles
  | _ => clear ok; tiles

theorem v_start (ok : e.Ok) (c : StCol) (x y : Int)
    (hc : c.At e.toWaveGeometry x) (y0 : 0 ≤ y) (y1 : y < e.B) :
    vb e c y 0 ↔ e.stores e.zO x y := by
  have s := ok.states
  cases c with
  | cR c => have sel := ok.selected c hc.2.1 hc.2.2; clear ok; tiles
  | _ => clear ok; tiles

theorem v_end (ok : e.Ok) (c : StCol) (x y : Int)
    (hc : c.At e.toWaveGeometry x) (y0 : 0 ≤ y) (y1 : y < e.B) :
    vb e c y e.G ↔ e.stores e.z' x y := by
  have s := ok.states
  cases c with
  | cR c => have sel := ok.selected c hc.2.1 hc.2.2; clear ok; tiles
  | _ => clear ok; tiles

private theorem same_dimensions (w : Env) (hg : w.toWaveGeometry = e.toWaveGeometry) :
    w.n = e.n ∧ w.A = e.A ∧ w.N = e.N ∧ w.M = e.M ∧ w.K = e.K := by
  simp only [hg, and_self]

/-- What a square expects from its neighbours is what they show. -/
theorem edge_west (ok : e.Ok) (w : Env) (okw : w.Ok)
    (hg : w.toWaveGeometry = e.toWaveGeometry) (hz : w.zO = e.zW) (r : StRow) (y t : Int) (hr : r.At e.toWaveGeometry y)
    (even : y % 2 = 0) (t0 : 0 ≤ t) (t1 : t < e.G) :
    hb e r (-1) t ↔ hb w r (e.B - 1) t := by
  have s1 := ok.states
  have s2 := okw.states
  have dims := same_dimensions e w hg
  cases r with
  | tabA r =>
    have a := (ok.rowA r hr.2.1 hr.2.2).1
    have b := (okw.rowA r hr.2.1 (by rw [hg]; exact hr.2.2)).1
    clear ok okw
    tiles
  | _ => clear ok okw; tiles

theorem edge_east (ok : e.Ok) (w : Env) (okw : w.Ok)
    (hg : w.toWaveGeometry = e.toWaveGeometry) (hz : w.zO = e.zE) (r : StRow) (y t : Int) (hr : r.At e.toWaveGeometry y)
    (odd : y % 2 = 1) (t0 : 0 ≤ t) (t1 : t < e.G) :
    hb e r e.B t ↔ hb w r 0 t := by
  have s1 := ok.states
  have s2 := okw.states
  have dims := same_dimensions e w hg
  cases r with
  | tabB q =>
    have a := (ok.rowB q hr.2.1 hr.2.2).1
    have b := (okw.rowB q hr.2.1 (by rw [hg]; exact hr.2.2)).1
    clear ok okw
    tiles
  | _ => clear ok okw; tiles

theorem edge_north (ok : e.Ok) (w : Env) (okw : w.Ok)
    (hg : w.toWaveGeometry = e.toWaveGeometry) (hz : w.zO = e.zN) (c : StCol) (x t : Int) (hc : c.At e.toWaveGeometry x)
    (even : x % 2 = 0) (t0 : 0 ≤ t) (t1 : t < e.G) :
    vb e c (-1) t ↔ vb w c (e.B - 1) t := by
  have s1 := ok.states
  have s2 := okw.states
  have dims := same_dimensions e w hg
  clear ok okw
  cases c <;> tiles

theorem edge_south (ok : e.Ok) (w : Env) (okw : w.Ok)
    (hg : w.toWaveGeometry = e.toWaveGeometry) (hz : w.zO = e.zS) (c : StCol) (x t : Int) (hc : c.At e.toWaveGeometry x)
    (odd : x % 2 = 1) (t0 : 0 ≤ t) (t1 : t < e.G) :
    vb e c e.B t ↔ vb w c 0 t := by
  have s1 := ok.states
  have s2 := okw.states
  have dims := same_dimensions e w hg
  cases c with
  | cR c =>
    have a := ok.selected c hc.2.1 hc.2.2
    have b := okw.selected c hc.2.1 (by rw [hg]; exact hc.2.2)
    clear ok okw
    tiles
  | _ => clear ok okw; tiles

end CA.Balanced
