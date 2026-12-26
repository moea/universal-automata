/-
The street automata. A plane of tiles: even rows run east, odd rows west; even columns run south, odd columns north (y grows downwards).
Every tile has a kind, which never changes, and shows two bits: h to the next tile along its row, v to the next tile along its column.
In one step it reads the h of the tile before it in the row and the v of the tile before it in the column, and applies the function of its kind.
The directions repeat every two tiles, so as a cellular automaton a cell is a square of 2 x 2 tiles.
Plan: each of our rules simulates Street Planar.out (small patterns, one for each kind); Street Planar.out simulates a street automaton with crossings; that one simulates everything.
-/
import Universal.Basic
namespace CA

structure Tile (K : Type) where
  kind : K
  h : Bool
  v : Bool

/-- The function of a kind. Input a is the main one, the one that has the other input b on its left; b has a on its right. Output: straight on from a, straight on from b. -/
abbrev Kinds (K : Type) := K → Bool → Bool → Bool × Bool

/-- On tiles with x + y even the input along the row is the main one, on the others the input along the column. -/
def tileOut {K : Type} (f : Kinds K) (even : Bool) (k : K) (h v : Bool) : Tile K :=
  if even then ⟨k, (f k h v).1, (f k h v).2⟩ else ⟨k, (f k v h).2, (f k v h).1⟩

/-- one step on the plane of tiles -/
def streetStep {K : Type} (f : Kinds K) (c : Config (Tile K)) : Config (Tile K) := fun x y =>
  tileOut f ((x + y) % 2 == 0) (c x y).kind (if y % 2 = 0 then (c (x - 1) y).h else (c (x + 1) y).h) (if x % 2 = 0 then (c x (y - 1)).v else (c x (y + 1)).v)

/-- 2 x 2 tiles: arguments x odd, y odd -/
abbrev Quad (K : Type) := Bool → Bool → Tile K

def quadRule {K : Type} (f : Kinds K) (o u r d l : Quad K) : Quad K
  | false, false => tileOut f true (o false false).kind (l true false).h (u false true).v
  | true, false => tileOut f false (o true false).kind (o false false).h (o true true).v
  | false, true => tileOut f false (o false true).kind (o true true).h (o false false).v
  | true, true => tileOut f true (o true true).kind (r false true).h (d true false).v

def Street {K : Type} (f : Kinds K) : Automaton (Quad K) :=
  ⟨[(0, 0), (0, -1), (1, 0), (0, 1), (-1, 0)], fun w => quadRule f (w ⟨0, by decide⟩) (w ⟨1, by decide⟩) (w ⟨2, by decide⟩) (w ⟨3, by decide⟩) (w ⟨4, by decide⟩)⟩

/-- the plane of tiles as a plane of squares -/
def quads {K : Type} (c : Config (Tile K)) : Config (Quad K) := fun x y a b => c (2 * x + (if a then 1 else 0)) (2 * y + (if b then 1 else 0))

theorem quads_step {K : Type} (f : Kinds K) (c : Config (Tile K)) : (Street f).step (quads c) = quads (streetStep f c) := by
  funext x y a b
  cases a <;> cases b <;> simp only [quads, streetStep, Street, Automaton.step, quadRule, List.get, ite_true, ite_false, Bool.false_eq_true]
  · rw [show ((2 * x + 0 + (2 * y + 0)) % 2 == 0) = true by simp, ite_eq_left (by omega), ite_eq_left (by omega)]; congr 3 <;> omega
  · rw [show ((2 * x + 0 + (2 * y + 1)) % 2 == 0) = false by simp, ite_eq_right (by omega), ite_eq_left (by omega)]; congr 3 <;> omega
  · rw [show ((2 * x + 1 + (2 * y + 0)) % 2 == 0) = false by simp, ite_eq_left (by omega), ite_eq_right (by omega)]; congr 3 <;> omega
  · rw [show ((2 * x + 1 + (2 * y + 1)) % 2 == 0) = true by simp; omega, ite_eq_right (by omega), ite_eq_right (by omega)]; congr 3 <;> omega

/-- The four planar kinds. No wires cross in any of them. -/
inductive Planar where
  /-- two turns side by side: each input leaves where the other would have gone -/
  | bounce
  /-- the main input goes straight on, the other is absorbed -/
  | mainOn
  /-- the other input goes straight on, the main one is absorbed -/
  | otherOn
  /-- main and not other, sent both ways -/
  | gate
deriving DecidableEq

def Planar.out : Kinds Planar
  | .bounce, a, b => (b, a)
  | .mainOn, a, _ => (a, false)
  | .otherOn, _, b => (false, b)
  | .gate, a, b => (a && !b, a && !b)

#print axioms quads_step
end CA
