/-
The street automata. A plane of tiles: even rows run east, odd rows west; even columns run south, odd columns north (y grows downwards).
Every tile has a kind, which never changes, and shows two bits: h to the next tile along its row, v to the next tile along its column.
In one step it reads the h of the tile before it in the row and the v of the tile before it in the column, and applies the function of its kind.
The directions repeat every two tiles, so as a cellular automaton a cell is a square of 2 x 2 tiles.
Plan: each of our rules simulates U = Street Planar.out, which has two logical kinds (each with four oriented pictures); U simulates a street automaton with crossings; that one simulates everything.
-/
import Universal.Composition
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

theorem two_div (M x : Int) (hM : 0 < M) (a : Int) (h0 : 0 ≤ a) (h1 : a < 2) : (2 * x + a) / (2 * M) = x / M ∧ (2 * x + a) % (2 * M) = 2 * (x % M) + a := by
  have h2 := Int.emod_nonneg x (Int.ne_of_gt hM)
  have h3 := Int.emod_lt_of_pos x hM
  have h4 := Int.emod_add_mul_ediv x M
  refine (Int.ediv_emod_unique (by omega)).2 ⟨?_, by omega, by omega⟩
  have : 2 * M * (x / M) = 2 * (M * (x / M)) := Int.mul_assoc _ _ _
  omega

/-- Split an absolute tile coordinate into a block number and an in-block tile. -/
theorem quad_coord (m x : Int) (hm : 0 < m) (a : Bool) :
    (2*x + if a then 1 else 0) / (2*m) = x/m ∧
    (2*x + if a then 1 else 0) % (2*m) = 2*(x%m) + (if a then 1 else 0) :=
  two_div m x hm _ (by cases a <;> decide) (by cases a <;> decide)

/-- Ungroup a plane of cells, using Euclidean division even at negative coordinates. -/
def unquads {K : Type} (c : Config (Quad K)) : Config (Tile K) :=
  fun x y => c (x/2) (y/2) (x%2 == 1) (y%2 == 1)

theorem quads_unquads {K : Type} (c : Config (Quad K)) : quads (unquads c) = c := by
  funext x y a b
  have part (i : Int) (u : Bool) : (2*i + if u then 1 else 0)/2 = i ∧
      ((2*i + if u then 1 else 0)%2 == 1) = u := by
    cases u <;> simp <;> omega
  simp only [quads, unquads, (part x a).1, (part x a).2, (part y b).1, (part y b).2]

/-- The two kinds of U. No wires cross in either of them. -/
inductive Planar where
  /-- the other input passes straight on, the main one is absorbed -/
  | pass
  /-- main and not other, sent both ways -/
  | gate
deriving DecidableEq

def Planar.out : Kinds Planar
  | .pass, _, b => (false, b)
  | .gate, a, b => (a && !b, a && !b)

#print axioms quads_step
end CA
