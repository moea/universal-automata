import Universal.Readout

/-! A family of cross rules that display their own tables at a corner.

The alphabet has `2m+9` symbols: a blank, a *value* and an *active* value for each
element of `Fin m`, *pullers* `n2, n1, w2, w1`, *counters* `i2, i1` and *movers*
`j2, j1`. A member is given by a free table `ψ`. Only a value whose west and north
neighbours are values and whose east and south neighbours are active consults it.

A configuration is described by its four quadrants at the origin (`plane`), and
one step of a member is a step of quadrants (`step_plane`). The patterns below
lie within distance two of the origin. The facts at the end say how counters
raise a value by one, from two different quadrants for each value, and that the
table is read in two steps. They hold in every member. -/
namespace CA.ReadoutFamily
open BlockLower Readout

variable {m : Nat}

inductive Sym (m : Nat) where
  | blank
  | val (v : Fin m)
  | act (v : Fin m)
  | n2 | n1 | w2 | w1 | i2 | i1 | j2 | j1
deriving DecidableEq

/-- Increment without wrapping. -/
def up (v : Fin m) : Fin m := if h : v.val + 1 < m then ⟨v.val + 1, h⟩ else v

def isI1 : Sym m → Bool
  | .i1 => true
  | _ => false

def isJ1 : Sym m → Bool
  | .j1 => true
  | _ => false

def isJ2 : Sym m → Bool
  | .j2 => true
  | _ => false

/-- The member with free table `ψ`. Arguments: centre, west, east, north, south.
A puller copies the value north or west of it in two steps and becomes active.
Movers spread to the east and to the south and end as counters. -/
def rule (ψ : Table m m) (c w e n s : Sym m) : Sym m :=
  match c with
  | .val o =>
    match w, e, n, s with
    | .val a, .act b, .val u, .act d => .val (ψ o a b u d)
    | _, _, _, _ => bif isI1 w || isI1 e || isI1 n || isI1 s then .val (up o) else .val o
  | .n2 => match n with
    | .val _ => .n1
    | _ => .n2
  | .n1 => match n with
    | .val v => .act v
    | _ => .n1
  | .w2 => match w with
    | .val _ => .w1
    | _ => .w2
  | .w1 => match w with
    | .val v => .act v
    | _ => .w1
  | .i2 => .i1
  | .blank => bif isJ2 w || isJ2 n then .j1 else bif isJ1 w || isJ1 n then .i1 else .blank
  | _ => .blank

/-! Quadrants. A cell is given by its side of the two axes and its distances from
the corner. -/

/-- Contents of a quadrant, as a function of the two distances from the corner. -/
abbrev Tile (m : Nat) := Nat → Nat → Sym m

/-- Four quadrants. The arguments say whether the quadrant lies east, and whether it lies south. -/
abbrev Quad (m : Nat) := Bool → Bool → Tile m

def nonneg : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

def dist : Int → Nat
  | .ofNat i => i
  | .negSucc i => i

/-- The configuration with the given quadrants. -/
def plane (Q : Quad m) : Config (Sym m) := fun x y => Q (nonneg x) (nonneg y) (dist x) (dist y)

theorem nonneg_true {x : Int} : nonneg x = true ↔ 0 ≤ x := by
  cases x with
  | ofNat i => exact ⟨fun _ => Int.natCast_nonneg i, fun _ => rfl⟩
  | negSucc i => exact ⟨fun h => Bool.noConfusion h, fun h => absurd h (by omega)⟩

theorem nonneg_false {x : Int} : nonneg x = false ↔ x < 0 := by
  rw [← Bool.not_eq_true, nonneg_true]
  omega

theorem nonneg_eq {x u : Int} (h : 0 ≤ u ↔ 0 ≤ x) : nonneg u = nonneg x := by
  rw [Bool.eq_iff_iff, nonneg_true, nonneg_true]
  exact h

/-- Neighbour of a cell at distance `i`, one cell closer to the axis or across it. -/
def toward (t : Bool → Nat → Sym m) (s : Bool) : Nat → Sym m
  | 0 => t (!s) 0
  | i + 1 => t s i

/-- One step of a member on quadrants. -/
def next (ψ : Table m m) (Q : Quad m) : Quad m := fun s r i j =>
  let inx := toward (fun s i => Q s r i j) s i
  let outx := Q s r (i + 1) j
  let iny := toward (fun r j => Q s r i j) r j
  let outy := Q s r i (j + 1)
  rule ψ (Q s r i j) (cond s inx outx) (cond s outx inx) (cond r iny outy) (cond r outy iny)

private theorem west (t : Bool → Nat → Sym m) (x : Int) :
    t (nonneg (x - 1)) (dist (x - 1)) =
      cond (nonneg x) (toward t (nonneg x) (dist x)) (t (nonneg x) (dist x + 1)) := by
  cases x with
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [show Int.ofNat (i + 1) - 1 = Int.ofNat i by simp]
      rfl
  | negSucc i => rfl

private theorem east (t : Bool → Nat → Sym m) (x : Int) :
    t (nonneg (x + 1)) (dist (x + 1)) =
      cond (nonneg x) (t (nonneg x) (dist x + 1)) (toward t (nonneg x) (dist x)) := by
  cases x with
  | ofNat i => rfl
  | negSucc i =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [show Int.negSucc (i + 1) + 1 = Int.negSucc i by omega]
      rfl

theorem step_plane (ψ : Table m m) (Q : Quad m) :
    (VN (rule ψ)).step (plane Q) = plane (next ψ Q) := by
  funext x y
  rw [VN_step]
  simp only [plane, next]
  rw [west (fun s i => Q s (nonneg y) i (dist y)), east (fun s i => Q s (nonneg y) i (dist y)),
    west (fun r j => Q (nonneg x) r (dist x) j), east (fun r j => Q (nonneg x) r (dist x) j)]

theorem iter_plane (ψ : Table m m) (n : Nat) (Q : Quad m) :
    iter (VN (rule ψ)).step n (plane Q) = plane (iter (next ψ) n Q) := by
  induction n generalizing Q with
  | zero => rfl
  | succ n ih => rw [iter, step_plane, ih, iter]

/-! The patterns. -/

/-- Quadrants in the order north-west, south-west, north-east, south-east. -/
def quad (nw sw ne se : Tile m) : Quad m := fun s r =>
  cond s (cond r se ne) (cond r sw nw)

/-- Symbols at the corner, next to it along the horizontal and the vertical axis, and
diagonally. The rest is blank. -/
def tile (a b c d : Sym m) : Tile m
  | 0, 0 => a
  | 1, 0 => b
  | 0, 1 => c
  | 1, 1 => d
  | _, _ => .blank

def empty : Tile m := fun _ _ => .blank

def dot (z : Sym m) : Tile m := tile z .blank .blank .blank

def dots (z z' : Sym m) : Tile m := tile .blank z z' .blank

inductive Phase where
  | rest | one | two

def north : Phase → Sym m
  | .rest => .blank
  | .one => .n1
  | .two => .n2

def westward : Phase → Sym m
  | .rest => .blank
  | .one => .w1
  | .two => .w2

/-- The south-east pattern: the value `v` at the corner, with two pullers or without. -/
def se (p : Phase) (v : Fin m) : Tile m := tile (.val v) (north p) (westward p) .blank

/-- The north-east pattern: the north argument at the corner and the east argument east of it. -/
def ne (n e : Fin m) : Tile m := tile (.val n) (.val e) .blank .blank

/-- The south-west pattern: the west argument at the corner and the south argument south of it. -/
def sw (w s : Fin m) : Tile m := tile (.val w) .blank (.val s) .blank

/-! The facts. Each is checked cell by cell. -/

local macro "cells" : tactic => `(tactic| (
  funext s r i j
  rcases s with _ | _ <;> rcases r with _ | _ <;>
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> rfl))

section facts
variable (ψ : Table m m) (p : Phase) (o v w e n s : Fin m)

/-- The patterns are fixed points, alone and together once the pullers are gone. -/
theorem still_se : next ψ (quad empty empty empty (se p v)) = quad empty empty empty (se p v) := by
  cases p <;> cells

theorem still_ne : next ψ (quad empty empty (ne n e) empty) = quad empty empty (ne n e) empty := by
  cells

theorem still_sw : next ψ (quad empty (sw w s) empty empty) = quad empty (sw w s) empty empty := by
  cells

theorem still_all : next ψ (quad empty (sw w s) (ne n e) (se .rest o)) =
    quad empty (sw w s) (ne n e) (se .rest o) := by
  cells

/-- The south-east value is raised from the north-east quadrant and from the south-west one. -/
theorem se_north : next ψ (quad empty empty (dot .i1) (se p v)) =
    quad empty empty empty (se p (up v)) := by
  cases p <;> cells

theorem se_west : next ψ (quad empty (dot .i1) empty (se p v)) =
    quad empty empty empty (se p (up v)) := by
  cases p <;> cells

/-- The north argument is raised from the north-west quadrant and from the south-east one. -/
theorem ne_west : next ψ (quad (dot .i1) empty (ne v e) empty) =
    quad empty empty (ne (up v) e) empty := by
  cells

theorem ne_south : next ψ (quad empty empty (ne v e) (dot .i1)) =
    quad empty empty (ne (up v) e) empty := by
  cells

/-- So is the east argument. From the north-west a mover needs three steps. -/
theorem ne_far : iter (next ψ) 3 (quad (dots .blank .j2) empty (ne n v) empty) =
    quad empty empty (ne n (up v)) empty := by
  have first : next ψ (quad (dots .blank .j2) empty (ne n v) empty) =
      quad (dot .j1) empty (tile (.val n) (.val v) .j1 .blank) empty := by cells
  have second : next ψ (quad (dot .j1) empty (tile (.val n) (.val v) .j1 .blank) empty) =
      quad empty (dot .i1) (tile (.val n) (.val v) .blank .i1) empty := by cells
  have third : next ψ (quad empty (dot .i1) (tile (.val n) (.val v) .blank .i1) empty) =
      quad empty empty (ne n (up v)) empty := by cells
  simp only [iter, first, second, third]

theorem ne_below : next ψ (quad empty empty (ne n v) (dots .i1 .i1)) =
    quad empty empty (ne n (up v)) empty := by
  cells

/-- The mirror images for the west and south arguments. -/
theorem sw_north : next ψ (quad (dot .i1) (sw v s) empty empty) =
    quad empty (sw (up v) s) empty empty := by
  cells

theorem sw_east : next ψ (quad empty (sw v s) empty (dot .i1)) =
    quad empty (sw (up v) s) empty empty := by
  cells

theorem sw_far : iter (next ψ) 3 (quad (dots .j2 .blank) (sw w v) empty empty) =
    quad empty (sw w (up v)) empty empty := by
  have first : next ψ (quad (dots .j2 .blank) (sw w v) empty empty) =
      quad (dot .j1) (tile (.val w) .j1 (.val v) .blank) empty empty := by cells
  have second : next ψ (quad (dot .j1) (tile (.val w) .j1 (.val v) .blank) empty empty) =
      quad empty (tile (.val w) .blank (.val v) .i1) (dot .i1) empty := by cells
  have third : next ψ (quad empty (tile (.val w) .blank (.val v) .i1) (dot .i1) empty) =
      quad empty (sw w (up v)) empty empty := by cells
  simp only [iter, first, second, third]

theorem sw_right : next ψ (quad empty (sw w v) empty (dots .i1 .i1)) =
    quad empty (sw w (up v)) empty empty := by
  cells

/-- A fresh counter spends one step before it acts. -/
theorem se_ready : next ψ (quad empty empty (dot .i2) (se p v)) =
    quad empty empty (dot .i1) (se p v) := by
  cases p <;> cells

theorem ne_ready : next ψ (quad (dot .i2) empty (ne n e) empty) =
    quad (dot .i1) empty (ne n e) empty := by
  cells

theorem ne_ready_below : next ψ (quad empty empty (ne n e) (dots .i2 .i2)) =
    quad empty empty (ne n e) (dots .i1 .i1) := by
  cells

theorem sw_ready : next ψ (quad (dot .i2) (sw w s) empty empty) =
    quad (dot .i1) (sw w s) empty empty := by
  cells

theorem sw_ready_right : next ψ (quad empty (sw w s) empty (dots .i2 .i2)) =
    quad empty (sw w s) empty (dots .i1 .i1) := by
  cells

/-- Late pullers spend one step before they act. -/
theorem wait : next ψ (quad empty (sw w s) (ne n e) (se .two o)) =
    quad empty (sw w s) (ne n e) (se .one o) := by
  cells

/-- **Reading one entry.** The pullers become active neighbours of the value at the
corner, which consults the table at the next step. -/
theorem read : iter (next ψ) 2 (quad empty (sw w s) (ne n e) (se .one o)) =
    quad empty (sw w s) (ne n e) (se .rest (ψ o w e n s)) := by
  have first : next ψ (quad empty (sw w s) (ne n e) (se .one o)) =
      quad empty (sw w s) (ne n e) (tile (.val o) (.act e) (.act s) .blank) := by cells
  have second : next ψ (quad empty (sw w s) (ne n e) (tile (.val o) (.act e) (.act s) .blank)) =
      quad empty (sw w s) (ne n e) (se .rest (ψ o w e n s)) := by cells
  simp only [iter, first, second]

end facts

/-- What holds for the least value and passes from each value to the next holds for all. -/
theorem all_values (hm : 0 < m) {P : Fin m → Prop} (zero : P ⟨0, hm⟩)
    (raise : ∀ v, P v → P (up v)) (v : Fin m) : P v := by
  obtain ⟨v, hv⟩ := v
  induction v with
  | zero => exact zero
  | succ v ih =>
    have h := raise _ (ih (by omega))
    simpa only [up, hv, dite_true] using h

/-! A numbered alphabet for the family. -/

/-- The `2m+9` symbols. -/
def symbols (m : Nat) : Coded (Sym m) :=
  let c := ((Coded.fin m).sum (Coded.fin m)).sum (Coded.fin 9)
  { m := c.m
    enc := fun z => c.enc (match z with
      | .val v => .inl (.inl v)
      | .act v => .inl (.inr v)
      | .blank => .inr 0
      | .n2 => .inr 1
      | .n1 => .inr 2
      | .w2 => .inr 3
      | .w1 => .inr 4
      | .i2 => .inr 5
      | .i1 => .inr 6
      | .j2 => .inr 7
      | .j1 => .inr 8)
    dec := fun i => match c.dec i with
      | .inl (.inl v) => .val v
      | .inl (.inr v) => .act v
      | .inr k => [.blank, .n2, .n1, .w2, .w1, .i2, .i1, .j2, .j1].get k
    dec_enc := fun z => by
      rw [c.dec_enc]
      cases z <;> rfl }

theorem symbols_size (m : Nat) : (symbols m).m = 2 * m + 9 := by
  show m + m + 9 = _
  omega

variable {q : Nat}

def toFin (h : 2 * m + 9 ≤ q) (z : Sym m) : Fin q :=
  ⟨((symbols m).enc z).val, by
    have := ((symbols m).enc z).isLt
    have := symbols_size m
    omega⟩

def ofFin (i : Fin q) : Sym m :=
  if h : i.val < (symbols m).m then (symbols m).dec ⟨i.val, h⟩ else .blank

theorem ofFin_toFin (h : 2 * m + 9 ≤ q) (z : Sym m) : ofFin (toFin h z) = z := by
  have lt : (toFin h z).val < (symbols m).m := ((symbols m).enc z).isLt
  rw [ofFin, dite_eq_left lt]
  exact (symbols m).dec_enc z

theorem toFin_injective (h : 2 * m + 9 ≤ q) : Function.Injective (toFin (m := m) h) := by
  intro y z e
  rw [← ofFin_toFin h y, e, ofFin_toFin]

/-- A member as a labelled cross rule on `q` symbols. -/
def lift (h : 2 * m + 9 ≤ q) (ψ : Table m m) : Table q q :=
  fun o w e n s => toFin h (rule ψ (ofFin o) (ofFin w) (ofFin e) (ofFin n) (ofFin s))

theorem lift_step (h : 2 * m + 9 ≤ q) (ψ : Table m m) (c : Config (Sym m)) :
    (VN (lift h ψ)).step (fun x y => toFin h (c x y)) =
      fun x y => toFin h ((VN (rule ψ)).step c x y) := by
  funext x y
  rw [VN_step, VN_step]
  simp only [lift, ofFin_toFin]

#print axioms step_plane
#print axioms read
#print axioms lift_step
end CA.ReadoutFamily
