import Universal.Rules

/-! A sufficient fragment of Definition 2. The input is three finite words.
A fixed table maps a window of three consecutive bits and its position to a block.
An affine grid samples a finite horizontal pattern. All table domains are finite. -/
namespace CA.Weak

/-- The left period ends at 3 (stored backwards), the middle starts at 4.
Translating a source row does not change occurrence anywhere in its orbit. -/
structure Words where
  l : Nat
  m : Nat
  r : Nat
  left : Fin (l+1) → Bool
  middle : Fin m → Bool
  right : Fin (r+1) → Bool

def Words.read (a : Words) (x : Int) : Bool :=
  if x ≤ 3 then a.left (Fin.ofNat _ (3-x).toNat)
  else if h : (x-4).toNat < a.m then a.middle ⟨_,h⟩
  else a.right (Fin.ofNat _ ((x-4).toNat-a.m))

/-- Repeat vertically, isolate a strip, or cap a periodic upper half-plane.
The exterior level still receives the source window and horizontal residue.
The particular strip and tower tables make this level constant. -/
inductive Shape where
  | repeatAll | strip | tower

abbrev Index (n : Int) := {i : Int // 0 ≤ i ∧ i < n}

/-- One source bit occupies `w` physical columns. The table receives the
source column modulo `period`, the physical column within its block, and
the vertical level. Thus a source period of length L gives a horizontal
period of at most w * L * period away from the two cuts. -/
structure Stamp where
  w : Int
  h : Int
  hw : 0 < w
  hh : 0 < h
  mirror : Bool
  shape : Shape
  period : Int
  hp : 0 < period
  pixel : Bool → Bool → Bool → Index period → Index w → Index (2*h+1) → Bool

def residue (x n : Int) (hn : 0 < n) : Index n :=
  ⟨x % n, Int.emod_nonneg _ (Int.ne_of_gt hn), Int.emod_lt_of_pos _ hn⟩

def level (s : Shape) (h : Int) (hh : 0 < h) (y : Int) : Index (2*h+1) :=
  let i := residue y h hh
  match s with
  | .repeatAll => ⟨i.val, by have := i.property; omega⟩
  | .strip => if a : 0 ≤ y ∧ y < h then ⟨y, by omega⟩ else ⟨2*h, by omega⟩
  | .tower => if y < h then ⟨i.val, by have := i.property; omega⟩
    else if b : h ≤ y ∧ y < 2*h then ⟨y, by omega⟩ else ⟨2*h, by omega⟩

def Stamp.paint (s : Stamp) (a : Int → Bool) : Config Bool := fun x y =>
  let j := x / s.w
  let i := if s.mirror then -j else j
  s.pixel (a (i-1)) (a i) (a (i+1)) (residue i s.period s.hp)
    (residue x s.w s.hw) (level s.shape s.h s.hh y)

/-- Grid origin (x,y,d), generators (dx,0,0) and (sx,sy,g).
The pattern entries give horizontal offsets and required colours. -/
structure Test where
  x : Int
  y : Int
  dx : Int
  sx : Int
  sy : Int
  g : Nat
  d : Nat
  delay : d < g
  n : Nat
  offset : Fin n → Int
  color : Fin n → Bool

theorem Test.nonnegative (a : Test) (k : Int) :
    0 ≤ (a.g : Int)*k+a.d ↔ 0 ≤ k := by
  have := a.delay
  constructor
  · intro h
    by_cases neg : 0 ≤ k
    · exact neg
    have := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega)
      (show 0 ≤ (a.g : Int) by omega)
    rw [Int.mul_neg, Int.mul_one] at this
    omega
  · intro h
    have := Int.mul_nonneg (show 0 ≤ (a.g : Int) by omega) h
    omega

def Test.hit (a : Test) (r : Rule) (c : Config Bool) : Prop :=
  ∃ (k : Nat) (i : Int), ∀ j,
    iter r.ca.step (a.g*k+a.d) c (a.x+a.dx*i+a.sx*k+a.offset j) (a.y+a.sy*k) = a.color j

/-- The literal integer grid of Definition 2, restricted to nonnegative
physical times. The coefficient of each generator is an arbitrary integer. -/
def Test.onGrid (a : Test) (r : Rule) (c : Config Bool) : Prop :=
  ∃ k i : Int, 0 ≤ (a.g : Int)*k+a.d ∧ ∀ j,
    iter r.ca.step ((a.g : Int)*k+a.d).toNat c
      (a.x+a.dx*i+a.sx*k+a.offset j) (a.y+a.sy*k) = a.color j

theorem Test.hit_iff_grid (a : Test) (r : Rule) (c : Config Bool) :
    a.hit r c ↔ a.onGrid r c := by
  have time (k : Nat) : ((a.g : Int)*k+a.d).toNat = a.g*k+a.d := by
    rw [← Int.natCast_mul,← Int.natCast_add,Int.toNat_natCast]
  constructor
  · rintro ⟨k,i,h⟩
    refine ⟨k,i,(a.nonnegative _).mpr (by omega),?_⟩
    rw [time]
    exact h
  · rintro ⟨k,i,h,p⟩
    have hk := (a.nonnegative k).mp h
    refine ⟨k.toNat,i,?_⟩
    rw [←time,Int.toNat_of_nonneg hk]
    exact p

def Test.flip (a : Test) : Test := {a with color := fun j => !(a.color j)}
def Stamp.flip (s : Stamp) : Stamp := {s with pixel := fun l b r i x y => !(s.pixel l b r i x y)}

theorem Test.exchange (a : Test) (r : Rule) (s : Stamp) (row : Int → Bool) :
    a.hit r (s.paint row) ↔ a.flip.hit r.exch (s.flip.paint row) := by
  have e : s.flip.paint row = neg (s.paint row) := rfl
  have flip_iff (b c : Bool) : (!b) = (!c) ↔ b = c := by cases b <;> cases c <;> decide
  simp only [hit, flip, e, Rule.iter_exch, neg, flip_iff]

end CA.Weak
