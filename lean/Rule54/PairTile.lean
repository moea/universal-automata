import Universal.Bend
import Universal.Rule110

/-! For a two-column encoding, adjacent source bits determine each
intermediate boundary pair. The local check uses just three bits to
restore the code after two ticks. Rule 54 and Rule 110 differ in their
truth tables, tile data and readout heights. -/
namespace CA.PairTile

structure Tile where
  h : Nat
  left0 : Nat
  right0 : Nat
  left1 : Nat
  right1 : Nat

def pix (s : Tile) (b j : Bool) (y : Int) : Bool :=
  (if b then if j then s.right1 else s.left1
   else if j then s.right0 else s.left0).testBit (y % s.h).toNat

/-- At the boundary between a and b take the right pixel of a (j=true)
or the left pixel of b (j=false), after a single tick. -/
def half (s : Tile) (r : Nat) (a b j : Bool) (y : Int) : Bool :=
  let m := if j then a else b
  (Rule.ofNat r).next (pix s m j y) (pix s m j (y-1))
    (pix s b (!j) y) (pix s m j (y+1)) (pix s a (!j) y)

def result (s : Tile) (r : Nat) (l m q j : Bool) (y : Int) : Bool :=
  let middle := if j then half s r m q j else half s r l m j
  (Rule.ofNat r).next (middle y) (middle (y-1)) (half s r m q (!j) y)
    (middle (y+1)) (half s r l m (!j) y)

/-- The left cell at the readout height gives the complemented bit. -/
def Good (f : Elementary) (readout : Int) (s : Tile) (r : Nat) : Prop :=
  0 < s.h ∧ (∀ b : Bool, pix s b false readout = !b) ∧
  ∀ y ∈ List.range s.h, ∀ l m q j : Bool,
    result s r l m q j y = pix s (f l m q) j y

instance (f : Elementary) (readout : Int) (s : Tile) (r : Nat) :
    Decidable (Good f readout s r) := by unfold Good; infer_instance

theorem result_mod (s : Tile) (r : Nat) (l m q j : Bool) (y : Int) :
    result s r l m q j (y % s.h) = result s r l m q j y := by
  have h (a b i : Bool) (z : Int) :
      half s r a b i (z % s.h) = half s r a b i z := by
    simp only [half,pix,Int.emod_emod,Int.emod_add_emod,Int.emod_sub_emod]
  have h' (a b i : Bool) (z w : Int) (e : z % s.h = w % s.h) :
      half s r a b i z = half s r a b i w := by
    rw [← h a b i z, e, h]
  cases j <;> simp only [result,Bool.false_eq_true,ite_false,ite_true,h,
    h' _ _ _ _ _ (Int.emod_sub_emod y s.h 1),h' _ _ _ _ _ (Int.emod_add_emod y s.h 1)]

theorem all_rows {f : Elementary} {z : Int} {s : Tile} {r : Nat}
    (g : Good f z s r) (l m q j : Bool) (y : Int) :
    result s r l m q j y = pix s (f l m q) j y := by
  have hp : (0:Int) < s.h := by exact_mod_cast g.1
  have low := Int.emod_nonneg y (show (s.h : Int) ≠ 0 by omega)
  have high := Int.emod_lt_of_pos y hp
  have v := g.2.2 (y % s.h).toNat (List.mem_range.mpr (by omega)) l m q j
  rw [Int.toNat_of_nonneg low,result_mod] at v
  simpa only [pix,Int.emod_emod] using v

def layout (s : Tile) (row : Int → Bool) : Config Bool :=
  fun x y => pix s (row (x/2)) (decide (x%2 = 1)) y

theorem left (s : Tile) (row : Int → Bool) (x y : Int) :
    layout s row (2*x) y = pix s (row x) false y := by
  simp [layout,show 2*x/2=x by omega,show 2*x%2=0 by omega]

theorem right (s : Tile) (row : Int → Bool) (x y : Int) :
    layout s row (2*x+1) y = pix s (row x) true y := by
  simp [layout,show (2*x+1)/2=x by omega,show (2*x+1)%2=1 by omega]

theorem odd_left (s : Tile) (r : Nat) (row : Int → Bool) (x y : Int) :
    (Rule.ofNat r).ca.step (layout s row) (2*x) y =
    half s r (row (x-1)) (row x) false y := by
  rw [Rule.step_eq,show 2*x-1=2*(x-1)+1 by omega]
  simp only [left,right]
  rfl

theorem odd_right (s : Tile) (r : Nat) (row : Int → Bool) (x y : Int) :
    (Rule.ofNat r).ca.step (layout s row) (2*x+1) y =
    half s r (row x) (row (x+1)) true y := by
  rw [Rule.step_eq,show 2*x+1+1=2*(x+1) by omega,Int.add_sub_cancel]
  simp only [left,right]
  rfl

theorem two {f : Elementary} {z : Int} {s : Tile} {r : Nat}
    (g : Good f z s r) (row : Int → Bool) :
    (Rule.ofNat r).ca.step ((Rule.ofNat r).ca.step (layout s row)) = layout s (rowStep f row) := by
  funext u y
  obtain ⟨x,h⟩ : ∃ x : Int, u=2*x ∨ u=2*x+1 := ⟨u/2,by omega⟩
  rcases h with h|h
  · rw [h,left,Rule.step_eq,show 2*x-1=2*(x-1)+1 by omega]
    simp only [odd_left,odd_right,Int.sub_add_cancel]
    exact all_rows g (row (x-1)) (row x) (row (x+1)) false y
  · rw [h,right,Rule.step_eq,show 2*x+1+1=2*(x+1) by omega,Int.add_sub_cancel]
    simp only [odd_left,odd_right,Int.add_sub_cancel]
    exact all_rows g (row (x-1)) (row x) (row (x+1)) true y

end CA.PairTile
