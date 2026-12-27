import Periodic

/-! One Rule 54 cell occupies two columns. At odd times the cells on
each side of a block boundary can be computed from just the two bits
meeting there. Two ticks restore the block code on the next source row. -/
namespace Detector.Pairs
open Rule54 Rule54Lean SourceMachine U15Universal CA.Strip54 CA
open Detector.Program (bank)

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

def good (s : Tile) (r : Nat) : Prop :=
  0 < s.h ∧ (∀ b : Bool, pix s b false 0 = !b) ∧
  ∀ y ∈ List.range s.h, ∀ l m q j : Bool,
    result s r l m q j y = pix s (local54 l m q) j y

instance (s : Tile) (r : Nat) : Decidable (good s r) := by unfold good; infer_instance

theorem result_mod (s : Tile) (r : Nat) (l m q j : Bool) (y : Int) :
    result s r l m q j (y % s.h) = result s r l m q j y := by
  have h (a b i : Bool) (z : Int) :
      half s r a b i (z % s.h) = half s r a b i z := by
    simp only [half,pix,Int.emod_emod,Int.emod_add_emod,Int.emod_sub_emod]
  have h' (a b i : Bool) (z w : Int) (e : z % s.h = w % s.h) :
      half s r a b i z = half s r a b i w := by
    rw [← h a b i z, e, h]
  cases j <;> simp only [result,Bool.false_eq_true,if_false,if_true,h,
    h' _ _ _ _ _ (Int.emod_sub_emod y s.h 1),h' _ _ _ _ _ (Int.emod_add_emod y s.h 1)]

theorem all_rows {s : Tile} {r : Nat} (g : good s r) (l m q j : Bool) (y : Int) :
    result s r l m q j y = pix s (local54 l m q) j y := by
  have hp : (0:Int) < s.h := by exact_mod_cast g.1
  have low := Int.emod_nonneg y (show (s.h : Int) ≠ 0 by omega)
  have high := Int.emod_lt_of_pos y hp
  have v := g.2.2 (y % s.h).toNat (List.mem_range.mpr (by omega)) l m q j
  rw [Int.toNat_of_nonneg low,result_mod] at v
  simpa only [pix,Int.emod_emod] using v

def layout (s : Tile) (row : Row) : Config Bool :=
  fun x y => pix s (row (x/2)) (decide (x%2 = 1)) y

theorem left (s : Tile) (row : Row) (x y : Int) :
    layout s row (2*x) y = pix s (row x) false y := by
  simp [layout,show 2*x/2=x by omega,show 2*x%2=0 by omega]

theorem right (s : Tile) (row : Row) (x y : Int) :
    layout s row (2*x+1) y = pix s (row x) true y := by
  simp [layout,show (2*x+1)/2=x by omega,show (2*x+1)%2=1 by omega]

theorem odd_left (s : Tile) (r : Nat) (row : Row) (x y : Int) :
    (Rule.ofNat r).ca.step (layout s row) (2*x) y =
    half s r (row (x-1)) (row x) false y := by
  rw [Rule.step_eq,show 2*x-1=2*(x-1)+1 by omega]
  simp only [left,right]
  rfl

theorem odd_right (s : Tile) (r : Nat) (row : Row) (x y : Int) :
    (Rule.ofNat r).ca.step (layout s row) (2*x+1) y =
    half s r (row x) (row (x+1)) true y := by
  rw [Rule.step_eq,show 2*x+1+1=2*(x+1) by omega,Int.add_sub_cancel]
  simp only [left,right]
  rfl

theorem two {s : Tile} {r : Nat} (g : good s r) (row : Row) :
    (Rule.ofNat r).ca.step ((Rule.ofNat r).ca.step (layout s row)) = layout s (step54 row) := by
  funext u y
  obtain ⟨x,h⟩ : ∃ x : Int, u=2*x ∨ u=2*x+1 := ⟨u/2,by omega⟩
  rcases h with h|h
  · rw [h,left,Rule.step_eq,show 2*x-1=2*(x-1)+1 by omega]
    simp only [odd_left,odd_right,Int.sub_add_cancel]
    exact all_rows g (row (x-1)) (row x) (row (x+1)) false y
  · rw [h,right,Rule.step_eq,show 2*x+1+1=2*(x+1) by omega,Int.add_sub_cancel]
    simp only [odd_left,odd_right,Int.add_sub_cancel]
    exact all_rows g (row (x-1)) (row x) (row (x+1)) true y

theorem orbit {s : Tile} {r : Nat} (g : good s r) (row : Row) (t : Nat) :
    iter (Rule.ofNat r).ca.step (2*t) (layout s row) = layout s (iter step54 t row) := by
  induction t generalizing row with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,Nat.add_comm,iter_add]
    change iter _ (2*t) ((Rule.ofNat r).ca.step ((Rule.ofNat r).ca.step _)) = _
    rw [two g,ih]
    rfl

def batch (s : Tile) (ns : List Nat) : List (Nat × Tile) := ns.map fun r => (r,s)

def cert : List (Nat × Tile) :=
  batch ⟨6,21,21,4,4⟩ [398,430,462,494] ++
  batch ⟨5,23,0,20,0⟩ [898,914,930,946] ++
  batch ⟨6,63,0,48,0⟩ [902,934,966,998]

section
-- Only the finite certificates require larger reduction limits.
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem valid : ∀ z ∈ cert, good z.2 z.1 := by decide +kernel

def allRules := Periodic.allRules ++ cert.map Prod.fst
theorem total : allRules.length = 129 ∧ (allRules.map representative).Nodup := by decide +kernel

/-- Count the numbered rules as well. Exactly two are their own exchange. -/
def exchangeNumber (r : Nat) := (Rule.ofNat r).exch.number

theorem numbered :
    allRules.filter (fun r => exchangeNumber r == r) = [3164,931] ∧
    (allRules ++ allRules.map exchangeNumber).eraseDups.length = 256 := by decide +kernel

end

theorem sample {s : Tile} {r : Nat} (g : good s r) (row : Row) (t : Nat) (x : Int) :
    iter (Rule.ofNat r).ca.step (8*t) (layout s row) (2*x) 0 = !(steps (4*t) row x) := by
  rw [show 8*t = 2*(4*t) by omega,orbit g,same,left]
  exact g.2.1 _

def start (s : Tile) (c : Config Bool) (cut : Int) : Prop :=
  0 < s.h ∧ (∀ x y, c x (y+s.h) = c x y) ∧
  ∀ y, LeftPeriodic (fun i => c i y) 7 (2*(4*(bank.offset 396 * Layout.P))) ∧
    RightPeriodic (fun i => c i y) (2*cut) (2*(4*Layout.P))

theorem tails (s : Tile) (u : List Bool) :
    start s (layout s (Layout.bit bank.cycle u)) (rightEnd u) ↔ 0 < s.h := by
  obtain ⟨l,h⟩ := bank.tails u
  refine ⟨fun hs => hs.1,fun hs => ⟨hs,?_,fun y => ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩⟩
  · intro x y
    simp only [layout,pix,Int.add_emod_right]
  · exact Int.mul_pos (by decide) l.1
  · intro i hi
    let p := 4*(bank.offset 396 * Layout.P)
    have e : (i-2*p)/2 = i/2-p := by omega
    have f : (i-2*p)%2 = i%2 := by omega
    dsimp only [p] at e f
    simp only [layout,e,f,l.2 (i/2) (by omega)]
  · exact Int.mul_pos (by decide) h.1
  · intro i hi
    unfold rightEnd at hi
    let p := 4*Layout.P
    have e : (i+2*p)/2 = i/2+p := by omega
    have f : (i+2*p)%2 = i%2 := by omega
    dsimp only [p] at e f
    simp only [layout,e,f,h.2 (i/2) (by omega)]

/-- The readout is inverted and occupies every second column.
The source detector samples every fourth step, hence every eighth tick here. -/
def detects (r : Rule) (c : Config Bool) : Prop :=
  ∃ (t : Nat) (j : Int),
    let x := 4 * origin (bank.slot j) + 3
    let row := fun i => iter r.ca.step (8*t) c (2*i) 0
    row x = true ∧ row (x+33554430) = true ∧ row (x+33594414) = true

theorem additional (a : Nat × Tile) (ha : a ∈ cert)
    {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    let u := input M z
    let c := layout a.2 (Layout.bit bank.cycle u)
    start a.2 c (rightEnd u) ∧
    ((∃ k, Tag.StopsIn (sourceStep M) k z) ↔ detects (Rule.ofNat a.1) c) := by
  have g := valid a ha
  refine ⟨(tails _ _).mpr g.1,(rule54_fixed_grid M z).trans ?_⟩
  simp only [detects,three,sample g,compiled,same_cycle,Stations.bit,Layout.bit,Bool.not_eq_true']

#print axioms additional
#print axioms valid
#print axioms total
#print axioms numbered
#print axioms orbit
end Detector.Pairs
