import PairTile
import Window

/-! One Rule 54 cell occupies two columns. At odd times the cells on
each side of a block boundary can be computed from just the two bits
meeting there. Two ticks restore the block code on the next source row. -/
namespace Detector.Pairs
open Rule54 Rule54Lean SourceMachine U15Universal CA.Strip54 CA
open Detector.Program (bank)

export CA.PairTile (Tile pix layout left right half odd_left odd_right)

abbrev good := CA.PairTile.Good local54 0

theorem two {s : Tile} {r : Nat} (g : good s r) (row : Row) :
    (Rule.ofNat r).ca.step ((Rule.ofNat r).ca.step (layout s row)) = layout s (step54 row) :=
  CA.PairTile.two g row

theorem orbit {s : Tile} {r : Nat} (g : good s r) (row : Row) (t : Nat) :
    iter (Rule.ofNat r).ca.step (2*t) (layout s row) = layout s (iter step54 t row) := by
  exact iter_scaled (F := (Rule.ofNat r).ca.step) (f := step54) (g := 2) (E := layout s) (two g) t row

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

def allRules := Window.allRules ++ cert.map Prod.fst
theorem total : allRules.length = 165 ∧ (allRules.map representative).Nodup := by decide +kernel

/-- Count the numbered rules as well. Exactly six are their own exchange. -/
def exchangeNumber (r : Nat) := (Rule.ofNat r).exch.number

theorem numbered :
    allRules.filter (fun r => exchangeNumber r == r) = [3164,931,2646,2614,1449,1481] ∧
    (allRules ++ allRules.map exchangeNumber).eraseDups.length = 324 := by decide +kernel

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
    row x = true ∧ row (x+644346) = true ∧ row (x+684330) = true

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
