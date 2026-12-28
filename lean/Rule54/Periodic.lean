import Complete
import Universal.Composition

namespace Detector.Periodic
open Rule54 Rule54Lean SourceMachine U15Universal CA.Strip54 CA
open Detector.Program (bank)

structure Tile where
  h : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def pixel (s : Tile) (p b : Bool) (y : Int) : Bool :=
  (if p then if b then s.d else s.c else if b then s.b else s.a).testBit (y % s.h).toNat

def good (s : Tile) (r : Nat) : Prop :=
  0 < s.h ∧ (∀ b : Bool, pixel s false b 0 = b) ∧
  ∀ y ∈ List.range s.h, ∀ p l m q : Bool,
    (Rule.ofNat r).next (pixel s p m y) (pixel s p m (↑y-1)) (pixel s p q y)
      (pixel s p m (↑y+1)) (pixel s p l y) = pixel s (!p) (local54 l m q) y

instance (s : Tile) (r : Nat) : Decidable (good s r) := by unfold good; infer_instance

def layout (s : Tile) (p : Bool) (row : Row) : Config Bool :=
  fun x y => pixel s p (row x) y

theorem one {s : Tile} {r : Nat} (g : good s r) (p : Bool) (row : Row) :
    (Rule.ofNat r).ca.step (layout s p row) = layout s (!p) (step54 row) := by
  funext x y
  rw [Rule.step_eq]
  have hp : (0:Int) < s.h := by exact_mod_cast g.1
  have low := Int.emod_nonneg y (show (s.h : Int) ≠ 0 by omega)
  have high := Int.emod_lt_of_pos y hp
  have v := g.2.2 (y % s.h).toNat (List.mem_range.mpr (by omega))
    p (row (x-1)) (row x) (row (x+1))
  simp only [Int.toNat_of_nonneg low,pixel,Int.emod_emod,Int.emod_add_emod,Int.emod_sub_emod] at v
  exact v

/-- Two alternating encodings return to the sampling phase together. -/
theorem alternate {F : Config Bool → Config Bool} {E : Bool → Row → Config Bool}
    (advance : ∀ p u, F (E p u) = E (!p) (step54 u)) (row : Row) (t : Nat) :
    iter F (2*t) (E false row) = E false (iter step54 (2*t) row) := by
  induction t generalizing row with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,Nat.add_comm,iter_add,iter_add (f := step54)]
    change iter F (2*t) (F (F _)) = _
    rw [advance,advance,Bool.not_not,ih]
    rfl

theorem even_steps {s : Tile} {r : Nat} (g : good s r) (row : Row) (t : Nat) :
    iter (Rule.ofNat r).ca.step (2*t) (layout s false row) =
      layout s false (iter step54 (2*t) row) :=
  alternate (E := layout s) (one g) row t

theorem sample {s : Tile} {r : Nat} (g : good s r) (row : Row) (t : Nat) (x : Int) :
    iter (Rule.ofNat r).ca.step (4*t) (layout s false row) x 0 = steps (4*t) row x := by
  rw [show 4*t = 2*(2*t) by omega, even_steps g, same]
  exact g.2.1 _

def periodicStart (s : Tile) (c : Config Bool) (cut : Int) : Prop :=
  0 < s.h ∧ (∀ x y, c x (y+s.h) = c x y) ∧
  ∀ y, LeftPeriodic (fun i => c i y) 3 (4*(bank.offset 396 * Layout.P)) ∧
    RightPeriodic (fun i => c i y) cut (4*Layout.P)

theorem weak {s : Tile} {r : Nat} (g : good s r)
    {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    let u := input M z
    let c := layout s false (Layout.bit bank.cycle u)
    periodicStart s c (rightEnd u) ∧
    ((∃ k, Tag.StopsIn (sourceStep M) k z) ↔ reaches (Rule.ofNat r) c false) := by
  obtain ⟨l,h⟩ := bank.tails (input M z)
  refine ⟨⟨g.1,?_,fun y => ⟨⟨l.1,?_⟩,⟨h.1,?_⟩⟩⟩,(rule54_fixed_grid M z).trans ?_⟩
  · intro x y
    simp only [layout,pixel,Int.add_emod_right]
  · intro i hi
    exact congrArg (fun b => pixel s false b y) (l.2 i hi)
  · intro i hi
    exact congrArg (fun b => pixel s false b y) (h.2 i hi)
  · simp only [reaches,three,sample g,compiled,same_cycle,Stations.bit,Layout.bit]

def batch (s : Tile) (ns : List Nat) : List (Nat × Tile) := ns.map fun r => (r,s)
def cert : List (Nat × Tile) :=
  batch ⟨5,2,7,2,7⟩ (rules.take 8) ++
  batch ⟨6,14,13,14,13⟩ [3164] ++
  batch ⟨1,0,1,0,1⟩ ((List.range 4096).filter fun r => r &&& 3595 == 522) ++
  batch ⟨6,18,23,18,23⟩ [2709,2741,2773,2805] ++
  batch ⟨4,2,7,8,13⟩ [157,189,221,253] ++
  batch ⟨6,14,13,49,50⟩ [931]

section
-- Only the finite certificates require larger reduction limits.
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem valid : ∀ z ∈ cert, good z.2 z.1 := by decide +kernel

def allRules := previous ++ cert.map Prod.fst
theorem total : allRules.length = 118 ∧ (allRules.map representative).Nodup := by decide +kernel

end

theorem additional (a : Nat × Tile) (ha : a ∈ cert)
    {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    let u := input M z
    let c := layout a.2 false (Layout.bit bank.cycle u)
    periodicStart a.2 c (rightEnd u) ∧
    ((∃ k, Tag.StopsIn (sourceStep M) k z) ↔ reaches (Rule.ofNat a.1) c false) :=
  weak (valid a ha) M z

#print axioms valid
#print axioms total
#print axioms additional
end Detector.Periodic
