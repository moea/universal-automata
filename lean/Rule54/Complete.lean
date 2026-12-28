import Result
import Physical
import Rule54Native

/-! Fixed local halting observation on the full Rule 54 orbit and on each
of the nine strips. Rule54Native is the upstream interface name.
The default build supplies its theorem from kernel-checked proof batches. -/
namespace Detector
open Rule54 Rule54Lean SourceMachine U15Universal CA.Strip54
open Program (bank)
open CA

theorem full_geometry {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    bank.Geometry (input M z) := by
  rw [compiled]
  exact geometry NativeReplay.all_collisions.1 NativeReplay.all_collisions.2 _ _

/-- One fixed pattern on one input-independent grid. The row begins
with the original upstream encoding including its two periodic tails. -/
theorem rule54_grid_range (gap : Gap) {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    (∃ k, Tag.StopsIn (sourceStep M) k z) ↔
    ∃ (t : Nat) (j : Int), threeAt gap
      (steps (4*t) (Stations.bit 0 (UniversalCheckpoint.initialTape M z)))
      (4*origin (bank.slot j)+3) := by
  refine (halting_iff M z).trans ((bank.detect gap (full_geometry M z)).trans ?_)
  simp only [Bank.orbit,compiled,same_cycle,Stations.bit,Layout.bit,steps_ungroup,elementary]

/-- Theorem E uses the lower endpoint allowed by the collision and flight bounds. -/
theorem rule54_fixed_grid {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    (∃ k, Tag.StopsIn (sourceStep M) k z) ↔
    ∃ (t : Nat) (j : Int), three
      (steps (4*t) (Stations.bit 0 (UniversalCheckpoint.initialTape M z)))
      (4*origin (bank.slot j)+3) :=
  rule54_grid_range shortGap M z

/-- All nine strips, with the same offsets and sampling period as Rule 54. -/
theorem nine_fixed_grid :
    ∀ r ∈ rules, ∀ {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape),
      (∃ k, Tag.StopsIn (sourceStep M) k z) ↔ sampled bank r (input M z) :=
  nine full_geometry

/-- The finite description consists of two periodic half-strips, the
finite intervening rectangle and a constant exterior. -/
def periodicStrip (c : Config Bool) (background : Bool) (cut : Int) : Prop :=
  (∀ x y, y < 0 ∨ 3 < y → c x y = background) ∧
  ∀ y, LeftPeriodic (fun i => c i y) 3 (4*(bank.offset 396 * Layout.P)) ∧
    RightPeriodic (fun i => c i y) cut (4*Layout.P)

def rightEnd (u : List Bool) : Int := 4*(((u.length:Int)+1)*Layout.P)

theorem strip_start (r : Nat) (u : List Bool) :
    periodicStrip (plane bank r u) false (rightEnd u) := by
  obtain ⟨l,h⟩ := bank.tails u
  refine ⟨fun x y hy => outside r _ y hy,fun y => ⟨⟨l.1,?_⟩,⟨h.1,?_⟩⟩⟩
  · intro i hi
    exact congrArg (fun b => col r b y) (l.2 i hi)
  · intro i hi
    exact congrArg (fun b => col r b y) (h.2 i hi)

/-- The horizontal coordinate is affine with stride equal in magnitude
to the left period. Time has stride four and the row is fixed at zero. -/
theorem grid_affine (j : Int) :
    4 * origin (bank.slot j) + 3 =
      4 * origin (bank.slot 0) + 3 - j * (4 * (bank.offset 396 * Layout.P)) := by
  simp only [origin,Bank.slot,Int.zero_mul,Int.add_zero,Int.neg_mul,Int.add_mul,
    Int.mul_neg,Int.mul_add,Int.mul_assoc]
  rw [Int.mul_left_comm 4 j]
  omega

/-- Fixed pattern and affine grid, with no inspection of the input
by the observer. Flipping all bits also flips the target pattern. -/
def reaches (r : Rule) (c : Config Bool) (b : Bool) : Prop :=
  ∃ (t : Nat) (j : Int),
    let x := 4 * origin (bank.slot j) + 3
    let row := fun i => iter r.ca.step (4*t) c i 0
    row x = b ∧ row (x+644346) = b ∧ row (x+684330) = b

theorem nine_weak (r : Nat) (hr : r ∈ rules)
    {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    let u := input M z
    let c := plane bank r u
    periodicStrip c false (rightEnd u) ∧
    ((∃ k, Tag.StopsIn (sourceStep M) k z) ↔ reaches (Rule.ofNat r) c false) := by
  exact ⟨strip_start r _,nine_fixed_grid r hr M z⟩

theorem exchanged (r : Nat) (hr : r ∈ rules)
    {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    let u := input M z
    let c := neg (plane bank r u)
    periodicStrip c true (rightEnd u) ∧
    ((∃ k, Tag.StopsIn (sourceStep M) k z) ↔ reaches (Rule.ofNat r).exch c true) := by
  obtain ⟨⟨bg,tails⟩,eq⟩ := nine_weak r hr M z
  refine ⟨⟨?_,?_⟩,eq.trans ?_⟩
  · intro x y h
    simp [neg,bg x y h]
  · intro y
    obtain ⟨l,h⟩ := tails y
    exact ⟨⟨l.1,fun i hi => congrArg Bool.not (l.2 i hi)⟩,
           ⟨h.1,fun i hi => congrArg Bool.not (h.2 i hi)⟩⟩
  · simp only [reaches,Rule.iter_exch,neg,Bool.not_eq_true']

#print axioms nine_weak
#print axioms exchanged
#print axioms full_geometry
#print axioms rule54_fixed_grid
#print axioms nine_fixed_grid
end Detector
