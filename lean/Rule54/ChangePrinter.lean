import WindowPrinter
import PrintedPlane
import PlanarLogspace

/-! A change bitmap uses one literal rectangle. Its coordinates are
absolute residues, just as for the tiles of the full plane. -/
namespace CA.Weak.Literal
open Detector.Loader InstanceBinary Rectangles Rectangles.Window

private def patch (base c : Config Bool) (n h : Nat) : Rectangle :=
  ⟨some (-(n:Int)),some n,some (-(h:Int)),some h,
    tile (fun x y => base x y ^^ c x y) (2*n) (2*h) (centered n) (centered h)⟩

private theorem exact_change {base c : Config Bool} {n h : Nat}
    (hn : 0 < n) (hh : 0 < h)
    (same : ∀ x y : Int, x < -(n:Int) ∨ n ≤ x ∨ y < -(h:Int) ∨ h ≤ y → base x y = c x y) :
    Bitmap base c (patch base c n h) := by
  have hw : 0 < 2*n := by omega
  have ht : 0 < 2*h := by omega
  constructor
  · exact tile_valid hw ht _ _ _
  · refine ⟨-(n:Int),-(h:Int),rfl,rfl,?_,?_⟩ <;> simp [patch,tile] <;> omega
  · funext x y
    simp only [flip,patch,Rectangle.covers,Option.all,Bool.and_eq_true,decide_eq_true_eq]
    split
    · rw [tile_read hw ht,centered_read n x (by omega) (by omega),
        centered_read h y (by omega) (by omega)]
      cases base x y <;> cases c x y <;> rfl
    · exact same x y (by omega)

/-- Compare every cell with the reference plane obtained on empty input.
The extra unit in each half-size puts the closed support guaranteed by
`LinearChanges` inside the half-open rectangle, even when C is zero. -/
theorem changePrinter {c : Bits → Config Bool} (hc : Query c)
    (h0 : Query (fun _ => c [])) (tiled : Tiled Generates c)
    (changes : Planar.LinearChanges c) : Changes Generates c := by
  obtain ⟨C,outside⟩ := changes
  obtain ⟨rs,_,rep⟩ := tiled
  let h := C+1
  let n := fun v : Bits => h * (v.length+1)
  have height : 0 < h := Nat.succ_pos _
  have positive (v : Bits) : 0 < n v := Nat.mul_pos height (Nat.succ_pos _)
  have width : Access (fun v _ => n v) :=
    ((Access.inputLen.add (Access.const 1)).mul h).congr (fun _ _ => Nat.mul_comm ..)
  refine ⟨c [],rs [],fun v => patch (c []) (c v) (n v) h,(2*h)*(2*h),
    (rep []).1,(rep []).2,middle h n width positive (h0.xor hc),fun v => ?_⟩
  refine ⟨exact_change (positive v) height ?_,?_,?_⟩
  · intro x y far
    apply Eq.symm
    apply outside v x y
    simp only [n,h,Nat.succ_mul,Int.natCast_add,Int.natCast_mul,Int.natCast_one] at far
    rw [Int.neg_mul]
    omega
  · change 2*h ≤ (2*h)*(2*h)
    exact Nat.le_mul_of_pos_right _ (by omega)
  · change (2*(h*(v.length+1)))*(2*h) ≤ (2*h)*(2*h)*(v.length+1)
    rw [← Nat.mul_assoc 2 h,Nat.mul_right_comm]
    exact Nat.le_refl _

#print axioms changePrinter
end CA.Weak.Literal
