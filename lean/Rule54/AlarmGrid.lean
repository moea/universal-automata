import FourCells
import QueueTransfer
import LogspaceCompile

/-! A three-site grid and an unrestricted four-site pattern on the same
finite perturbation of a periodic plane. The block table and both tests
are fixed before the machine and its input are chosen. -/
namespace CA.Weak.FourCells
open Alarm AlarmMachine

def grid (w i j : Int) (g : Nat) (hg : 0 < g) (a b : Bool) : Test :=
  ⟨i,w+j,w,0,0,g,0,hg,3,fun p => w*((p.val : Int)-1),fun p => if p.val = 1 then a else b⟩

theorem grid_three {w : Int} (hw : 0 < w) (i j : Int) (g : Nat) (hg : 0 < g) (a b : Bool) :
    (grid w i j g hg a b).Three := by
  refine ⟨rfl,?_⟩
  intro p q h
  have := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hw)
    (show w*((p.val : Int)-1) = w*((q.val : Int)-1) from h)
  exact Fin.ext (by omega)

theorem grid_iff (r : Rule) (w i j : Int) (g : Nat) (hg : 0 < g)
    (a b : Bool) (c : Config Bool) :
    (grid w i j g hg a b).onGrid r c ↔ Aligned r.ca w i j g a b c := by
  have addr (x d : Int) : i+w*x+w*d = w*(x+d)+i := by
    rw [Int.mul_add, Int.add_assoc, Int.add_comm i]
  rw [← Test.hit_iff_grid]
  simp only [Test.hit, grid, Nat.add_zero, Int.zero_mul, Int.add_zero, addr, Aligned]

def Both (r : Rule) : Prop :=
  ∃ (w D : Int) (ψ : Cell → Int → Int → Bool) (a b : Bool) (test : Test),
    0 < w ∧ 0 < D ∧ a ≠ b ∧ test.Three ∧
    Periodic w (enc w ψ (fun _ _ => blank)) ∧
    (∀ z, Outside (enc w ψ (seed blank (start z))) (enc w ψ (fun _ _ => blank))) ∧
    ∀ z, let c := enc w ψ (seed blank (start z))
         (z.halts ↔ test.onGrid r c) ∧
         (z.halts ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ stamps D a b,
           iter r.ca.step t c (X+p.1) (Y+p.2.1) = p.2.2)

theorem both {r : Rule} (h : IntrinsicallyUniversal r.ca) : Both r := by
  obtain ⟨w,D,i,j,g,ψ,a,b,hw,hd,hg,ne,_,per,finite,f⟩ := four_aligned h (vertical_radius r.ca)
  exact ⟨w,D,ψ,a,b,grid w i j g hg a b,hw,hd,ne,grid_three hw i j g hg a b,per,finite,
    fun z => ⟨(f z).1.trans (grid_iff r w i j g hg a b _).symm, (f z).2⟩⟩

open Rule54Lean SourceMachine UniversalCheckpoint Detector.Loader

/-- The source strip has a fixed left margin and at most 48 additional
symbols on the right per input bit, including the empty input. -/
theorem input_span {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) (v : List Bool) :
    ∀ x : Int, x < -((machineLeft M).length : Int) ∨ (48*v.length+480*n+76 : Int) < x →
      start ⟨n,M,i,inputTape v⟩ x = blank := by
  let t := initialTape M (i,inputTape v)
  have left : t.left.length = (machineLeft M).length := congrArg List.length (left_fixed M _)
  have right : t.right.length ≤ 48*v.length+480*n+76 := by
    have h := tape_upper M i (inputTape v)
    simp only [inputTape, List.length_nil, List.length_tail] at h
    unfold t inputTape
    omega
  intro x hx
  change AlarmMachine.row 0 0 t x = blank
  simp only [AlarmMachine.row, blank, Int.sub_zero, if_neg (show x ≠ 0 by omega),
    Prod.mk.injEq, and_true]
  cases x with
  | negSucc k => exact blank_left t k (by omega)
  | ofNat k =>
    change (k:Int) < _ ∨ _ < (k:Int) at hx
    cases k with
    | zero => omega
    | succ k => exact blank_right t k (by omega)

/-- Block coordinates give a strip of height exactly w. Outside this
rectangle the input and empty-input pictures agree, phase included. -/
theorem input_rectangle {β : Type} {w : Int} (hw : 0 < w) (ψ : Cell → Int → Int → β)
    {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) (v : List Bool) (x y : Int)
    (out : x < -((machineLeft M).length : Int)*w ∨ (48*v.length+480*n+77 : Int)*w ≤ x ∨
      y < 0 ∨ w ≤ y) :
    enc w ψ (seed blank (start ⟨n,M,i,inputTape v⟩)) x y =
      enc w ψ (seed blank (start ⟨n,M,i,inputTape []⟩)) x y := by
  simp only [enc, seed]
  split
  next hy =>
    have span : x/w < -((machineLeft M).length : Int) ∨ (48*v.length+480*n+76 : Int) < x/w := by
      rcases out with h|h|h|h
      · exact .inl (Int.ediv_lt_of_lt_mul hw h)
      · have := Int.le_ediv_of_mul_le hw h
        omega
      · have := Int.ediv_lt_of_lt_mul hw (a := y) (b := 0) (by simpa)
        omega
      · have := Int.le_ediv_of_mul_le hw (a := 1) (b := y) (by simpa)
        omega
    rw [input_span M i v _ span, input_span M i [] _ (by simp only [List.length_nil]; omega)]
  · rfl

/-- For a fixed machine, one constant bounds the height and the
horizontal radius per input bit, with one extra unit for startup. -/
theorem input_exterior {β : Type} {w : Int} (hw : 0 < w) (ψ : Cell → Int → Int → β)
    {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) :
    ∃ C : Nat, ∀ (v : List Bool) (x y : Int),
      x < -(C:Int)*(v.length+1) ∨ (C:Int)*(v.length+1) < x ∨ y < -(C:Int) ∨ (C:Int) < y →
      enc w ψ (seed blank (start ⟨n,M,i,inputTape v⟩)) x y =
        enc w ψ (seed blank (start ⟨n,M,i,inputTape []⟩)) x y := by
  let b : Int := (machineLeft M).length + 480*n + 77
  have hw' : 0 ≤ w := by omega
  have height : w ≤ b*w := by
    simpa using Int.mul_le_mul_of_nonneg_right (show 1 ≤ b by unfold b; omega) hw'
  refine ⟨(b*w).toNat, fun v x y h => input_rectangle hw ψ M i v x y ?_⟩
  have pad := Int.mul_le_mul_of_nonneg_right (show 48 ≤ b by unfold b; omega)
    (show 0 ≤ (v.length:Int) by omega)
  have bound (a : Int) (ha : a ≤ b*v.length+b) : a*w ≤ b*w*(v.length+1) := by
    rw [Int.mul_right_comm b w, Int.mul_add b, Int.mul_one]
    exact Int.mul_le_mul_of_nonneg_right ha hw'
  have left := bound (machineLeft M).length (by unfold b at *; omega)
  have right := bound (48*v.length+480*n+77) (by unfold b at *; omega)
  rw [Int.toNat_of_nonneg (show 0 ≤ b*w by omega), Int.neg_mul] at h
  rw [Int.neg_mul]
  omega

end CA.Weak.FourCells
