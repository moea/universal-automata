import Logspace
import LogspaceMachine

/-!
An obstruction for the original Rule 54 compiler. A witness of length
2^(2C+1)-1 defeats an output bound of 2^(C(log₂(n+1)+1)), simultaneously
for every choice of spatial origin, cuts and tail periods.
-/
namespace Detector.InputSize
open Rule54Lean Rule54 SourceMachine U15Universal
open Detector.Program (bank)

private theorem crossing (C : Nat) : C*(C+C+1+1) ≤ 2^(C+C+1) := by
  have h : C+1 ≤ 2^C := Nat.lt_two_pow_self
  have h' := Nat.mul_le_mul (show C ≤ 2^C by omega) h
  rw [show C+C+1+1 = (C+1)+(C+1) by omega,Nat.mul_add,Nat.pow_succ,Nat.pow_add]
  omega

/-- Even on a fixed machine in a fixed initial state, every coefficient C
fails. Only the explicit presentation of the original compiled row is at
issue. The compact queue compiler changes the row. -/
theorem obstruction {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) (C : Nat) :
    ∃ w : List Bool, ∀ x y p q : Int,
      LeftPeriodic (Layout.bit bank.cycle (input M (i,Loader.inputTape w))) x p →
      RightPeriodic (Layout.bit bank.cycle (input M (i,Loader.inputTape w))) y q →
      2^(C*((w.length+1).log2+1)) < (y-x-1).toNat := by
  let k := C+C+1
  have big : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by unfold k; omega)
  let w := false :: List.replicate (2^k-2) false
  have size : w.length+1 = 2^k := by
    unfold w
    rw [List.length_cons,List.length_replicate]
    omega
  refine ⟨w,fun x y p q l r => ?_⟩
  apply Nat.lt_of_lt_of_le _ (middle_lower M i (Loader.inputTape w) l r)
  apply Nat.pow_lt_pow_right (by decide)
  rw [size,Nat.log2_two_pow]
  have h : C*(k+1) ≤ 2^k := crossing C
  simp only [w,Loader.inputTape_cons,List.length_nil,List.length_replicate]
  omega

/-- A single input defeats even input-specific deterministic machines
with the proposed configuration bound. Allow the output to include the
tails and arbitrary extra bits as well as the explicit middle. -/
theorem no_small_printer {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) (C : Nat) :
    ∃ w : List Bool, ∀ x y p q : Int,
      LeftPeriodic (Layout.bit bank.cycle (input M (i,Loader.inputTape w))) x p →
      RightPeriodic (Layout.bit bank.cycle (input M (i,Loader.inputTape w))) y q →
      ∀ (α : Type) (tick : α → Option (α × Option Bool)) (a : α) (out : List Bool),
        Transducer.Runs tick a out →
        Transducer.Bounded tick a (2^(C*((w.length+1).log2+1))) →
        out.length < (y-x-1).toNat := by
  obtain ⟨w,h⟩ := obstruction M i C
  exact ⟨w,fun x y p q l r _ _ _ _ run bound =>
    Nat.lt_of_le_of_lt (run.length_le bound) (h x y p q l r)⟩

/-- In particular no writer in the model used by the compact loader
can print even the middle of the original starting rows. -/
theorem not_logspace {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n)
    (f : List Bool → List Bool)
    (presents : ∀ w, ∃ x y p q : Int,
      LeftPeriodic (Layout.bit bank.cycle (input M (i,Loader.inputTape w))) x p ∧
      RightPeriodic (Layout.bit bank.cycle (input M (i,Loader.inputTape w))) y q ∧
      (y-x-1).toNat ≤ (f w).length) : ¬Loader.Logspace f := by
  rintro ⟨writer,c,C,h⟩
  obtain ⟨w,short⟩ := no_small_printer M i C
  obtain ⟨x,y,p,q,l,r,enough⟩ := presents w
  exact Nat.not_lt_of_ge enough (short x y p q l r _ _ _ _ (h w).1 (h w).2)

end Detector.InputSize
