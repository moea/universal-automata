import HPhysical

/-! An extra 50 steps on the entrance ray put both cuts beyond the
fixed support fence, including the 14-step adapter margin. -/
namespace CA.Wire
open Gate
open Trunk (count period halves base)
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000

def leading (D : Int) := delay 50 64 512 0 (HRoute.parity D)
theorem leading_ok (B D : Int) (hi : 256 ≤ B) :
    Strip (leading D) B (-64) (-64) 576 (HRoute.parity D) := by
  have lb : 511 ≤ HRoute.parity D := by unfold HRoute.parity; split <;> decide
  have h := delay_ok 50 64 512 0 (HRoute.parity D)
    (by decide) (by decide) (by decide) (by omega) (by omega)
  have f := delay_fences 50 64 512 0 (HRoute.parity D)
    (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨?_,by omega,f.1,f.2,?_,?_⟩
  · rw [show 576-(-64)+HRoute.parity D=50+14+512+HRoute.parity D+64 by omega]
    exact h
  all_goals unfold leading delay HRoute.parity
  all_goals split <;> simp
  all_goals first | unfold evenPath; close_fence | unfold oddPath; close_fence

def guarded (D : Int) := chain (leading D)
    ((diag 512).place (twoRuns (base D) (Trunk.extra D) (count-Trunk.extra D)))

theorem guarded_ok (D : Int) (lo : 511+316*(count:Int) ≤ D) (hi : D ≤ 2*(period:Int)) :
    Strip (guarded D) (2*count) (-64) (-64) span D := by
  have f : 128 ≤ base D ∧ base D+1 ≤ 2*(count:Int) ∧ Trunk.extra D ≤ count := by
    unfold base Trunk.extra halves HRoute.parity count
    unfold count at lo
    unfold period Trunk.pitch at hi
    split <;> omega
  have total : ((Trunk.extra D):Int)*(base D+1) + ((count-Trunk.extra D : Nat):Int)*base D = halves D := by
    rw [Int.mul_add,Int.mul_one,Int.natCast_sub f.2.2,Int.sub_mul]
    have b : (Trunk.extra D : Int) + (count:Int)*base D = halves D := by
      unfold Trunk.extra base
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by unfold count; decide))]
      unfold count; omega
    omega
  have j : (Trunk.extra D:Int)+((count-Trunk.extra D : Nat):Int) = count := by omega
  have t : D = HRoute.parity D + (60*(count:Int)+2*halves D) := by
    unfold halves HRoute.parity
    split <;> omega
  have pos : 0 < Trunk.extra D + (count-Trunk.extra D) := by
    rw [Nat.add_sub_of_le f.2.2]
    unfold count
    decide
  have a := leading_ok (2*count) D (by unfold count; decide)
  have b := (twoRuns_ok (2*count) (base D) f.1 f.2.1
    (Trunk.extra D) (count-Trunk.extra D) pos).translate 512
  rw [show (512:Int)+64=576 by decide,total,j,show 512+512*(count:Int)=span by
    unfold span; omega] at b
  have c := a.append b
  rw [←t] at c
  exact c

end CA.Wire
