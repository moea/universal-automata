import Host
import HRepeat
import Trunk

/-! Realize the compressed two-run representation at the actual trunk scale.
Nothing is unrolled to the enormous count. -/
namespace CA.Wire
open Gate
open Trunk (count period halves base)
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

def pocket (D : Int) := bank D (base D) (Trunk.extra D) (count-Trunk.extra D)
def span : Int := 512*((count:Int)+1)

theorem pocket_ok (D : Int) (lo : 511+316*(count:Int) ≤ D) (hi : D ≤ 2*(period:Int)) :
    Strip (pocket D) (2*count) (-58) (-14) span D := by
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
  have t : D = (if D%2=0 then 512 else 511)+60*(count:Int)+2*halves D := by
    unfold halves HRoute.parity
    split <;> omega
  have pos : 0 < Trunk.extra D + (count-Trunk.extra D) := by
    rw [Nat.add_sub_of_le f.2.2]
    unfold count
    decide
  have h := bank_ok (2*count) D (base D) (Trunk.extra D) (count-Trunk.extra D)
    (by unfold count; decide) f.1 f.2.1 pos (by rw [total,j]; exact t)
  rw [j] at h
  exact h

theorem pocket_run (D : Int) (lo : 511+316*(count:Int) ≤ D) (hi : D ≤ 2*(period:Int))
    (b : Bool) :
    let n := (span+14+D).toNat
    run hostRule (2*n) (draw ((pocket D).idle 0 ++ packet (-14,-14) .eye b)) =
      draw ((pocket D).idle n ++ packet (span,span) .eye b) := by
  have h := (pocket_ok D lo hi).delivery.whole b
  simpa [westPort,port,Jack.showAt,packet] using h

def Rectangle (B l q : Int) (p : Point) : Prop :=
  2*l-11 ≤ p.1+p.2 ∧ p.1+p.2 ≤ 2*q+11 ∧
  -(2*B+127) ≤ p.1-p.2 ∧ p.1-p.2 ≤ 127

theorem Strip.inside {a : Link} {B l p q d : Int} (h : Strip a B l p q d)
    (t : Int) (z : Point) (hz : a.region t z) : Rectangle B l q z := by
  rcases hz with u|u
  · have l := h.start.fixed _ u
    have r := h.stop.fixed _ u
    have up := h.top.fixed _ u
    have down := h.bottom.fixed _ u
    simp only [east,west,north,south,Rectangle] at l r up down ⊢
    omega
  · have l := h.start.moving _ _ u
    have r := h.stop.moving _ _ u
    have up := h.top.moving _ _ u
    have down := h.bottom.moving _ _ u
    simp only [east,west,north,south,Rectangle] at l r up down ⊢
    omega

theorem pocket_rectangle (D : Int) (lo : 511+316*(count:Int) ≤ D) (hi : D ≤ 2*(period:Int))
    (t : Int) (z : Point) (hz : (pocket D).region t z) :
    -127 ≤ z.1+z.2 ∧ z.1+z.2 ≤ 2*span+11 ∧
    -(4*(count:Int)+127) ≤ z.1-z.2 ∧ z.1-z.2 ≤ 127 := by
  have b := (pocket_ok D lo hi).inside t z hz
  unfold Rectangle at b
  omega

theorem pocket_all_ticks (D : Int) (lo : 511+316*(count:Int) ≤ D) (hi : D ≤ 2*(period:Int))
    (b : Bool) (k : Nat) (hk : k ≤ 2*(span+14+D).toNat) (p : Point)
    (hp : run hostRule k ((pocket D).initial b) p.1 p.2 ≠ decide (k%2=1)) :
    -128 ≤ p.1+p.2 ∧ p.1+p.2 ≤ 2*span+12 ∧
    -(4*(count:Int)+128) ≤ p.1-p.2 ∧ p.1-p.2 ≤ 128 := by
  obtain ⟨z,hz,h⟩ := (pocket_ok D lo hi).delivery.all_ticks b k (by omega) p hp
  have r := pocket_rectangle D lo hi _ z h
  unfold Close at hz
  omega

end CA.Wire
