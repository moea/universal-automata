import Universal.Stripe81.StripeBase

/-! Recover the two cells across each seam from a successful packed check. -/
namespace CA.Stripe

theorem getH {q : Seams} {t w : Nat}
    (h : (Shape.box 64 128).seamsOk q t w = true)
    (y : Int) (hy : 0 ≤ y) (hy' : y < 128) (a : Int) (ha : 0 ≤ a) (ha' : a < 2) :
    (Shape.box 64 128).cell w (a-1) y = (q.left t).testBit ((y+1).toNat * 66 + a.toNat) ∧
    (Shape.box 64 128).cell w (63+a) y = (q.right t).testBit ((y+1).toNat * 66 + a.toNat) := by
  have mask : (Shape.box 64 128).vmask.testBit ((y+1).toNat * 66 + a.toNat) = true := by
    rw [show (y+1).toNat = y.toNat + 1 by omega]
    exact Shape.ok_v (Shape.box_ok 64 128 (by decide) (by decide)) a.toNat y.toNat
      (by omega) (show y.toNat < 128 by omega)
  simp only [Shape.seamsOk, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1.1.1, ← h.1.1.2]
  simp only [Shape.cell, cellAt, Nat.testBit_and, mask, Bool.and_true, Nat.testBit_shiftRight,
    show (Shape.box 64 128).w = 66 by rfl, show (Shape.box 64 128).W = 64 by rfl,
    show a-1+1 = a by omega, true_and]
  congr 1
  omega

theorem getV {q : Seams} {t w : Nat}
    (h : (Shape.box 64 128).seamsOk q t w = true)
    (x : Int) (hx : 0 ≤ x) (hx' : x < 64) (a : Int) (ha : 0 ≤ a) (ha' : a < 2) :
    (Shape.box 64 128).cell w x (a-1) = (q.up t).testBit (a.toNat * 66 + (x+1).toNat) ∧
    (Shape.box 64 128).cell w x (127+a) = (q.down t).testBit (a.toNat * 66 + (x+1).toNat) := by
  have mask : (Shape.box 64 128).umask.testBit (a.toNat * 66 + (x+1).toNat) = true := by
    rw [show (x+1).toNat = x.toNat + 1 by omega]
    exact Shape.ok_u (Shape.box_ok 64 128 (by decide) (by decide)) x.toNat a.toNat
      (by omega) (show x.toNat < 64 by omega)
  simp only [Shape.seamsOk, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1.2, ← h.2]
  simp only [Shape.cell, cellAt, Nat.testBit_and, mask, Bool.and_true, Nat.testBit_shiftRight,
    show (Shape.box 64 128).w = 66 by rfl, show (Shape.box 64 128).H = 128 by rfl,
    show a-1+1 = a by omega, true_and]
  congr 1
  omega

end CA.Stripe
