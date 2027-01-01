import Universal.Typical.Extension
import Universal.Typical.Bad
import Universal.Typical.Short

/-! A finite density bound for ordered q-state cross rules. An exceptional set
is measured by an injection into a finite type, without a decision procedure
for arbitrary delays. The ambient table type has exactly q^(q^5) elements by
BlockLower.tables_full and BlockLower.tables_size. -/
namespace CA.Typical
open BlockLower

/-- All simulations must have large area and transmit a change across the
block, including the extra distance imposed by the horizontal drift. -/
def Hard (F : Automaton Bool) (R : Nat) {q : Nat} (f : Table q q) : Prop :=
  ∀ (w : Int) (g : Nat) (dx dy : Int), RunsDrift F.step (VN f).step w g dx dy →
    q^5 * q.log2 < 10 * w.toNat^2 ∧ w + ↑dx.natAbs ≤ ↑(R*g)

/-- At most 4/q of the ordered tables violate either bound in any one
fixed binary host. Universality is unnecessary for this count. -/
theorem binary_typical (F : Automaton Bool) {R q : Nat} (hq : 1024 ≤ q)
    (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R) :
    AtMost (fun f : Table q q => ¬ Hard F R f) (4 * q^(q^5-1)) := by
  let m := q^2/4
  have sq : q ≤ q^2 := Nat.le_pow (by decide)
  have room : 5*m ≤ q^5 := by
    have h : 1024*q^2 ≤ q^5 := by
      rw [show q^5 = q^3*q^2 from Nat.pow_add q 3 2]
      exact Nat.mul_le_mul_right _ (Nat.le_trans hq (Nat.le_pow (by decide)))
    unfold m
    omega
  have bad : AtMost (fun f => Bad hq (record hq m f)) (2*q^(q^5-1)) := by
    have e := exceptional hq room (bad_count hq)
    rw [Nat.mul_assoc, ← Nat.pow_add,
      show 5*m-1+(q^5-5*m) = q^5-1 by unfold m at *; omega] at e
    exact e
  have fast : AtMost (SpeedBad (q := q) F R) (q^(q^5-1)) := by
    obtain ⟨code, ok⟩ := speed_count F hq radius
    have h : AtMost (SpeedBad (q := q) F R) (q^(q^5-2)) :=
      ⟨fun a => code a.val, fun a b e => Subtype.ext (ok _ _ a.property b.property e)⟩
    exact h.mono (Nat.pow_le_pow_right (by omega) (by omega))
  apply ((bad.union (short_count F hq)).union fast).mono (by omega) |>.sub
  intro f fail
  apply Classical.byContradiction
  intro no
  apply fail
  intro w g dx dy run
  constructor
  · by_cases h : Bad hq (record hq m f)
    · exact False.elim (no (.inl (.inl h)))
    exact Nat.lt_of_not_le (fun e => no (.inl (.inr ⟨h,w,g,dx,dy,run,e⟩)))
  · exact Int.le_of_not_gt (fun e => no (.inr ⟨w,g,dx,dy,run,e⟩))

#print axioms binary_typical
end CA.Typical
