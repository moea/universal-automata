import Computability.Occurrence

/-! # Finite changes to a fixed doubly periodic plane

The period condition is the one in `CA.Weak.Alarm.Periodic`. A finite
description is an association list. The first entry at a position wins.
-/

namespace CA.Effective

open Primrec

private def residue (w : ℤ) (hw : 0 < w) (x : ℤ) : Fin w.toNat :=
  ⟨(x % w).toNat, (Int.toNat_lt_toNat hw).mpr (Int.emod_lt_of_pos _ hw)⟩

private theorem residue_prim (w : ℤ) (hw : 0 < w) : Primrec (residue w hw) := by
  apply fin_val_iff.mp
  refine (nat_mod.comp (nat_add.comp toNat_int
    (nat_sub.comp (const w.toNat) (nat_mod.comp negPart_int (const w.toNat))))
    (const w.toNat)).of_eq ?_
  intro x
  apply Int.natCast_inj.mp
  dsimp [residue]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hw.ne'),
    Int.natCast_sub (Nat.mod_lt (-x).toNat (show 0 < w.toNat by omega)).le, Int.natCast_emod,
    Int.toNat_of_nonneg hw.le, ← Int.add_sub_assoc, Int.sub_emod_emod]
  rw [show (x.toNat : ℤ) + w - (-x).toNat = x + w by omega, Int.add_emod_right]

variable {S : Type}

/-- Outside the listed positions, keep the background value. -/
def patch (base : Config S) (s : List (Point × S)) : Config S := fun x y =>
  (@List.lookup Point S instBEqOfDecidableEq (x,y) s).getD (base x y)

/-- Every configuration differing on a finite set of sites has such a description. -/
theorem patch_eq (base c : Config S) (sites : List Point)
    (h : ∀ x y, (x,y) ∉ sites → c x y = base x y) :
    patch base (sites.map fun p => (p, c p.1 p.2)) = c := by
  funext x y
  specialize h x y
  induction sites with
  | nil => exact (h (by simp)).symm
  | cons p ps ih =>
    by_cases he : (x,y) = p
    · subst p; simp [patch]
    · simpa [patch, List.lookup, instBEqOfDecidableEq, he] using ih (by simpa [he] using h)

variable [Primcodable S]

/-- The exterior is a finite table, even when supplied as a function with
a periodicity proof. It need not be computably selected from a family. -/
theorem periodic_prim (base : Config S) (w : ℤ) (hw : 0 < w)
    (period : ∀ x y i j, x % w = i % w → y % w = j % w → base x y = base i j) :
    Primrec₂ fun s (p : Point) => patch base s p.1 p.2 := by
  have table : Primrec fun p : Fin w.toNat × Fin w.toNat => base p.1.val p.2.val :=
    dom_finite _
  have reader : Primrec fun p : Point => base p.1 p.2 := by
    refine (table.comp (((residue_prim w hw).comp fst).pair
      ((residue_prim w hw).comp snd))).of_eq ?_
    intro p
    apply period <;> simp [residue, Int.toNat_of_nonneg (Int.emod_nonneg _ hw.ne')]
  exact option_getD.comp (listLookup.comp snd fst) (reader.comp snd)

/-- Unrestricted occurrence on all finite changes to a fixed periodic plane.
The pattern can in particular list every cell of a filled square. -/
theorem periodic_re [Finite S] (A : Automaton S) (base : Config S) (w : ℤ) (hw : 0 < w)
    (period : ∀ x y i j, x % w = i % w → y % w = j % w → base x y = base i j)
    (h : List (ℤ × ℤ × S)) :
    REPred fun s : List (Point × S) => ∃ (t : ℕ) (x y : ℤ),
      ∀ a ∈ h, iter A.step t (patch base s) (x + a.1) (y + a.2.1) = a.2.2 :=
  occurrence_re A _ (periodic_prim base w hw period) h

end CA.Effective
