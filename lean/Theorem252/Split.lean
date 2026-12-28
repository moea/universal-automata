import Theorem252.Cuts

/-! All pulses at a seam cross it in the first 176 steps. Check the
four old bit pairs up to the same intermediate picture, then use the
same continuation for all four. Both parts are kernel reductions. -/
namespace CA.R252Tiles
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 5000000

noncomputable def quiet : Seams := ⟨backV, backV, backU, backU⟩

noncomputable def halfway (k : Planar) (i j a b : Bool) : Nat :=
  middle k i j a b ||| tiles.box.frame quiet 176

noncomputable def enter (k : Planar) (i j a b h v : Bool) : Bool :=
  let q := BlinkTiles.seams film i j ⟨k,h,v⟩ a b
  let start := (tiles.pic i j ⟨k,h,v⟩ &&& tiles.box.inner) ||| tiles.box.frame q 0
  Fast.segment tiles.box q start (halfway k i j a b) 176 0

noncomputable def leave (k : Planar) (i j a b : Bool) : Bool :=
  Fast.check tiles.box quiet (tiles.pic i j (tileOut Planar.out (i == j) k a b))
    1684 176 (halfway k i j a b)

noncomputable def accepted (k : Planar) (i j a b h v : Bool) : Prop :=
  BlinkTiles.run tiles film (Rule.ofNat 252) k i j h v a b = true

theorem silent (k : Planar) (i j h v a b : Bool) (n t : Nat) (ht : 176 ≤ t) :
    Fast.agree (BlinkTiles.seams film i j ⟨k,h,v⟩ a b) quiet n t = true := by
  have same (u : Nat) (hu : 176 ≤ u) :
      Fast.same (BlinkTiles.seams film i j ⟨k,h,v⟩ a b) quiet u = true := by
    have vs : ∀ x y s, signalV x y s u = 0 ∧ signalU x y s u = 0 := by
      rcases Nat.eq_or_lt_of_le hu with e|lt
      · subst u
        decide +kernel
      · intro x y s
        cases x <;> cases y <;> cases s <;> simp [signalV, signalU, lt]
    simp [Fast.same, BlinkTiles.seams, film, quiet, fun x y s => (vs x y s).1,
      fun x y s => (vs x y s).2]
  induction n generalizing t with
  | zero => exact same t ht
  | succ n ih => rw [Fast.agree, same _ ht, ih _ (by omega)]; rfl

theorem inside : tiles.box.inner &&& tiles.box.full = tiles.box.inner := by decide +kernel

theorem combine (k : Planar) (i j a b : Bool)
    (first : ∀ h v, enter k i j a b h v = true)
    (last : leave k i j a b = true) : ∀ h v, accepted k i j a b h v := by
  intro h v
  let q := BlinkTiles.seams film i j ⟨k,h,v⟩ a b
  apply Fast.run_sound
  unfold Fast.run
  rw [Bool.and_eq_true]
  refine ⟨beq_iff_eq.mpr inside, ?_⟩
  refine Fast.finish tiles.box q _ (halfway k i j a b) _ 176 1684 0 (first h v) ?_
  rw [Fast.check_congr _ q quiet _ _ _ _ (silent k i j h v a b _ _ (by decide))]
  exact last
#print axioms combine
end CA.R252Tiles
