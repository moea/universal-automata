import Universal.Tiles

/-! Time-dependent seam histories for a square implementation of the full
street alphabet. The seam may vary even in the absence of a signal.
Universal.Tiles proves the common assembly lemma for every film. -/

namespace CA.BlinkTiles

/-- A marked bit must lie strictly inside the tile. -/
def marked (T : TileSet) (ox oy : Bool) (p : Tile Planar) (i : Nat) (value : Bool) : Bool :=
  let m := T.mark ox oy i
  decide (m.1 < T.W ∧ m.2 < T.W ∧
    cellAt T.box.w (T.pic ox oy p) (m.1 + 1) (m.2 + 1) = value)

/-- Read both signal bits directly. The last cell is live exactly for a gate. -/
def scans (T : TileSet) (k : Planar) (ox oy h v : Bool) : Bool :=
  let p : Tile Planar := ⟨k, h, v⟩
  marked T ox oy p 0 h && marked T ox oy p 1 v &&
    marked T ox oy p 2 (decide (k = .gate))

theorem distinguishes (T : TileSet)
    (reads : ∀ k ox oy h v, scans T k ox oy h v = true) :
    T.Distinguishes (fun _ _ t => t) := by
  intro ox oy s t same
  have eq : ∀ i a b, marked T ox oy s i a = true → marked T ox oy t i b = true → a = b := by
    intro i a b ha hb
    simp only [marked, decide_eq_true_eq] at ha hb
    exact ha.2.2.symm.trans ((same _ _ ha.1 ha.2.1).trans hb.2.2)
  obtain ⟨k, h, v⟩ := s
  obtain ⟨l, u, w⟩ := t
  have hs := reads k ox oy h v
  have ht := reads l ox oy u w
  simp only [scans, Bool.and_eq_true] at hs ht
  have eh := eq 0 _ _ hs.1.1 ht.1.1
  have ev := eq 1 _ _ hs.1.2 ht.1.2
  have ek := eq 2 _ _ hs.2 ht.2
  subst u w
  cases k <;> cases l <;> first | rfl | contradiction

#print axioms distinguishes

/-- Injectivity may be witnessed by any interior pixels. -/
theorem runs_U (T : TileSet) (F : Film) (r : Rule) (hW : 0 < T.W) (hG : 0 < T.G)
    (runs : ∀ k ox oy h v a b, run T F r k ox oy h v a b = true)
    (pictures : T.Distinguishes (fun _ _ t => t)) :
    Runs r.ca.step (Street Planar.out).step (2 * T.W) T.G := by
  refine ⟨T.quadPicture, by omega, hG, T.quadInjective hW pictures, ?_⟩
  intro q
  have h := assembly_of_runs T F r hW (unquads q) (fun _ _ => runs _ _ _ _ _ _ _)
  rw [T.layout_quads hW, T.layout_quads hW, ← quads_step, quads_unquads] at h
  exact h

theorem simulates (T : TileSet) (F : Film) (r : Rule) (hW : 0 < T.W) (hG : 0 < T.G)
    (runs : ∀ k ox oy h v a b, run T F r k ox oy h v a b = true)
    (pictures : T.Distinguishes (fun _ _ t => t)) :
    Simulates r.ca (Street Planar.out) :=
  (runs_U T F r hW hG runs pictures).sim

#print axioms simulates
end CA.BlinkTiles
