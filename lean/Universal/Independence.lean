import Universal.Bend

/-! The independence assertion of Theorem B uses only the birth table.
Consider the five neighbourhood classes of size at most three. Requiring
the nonbirth classes to form an order ideal under deletion of neighbours
suffices. The count below concerns that local condition only. -/
namespace CA.Independence

/-- The order on the five relevant classes is 0 < 1 < {2a, 2o} < 3. -/
def Ideal (r : Rule) : Prop :=
  (r.born 1 = false → r.born 0 = false) ∧
  (r.born 2 = false → r.born 1 = false) ∧
  (r.born 3 = false → r.born 1 = false) ∧
  (r.born 4 = false → r.born 2 = false ∧ r.born 3 = false)

instance (r : Rule) : Decidable (Ideal r) := by unfold Ideal; infer_instance

theorem simple {r : Rule} (b0 : r.born 0 = false) (b1 : r.born 1 = false)
    (b3 : r.born 4 = true) : Ideal r := by
  simp [Ideal, b0, b1, b3]

/-- All seven possibilities for the low five bits. B4 and all survival bits are free. -/
theorem low_bits : ∀ n : Fin 32, Ideal (Rule.ofNat n) ↔
    n.val ∈ [0, 16, 20, 24, 28, 30, 31] := by decide +kernel

/-- Enumerate the 4096 rules in 64 short rows to limit kernel recursion depth. -/
theorem count :
    ((List.range 64).map fun i =>
      ((List.range 64).filter fun j => decide (Ideal (Rule.ofNat (64*i+j)))).length).sum = 896 :=
  by decide +kernel

private theorem subcase {r : Rule} (h : Ideal r) (u e s w : Bool)
    (partialCross : ¬ (u ∧ e ∧ s ∧ w))
    (quiet : r.next false u e s w = false)
    (u' e' s' w' : Bool) (hu : u' → u) (he : e' → e) (hs : s' → s) (hw : w' → w) :
    r.next false u' e' s' w' = false := by
  obtain ⟨h1, h2a, h2o, h3⟩ := h
  cases u <;> cases e <;> cases s <;> cases w <;>
    simp_all [Rule.next, cls] <;>
    cases u' <;> cases e' <;> cases s' <;> cases w' <;>
    simp_all

/-- A hole cannot touch a dead site. Hence at an exterior site any allowed
live neighbourhood is obtained by deleting live neighbours of that site in c. -/
theorem inside {r : Rule} {c d : Config Bool} (h : Ideal r) (still : r.ca.step c = c)
    (hd : ∀ a b, d a b = true → Solid c a b) :
    ∀ a b, r.ca.step d a b = true → Solid c a b := by
  intro a b live
  apply Classical.byContradiction
  intro out
  have dead := Bool.eq_false_iff.mpr (fun e => out (Or.inl e))
  have quiet := congrFun (congrFun still a) b
  rw [r.step_eq, dead] at quiet
  have dead' := Bool.eq_false_iff.mpr (fun e => out (hd a b e))
  rw [r.step_eq, dead'] at live
  have noBirth := subcase h _ _ _ _ (fun z => out (Or.inr z)) quiet
    (d a (b - 1)) (d (a + 1) b) (d a (b + 1)) (d (a - 1) b)
    (fun z => by simpa [Solid, dead] using hd _ _ z)
    (fun z => by simpa [Solid, dead] using hd _ _ z)
    (fun z => by simpa [Solid, dead] using hd _ _ z)
    (fun z => by simpa [Solid, dead] using hd _ _ z)
  rw [noBirth] at live
  contradiction

/-- Separation of components, with no restriction on survival or on B4. -/
theorem independent {r : Rule} {c d d' : Config Bool} (h : Ideal r)
    (still : r.ca.step c = c) (hd : ∀ a b, d a b = true → Solid c a b)
    (hd' : ∀ a b, d' a b = true → Solid c a b) (x y : Int)
    (agree : ∀ a b, Piece c x y a b → d a b = d' a b) :
    ∀ n a b, Piece c x y a b → iter r.ca.step n d a b = iter r.ca.step n d' a b := by
  intro n
  induction n generalizing d d' with
  | zero => exact agree
  | succ n ih =>
    refine ih (inside h still hd) (inside h still hd') ?_
    intro a b p
    have same (u v : Int) (extend : Solid c u v → Piece c x y u v) : d u v = d' u v := by
      by_cases z : Solid c u v
      · exact agree _ _ (extend z)
      · rw [Bool.eq_false_iff.mpr (fun e => z (hd _ _ e)),
            Bool.eq_false_iff.mpr (fun e => z (hd' _ _ e))]
    rw [r.step_eq, r.step_eq, agree a b p]
    simp only [Int.sub_eq_add_neg]
    rw [same a (b + -1) (Piece.vstep (-1) (Or.inr rfl) p),
        same (a + 1) b (Piece.hstep 1 (Or.inl rfl) p),
        same a (b + 1) (Piece.vstep 1 (Or.inl rfl) p),
        same (a + -1) b (Piece.hstep (-1) (Or.inr rfl) p)]

#print axioms count
#print axioms low_bits
#print axioms simple
#print axioms independent
end CA.Independence
