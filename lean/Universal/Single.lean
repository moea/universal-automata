import Universal.SmallStreet
namespace CA.SmallStreet

/-- An exact U encoding of any surjective target already belongs to the one-bit image.
    Projecting every pixel preserves both costs and injectivity. -/
theorem project_surjective {S : Type} {B : Config S → Config S}
    (surj : ∀ c, ∃ d, B d = c)
    {w : Int} {g : Nat} (hg : 0 < g) (f : S → Config (Quad Planar))
    (inj : BlockInjective w f)
    (run : ∀ c, iter U.step g (enc w f c) = enc w f (B c)) :
    let p := fun s i j => pack (f s i j)
    BlockInjective w p ∧ ∀ c, iter small.step g (enc w p c) = enc w p (B c) := by
  let p := fun s i j => pack (f s i j)
  have right (c : Config S) : lift (enc w p c) = enc w f c := by
    change lift (project (enc w f c)) = _
    obtain ⟨d, rfl⟩ := surj c
    rw [← run, show g = (g-1) + 1 by omega, iter_add]
    apply image
  constructor
  · intro s t e
    apply inj
    intro i j hi ui hj uj
    have pixel (a : S) : expand (p a i j) = f a i j := by
      simpa only [lift, enc, Int.emod_eq_of_lt hi ui, Int.emod_eq_of_lt hj uj] using
        congrFun (congrFun (right (fun _ _ => a)) i) j
    rw [← pixel s, ← pixel t]
    exact congrArg expand (e i j hi ui hj uj)
  · intro c
    have h := lift_iter (enc w p c) g
    rw [right, run, ← right] at h
    funext x y
    simpa only [lift, leftInverse] using congrArg pack (congrFun (congrFun h x) y)

/-- The uniform-kind obstruction holds even for U's unrestricted two-bit tiles. -/
theorem noSingleKindU (k : Planar) (w : Int) (g : Nat) (hg : 0 < g)
    (f : Fin 3 → Config (Quad Planar)) (inj : BlockInjective w f)
    (one : ∀ c x y i j, (enc w f c x y i j).kind = k)
    (run : ∀ c, iter U.step g (enc w f c) = enc w f (cycle.step c)) : False := by
  have surj (c : Config (Fin 3)) : ∃ d, cycle.step d = c := by
    refine ⟨fun x y => c x y + 2, ?_⟩
    funext x y
    simp only [cycle, Automaton.step, List.get, Int.add_zero]
    exact (show ∀ a : Fin 3, a + 2 + 1 = a by decide) (c x y)
  obtain ⟨inj', run'⟩ := project_surjective surj hg f inj run
  exact noSingleKind k w g _ inj' one run'

#print axioms noSingleKindU
end CA.SmallStreet
