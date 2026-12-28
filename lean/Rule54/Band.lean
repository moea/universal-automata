import Universal.Bend

/-! A local gluing lemma for the finite-change construction.
    At both edges of the band, the two rows on either side of each cut
    must agree between the two reference orbits at every physical tick. -/
namespace CA.Band
variable (lo hi : Int) (r : Rule) (a b : Config Bool)

def splice : Config Bool := fun x y => if lo ≤ y ∧ y ≤ hi then a x y else b x y

def matchRows : Prop :=
  ∀ x y, y = lo - 1 ∨ y = lo ∨ y = hi ∨ y = hi + 1 → a x y = b x y

theorem step (h : matchRows lo hi a b) :
    r.ca.step (splice lo hi a b) = splice lo hi (r.ca.step a) (r.ca.step b) := by
  funext x y
  simp only [Rule.step_eq, splice]
  split <;> split <;> split <;> first
    | rfl
    | congr 1 <;> first | apply h <;> omega | symm; apply h <;> omega
    | omega

theorem orbit (h : ∀ t, matchRows lo hi (iter r.ca.step t a) (iter r.ca.step t b)) (n : Nat) :
    iter r.ca.step n (splice lo hi a b) =
      splice lo hi (iter r.ca.step n a) (iter r.ca.step n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iter_add _ n 1, ih]
    exact step lo hi r _ _ (h n)

end CA.Band
