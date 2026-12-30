import GridDecision

/-! The four affine cross rules with a nonzero neighbour coefficient.
Squaring cancels all mixed shifts in characteristic two. Each spatial
parity class therefore evolves independently when sampled every two ticks. -/
namespace CA.Affine

def rules : List Nat := [1170, 2925, 2898, 1197]

/-- Only the complemented five-site parity rule loses its constant. -/
def nextRule (n : Nat) : Nat := if n = 1197 then 2898 else n

theorem next_mem {n : Nat} (hn : n ∈ rules) : nextRule n ∈ rules := by
  unfold nextRule
  split
  · decide
  · exact hn

def centre (n : Nat) : Bool := n == 2898 || n == 1197
def bias (n : Nat) : Bool := n == 2925 || n == 1197

theorem affine : ∀ n ∈ rules, ∀ a u r d l : Bool,
    (Rule.ofNat n).next a u r d l =
      (u ^^ r ^^ d ^^ l ^^ (centre n && a) ^^ bias n) := by
  decide +kernel

theorem coefficients : ∀ n ∈ rules, centre (nextRule n) = centre n ∧
    bias (nextRule n) = (bias n ^^ (centre n && bias n)) := by
  decide +kernel

/-- A single change reaches (t,0) at tick t. The backward cones of the
other four inputs at the next frontier miss the initial change. -/
theorem propagates {n : Nat} (hn : n ∈ rules) (b : Bool) (t : Nat) :
    let run := iter (Rule.ofNat n).ca.step t
    run (FiniteOrbit.start b [(0,0)]) t 0 ≠ run (fun _ _ => b) t 0 := by
  let r := Rule.ofNat n
  let c := FiniteOrbit.start b [(0,0)]
  let u : Config Bool := fun _ _ => b
  change iter r.ca.step t c t 0 ≠ iter r.ca.step t u t 0
  induction t with
  | zero => simp [iter, c, u, FiniteOrbit.start]
  | succ t ih =>
    have far (x y : Int) (hx : (t:Int) < x) :
        iter r.ca.step t c x y = iter r.ca.step t u x y := by
      rw [← FiniteOrbit.cell_eq, ← FiniteOrbit.cell_eq]
      apply FiniteOrbit.cone
      intro i j close
      exact if_neg (by simp; omega)
    rw [iter_add _ t 1, iter_add _ t 1]
    simp (disch := omega) only [iter, Rule.step_eq, Int.natCast_succ,
      Int.add_sub_cancel, far]
    have flip : ∀ a u r d l v : Bool, l ≠ v →
        (Rule.ofNat n).next a u r d l ≠ (Rule.ofNat n).next a u r d v := by
      simp [affine n hn]
    exact flip _ _ _ _ _ _ ih

private theorem cancel {a b : Bool} (z : Bool) (h : a = (b ^^ z ^^ z)) : a = b := by
  rw [h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- On the full plane two ticks replace each unit shift by a double
shift and replace the constant b by b + ab for centre coefficient a. -/
theorem double_step {n : Nat} (hn : n ∈ rules) (c : Config Bool) (x y : Int) :
    iter (Rule.ofNat n).ca.step 2 c x y =
      (Rule.ofNat (nextRule n)).next (c x y) (c x (y-2)) (c (x+2) y)
        (c x (y+2)) (c (x-2) y) := by
  rw [affine _ (next_mem hn), (coefficients n hn).1, (coefficients n hn).2]
  simp only [iter, Rule.step_eq, affine n hn, Int.add_sub_cancel, Int.sub_add_cancel,
    Int.add_assoc, Int.sub_sub, show (1:Int)+1=2 by decide,
    Bool.and_xor_distrib_left, ← Bool.and_assoc, Bool.and_self]
  -- Mixed displacements occur twice, and the four returns to the
  -- original cell and four translated constants cancel in pairs.
  apply cancel (c (x+1) (y-1) ^^ c (x-1) (y-1) ^^ c (x+1) (y+1) ^^ c (x-1) (y+1) ^^
    (centre n && c x (y-1)) ^^ (centre n && c (x+1) y) ^^
    (centre n && c x (y+1)) ^^ (centre n && c (x-1) y) ^^
    c x y ^^ c x y ^^ bias n ^^ bias n)
  letI : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
  ac_rfl

def sectionAt (c : Config Bool) (i j : Int) : Config Bool :=
  fun x y => c (2*x+i) (2*y+j)

theorem section_step {n : Nat} (hn : n ∈ rules) (c : Config Bool) (i j : Int) :
    (Rule.ofNat (nextRule n)).ca.step (sectionAt c i j) =
      sectionAt (iter (Rule.ofNat n).ca.step 2 c) i j := by
  funext x y
  rw [Rule.step_eq]
  simp only [sectionAt, double_step hn]
  congr 2 <;> omega

theorem section_iter {n : Nat} (hn : n ∈ rules) (c : Config Bool) (i j : Int) (t k : Nat) :
    iter (Rule.ofNat (nextRule n)).ca.step t (sectionAt (iter (Rule.ofNat n).ca.step k c) i j) =
      sectionAt (iter (Rule.ofNat n).ca.step (2*t+k) c) i j := by
  induction t generalizing k with
  | zero => simp only [iter, Nat.mul_zero, Nat.zero_add]
  | succ t ih =>
    rw [iter, section_step hn, ← iter_add, ih, show 2*t+(k+2) = 2*(t+1)+k by omega]

def combined (n : Nat) : Bool := Detector.Counts.Diamond.extended n || rules.contains n

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem classification :
    rules.map Weak.exchange = [2925, 1170, 2898, 1197] ∧
    Weak.classes.filter rules.contains = [1170, 1197, 2898] ∧
    (∀ n ∈ rules, n < 4096 ∧ Detector.Counts.Diamond.extended n = false ∧
      Weak.exchange n ∈ rules) ∧
    (Weak.allRules.filter rules.contains).length = 0 ∧
    ((Weak.withExchanges Weak.allRules).filter rules.contains).length = 0 := by
  decide +kernel

theorem counts : (Weak.classes.filter combined).length = 807 ∧
    (Weak.catalogue.filter combined).length = 1580 := by
  decide +kernel
end

#print axioms section_iter
#print axioms classification
#print axioms counts
end CA.Affine
