import Universal.Catalogue
import Universal.Bend

/- Rule 54 in a fixed strip of three or four rows on an otherwise dead plane.
   Check from lean/ with lake env lean Rule54/Strip54.lean. -/
/-- The numbered rule under simultaneous exchange of the two states. -/
def CA.Weak.exchange (n : Nat) := (CA.Rule.ofNat n).exch.number

namespace CA.Strip54

def rules : List Nat := [2708,2716,2740,2748,2772,2780,2804,2812,3164]

def local54 (l m r : Bool) := m ^^ (l || r)

theorem truthTable : ∀ l m r : Bool,
    local54 l m r = (54 : Nat).testBit (4*l.toNat + 2*m.toNat + r.toNat) := by decide

def step54 (a : Int → Bool) : Int → Bool :=
  fun x => local54 (a (x-1)) (a x) (a (x+1))

/-- The three-row encoding reads out at row zero.
    The four-row encoding, reflected vertically, also reads out at row zero. -/
def col (n : Nat) (b : Bool) (y : Int) : Bool :=
  if n = 3164 then
    if y = 0 then b else if y = 1 then !b else decide (y = 2 ∨ y = 3)
  else if y = 0 ∨ y = 2 then b else decide (y = 1)

def encode (n : Nat) (a : Int → Bool) : Config Bool := fun x y => col n (a x) y

def works (n : Nat) (y : Int) : Prop :=
  ∀ l m r : Bool, (Rule.ofNat n).next (col n m y) (col n m (y-1)) (col n r y)
    (col n m (y+1)) (col n l y) = col n (local54 l m r) y

instance (n : Nat) (y : Int) : Decidable (works n y) := by unfold works; infer_instance

theorem inside : ∀ n ∈ rules, ∀ y ∈ [-1,0,1,2,3,4], works n y := by decide +kernel

theorem outside (n : Nat) (b : Bool) (y : Int) (h : y < 0 ∨ 3 < y) : col n b y = false := by
  unfold col
  split <;> (repeat' first | split) <;> first | omega | (simp; omega)

theorem all_rows (n : Nat) (hn : n ∈ rules) (y : Int) : works n y := by
  by_cases h : y < -1 ∨ 4 < y
  · have z : ∀ j ∈ rules, (Rule.ofNat j).next false false false false false = false := by decide
    intro l m r
    rw [outside n m y (by omega), outside n m (y-1) (by omega),
        outside n r y (by omega), outside n m (y+1) (by omega),
        outside n l y (by omega), outside n (local54 l m r) y (by omega)]
    exact z n hn
  · exact inside n hn y (by simp; omega)

theorem one_step (n : Nat) (hn : n ∈ rules) (a : Int → Bool) :
    (Rule.ofNat n).ca.step (encode n a) = encode n (step54 a) := by
  funext x y
  rw [Rule.step_eq]
  exact all_rows n hn y (a (x-1)) (a x) (a (x+1))

theorem all_steps (n : Nat) (hn : n ∈ rules) (a : Int → Bool) (t : Nat) :
    iter (Rule.ofNat n).ca.step t (encode n a) = encode n (iter step54 t a) := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [iter, one_step n hn, ih, iter]

theorem readout (n : Nat) (hn : n ∈ rules) (a : Int → Bool) (t : Nat) (x : Int) :
    iter (Rule.ofNat n).ca.step t (encode n a) x 0 = iter step54 t a x := by
  rw [all_steps n hn]
  simp [encode, col]

def previous : List Nat := wireHosts ++ rulesD

/-- Number each exchange class by its smaller member. -/
def representative (r : Nat) := min r (Weak.exchange r)

theorem exchanges : rules.map Weak.exchange =
    [3686,3174,3622,3110,3654,3142,3590,3078,3164] := by decide

set_option maxHeartbeats 2000000 in
theorem distinct_classes :
    (previous ++ rules).length = 45 ∧
    ((previous ++ rules).map representative).Nodup := by decide

/- The scope of Theorem 5 before quotienting by exchange. -/
section
local instance (r : Rule) : Decidable (Corner r) :=
  decidable_of_iff (r.born 2 = true ∧ r.born 4 = true ∧ r.surv 2 = false)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.b2a, h.b3, h.s2a⟩⟩

def straightRules := (List.range 4096).filter fun n => decide (Corner (Rule.ofNat n))

def independentRules := straightRules.filter fun n =>
  decide ((Rule.ofNat n).born 0 = false ∧ (Rule.ofNat n).born 1 = false)

set_option maxRecDepth 50000 in
theorem geometry_counts : straightRules.length = 512 ∧ independentRules.length = 128 := by
  decide +kernel

/-- The nine one-bit strips and 3156 compute despite the restrictions on still patterns. -/
theorem strip_conditions : ∀ n ∈ 3156 :: rules,
    Corner (Rule.ofNat n) ∧ (Rule.ofNat n).born 0 = false ∧ (Rule.ofNat n).born 1 = false := by
  decide +kernel

/-- The moving pulses of rule 252 coexist with both restrictions on still supports. -/
theorem timing_conditions :
    Corner (Rule.ofNat 252) ∧ (Rule.ofNat 252).born 0 = false ∧ (Rule.ofNat 252).born 1 = false := by
  decide +kernel
end

#print axioms geometry_counts
#print axioms strip_conditions
#print axioms timing_conditions
#print axioms distinct_classes
#print axioms truthTable
#print axioms all_steps
#print axioms readout
end CA.Strip54

namespace CA
theorem complement_931 (c : Config Bool) :
    (Rule.ofNat 931).ca.step c = neg ((Rule.ofNat 3164).ca.step c) := by
  funext x y
  unfold neg
  rw [Rule.step_eq, Rule.step_eq]
  exact (show ∀ a b c d e, (Rule.ofNat 931).next a b c d e =
    !((Rule.ofNat 3164).next a b c d e) by decide) _ _ _ _ _

theorem self_3164 : (Rule.ofNat 3164).exch = Rule.ofNat 3164 := by
  have born : (Rule.ofNat 3164).exch.born = (Rule.ofNat 3164).born :=
    funext (by decide)
  have surv : (Rule.ofNat 3164).exch.surv = (Rule.ofNat 3164).surv :=
    funext (by decide)
  exact congr (congrArg Rule.mk born) surv

theorem even_931 (c : Config Bool) (n : Nat) :
    iter (Rule.ofNat 931).ca.step (2*n) c =
    iter (Rule.ofNat 3164).ca.step (2*n) c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have e := (Rule.ofNat 3164).step_exch ((Rule.ofNat 3164).ca.step c)
    rw [self_3164] at e
    have h (a : Config Bool) : neg (neg a) = a := by funext i j; simp [neg]
    rw [Nat.mul_succ, iter, iter, iter, iter, complement_931, complement_931, e, h, ih]
#print axioms even_931
end CA

namespace CA.Strip54

/-- The four rows of 3156 carry the centre, its birth predicate and two ones. -/
def bar (l a b : Bool) (y : Int) : Bool :=
  if y = 0 then a else if y = 1 then !a && (l || b) else decide (y = 2 ∨ y = 3)

def strip3156 (u : Int → Bool) : Config Bool := fun x y => bar (u (x-1)) (u x) (u (x+1)) y

theorem off_bar (l a b : Bool) (y : Int) (h : y < 0 ∨ 3 < y) : bar l a b y = false := by
  unfold bar
  split <;> first | omega | (split <;> first | omega | (simp; omega))

private def fits (y : Int) := ∀ w l a b r : Bool,
    (Rule.ofNat 3156).next (bar l a b y) (bar l a b (y-1)) (bar a b r y)
      (bar l a b (y+1)) (bar w l a y) =
    bar (local54 w l a) (local54 l a b) (local54 a b r) y

private instance (y : Int) : Decidable (fits y) := by unfold fits; infer_instance

private theorem fits_all (y : Int) : fits y := by
  by_cases h : y < -1 ∨ 4 < y
  · intro w l a b r
    simp only [off_bar _ _ _ y (by omega),off_bar _ _ _ (y-1) (by omega),
      off_bar _ _ _ (y+1) (by omega)]
    rfl
  · exact (show ∀ y ∈ [-1,0,1,2,3,4], fits y by decide +kernel) y (by simp; omega)

theorem step3156 (u : Int → Bool) :
    (Rule.ofNat 3156).ca.step (strip3156 u) = strip3156 (step54 u) := by
  funext x y
  rw [Rule.step_eq]
  simp only [strip3156,step54,Int.sub_add_cancel,Int.add_sub_cancel]
  exact fits_all y (u (x-1-1)) (u (x-1)) (u x) (u (x+1)) (u (x+1+1))

end CA.Strip54
