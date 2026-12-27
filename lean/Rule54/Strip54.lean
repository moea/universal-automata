import Universal.Bend

/- Rule 54 in a fixed strip of three or four rows on an otherwise dead plane.
   Check from lean/ with lake env lean Rule54/Strip54.lean. -/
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

/-- Number each exchange class by its smaller member. The lists here are
the rules of Theorem A and Theorem D in the manuscript. -/
def previous : List Nat :=
  [3312, 3320, 3728, 3736, 3760, 3768, 3792, 3800, 3824, 3832] ++
  [452, 1476, 1736, 1808, 1816, 1872, 1880, 1988, 3200, 3208, 3216, 3232, 3240,
   3248, 3264, 3272, 3280, 3296, 3304, 3712, 3720, 3744, 3776, 3784, 3808]

def representative (r : Nat) := min r (Rule.ofNat r).exch.number

theorem exchanges : rules.map (fun n => (Rule.ofNat n).exch.number) =
    [3686,3174,3622,3110,3654,3142,3590,3078,3164] := by decide

set_option maxHeartbeats 2000000 in
theorem distinct_classes :
    (previous ++ rules).length = 44 ∧
    ((previous ++ rules).map representative).Nodup := by decide

/- The scope of Theorem B before quotienting by exchange. -/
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

/-- All nine finite strips compute despite the restrictions on still patterns. -/
theorem strip_conditions : ∀ n ∈ rules,
    Corner (Rule.ofNat n) ∧ (Rule.ofNat n).born 0 = false ∧ (Rule.ofNat n).born 1 = false := by
  decide +kernel
end

#print axioms geometry_counts
#print axioms strip_conditions
#print axioms distinct_classes
#print axioms truthTable
#print axioms all_steps
#print axioms readout
end CA.Strip54
