import FiniteRepeat
import SerialStride

/-! A fixed-width code for one pair and a distinct end marker.
    The bound is for independent tokens. It does not apply when a length
    is supplied separately or several pairs share a block code. -/
namespace CA.SerialLine.FieldCount
open Stream15 Stream15.NoLast MemoryLower Stride

def Code (w : Nat) (f : Token → List Bool) : Prop :=
  (∀ x, (f x).length = w) ∧ ∀ x y, f x = f y → x = y

private def token (i : Nat) : Token :=
  [none,some (false,false),some (false,true),some (true,false),some (true,true)].getD i none

/-- Two binary fields give only four possible codewords. -/
theorem minimum {w : Nat} {f : Token → List Bool} (code : Code w f) : 3 ≤ w := by
  apply Nat.le_of_not_lt
  intro small
  have bound : 2^w ≤ 4 := Nat.pow_le_pow_right (show 0<2 by decide) (show w ≤ 2 by omega)
  obtain ⟨i,j,lt,le,eq⟩ := collision (n:=4) (fun i => number (f (token i))) (by
    intro i _
    have h := number_lt (f (token i))
    rw [code.1] at h
    exact Nat.lt_of_lt_of_le h bound)
  have same := code.2 (token i) (token j) (number_inj (by rw [code.1,code.1]) eq)
  have inj : ∀ i j : Fin 5, token i.val = token j.val → i.val = j.val := by decide +kernel
  exact (Nat.ne_of_lt lt) (inj ⟨i,by omega⟩ ⟨j,by omega⟩ same)

def triple : Token → List Bool
  | some x => Serial.encode [x]
  | none => [false,false,false]

theorem attained : Code 3 triple := by
  constructor
  · intro x; cases x <;> rfl
  · intro x y; cases x <;> cases y <;> simp [triple,Serial.encode,Prod.ext_iff]

/-- The encoder emits just the data triples. The silent suffix supplies
    the all-zero marker at the first unused triple and beyond. -/
theorem actual (xs : List Letter) (i : Nat) :
    [Serial.bit xs (3*i), Serial.bit xs (3*i+1), Serial.bit xs (3*i+2)] = triple xs[i]? := by
  by_cases h : i < xs.length
  · rw [List.getElem?_eq_getElem h,←Nat.add_zero (3*i),Serial.field xs i 0 h (by decide),
      Serial.field xs i 1 h (by decide),Serial.field xs i 2 h (by decide)]
    simp [triple,Serial.encode,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  · rw [List.getElem?_eq_none (by omega),Serial.outside _ _ (by omega),
      Serial.outside _ _ (by omega),Serial.outside _ _ (by omega)]
    rfl

/-- Slot cost per independently encoded pair on a uniform shared clock. -/
theorem pair_bound {w d : Nat} {f : Token → List Bool}
    {u width : Nat → Nat} {clock : Nat → Prop}
    (code : Code w f) (s : Shared d u width clock) (lag : FixedLag u) :
    36 ≤ w*d :=
  Nat.mul_le_mul (minimum code) (Stride.minimum s lag)

theorem pair_bound_overlap {w d : Nat} {f : Token → List Bool}
    {u width : Nat → Nat} {clock : Nat → Prop}
    (code : Code w f) (s : Shared d u width clock) (pipe : Overlap d u width) :
    36 ≤ w*d :=
  Nat.mul_le_mul (minimum code) (minimum_overlap s pipe)

#print axioms minimum
#print axioms attained
#print axioms actual
#print axioms pair_bound
#print axioms pair_bound_overlap
end CA.SerialLine.FieldCount
