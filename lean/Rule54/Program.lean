import Orbit

/-! The station program from the physical construction. We use the upstream
word definitions and binary compiler directly. Here we construct the bank
without importing the version-specific collision verification modules. -/
namespace Detector.Program
open Rule54Lean Manifest SourceMachine

def word (p : Nat) :=
  Weighted.encode (Weighted.emit codedRules (Weighted.phaseLetter p))

def reductions (debit : Nat) : List Word :=
  if debit < 3 then [] else
    List.replicate ((debit-3)/3) (subtractor 3) ++ [subtractor (3+(debit-3)%3)]

def stations (d low : Nat) : List Bool → List Word
  | [] => []
  | bit :: rest =>
    let h := if rest.isEmpty then 2 else 6
    let next := d + (if bit then 10 else 1)
    let candidate := if bit then T 18 else hex "c7ee1" ++ T 2
    reductions (low - (if bit then 4 else 1)) ++
      [candidate, term bit (h+d)] ++ stations next (1241-h-next) rest

def bank : Bank where
  batch p := stations 8 1242 (word p)
  positive p := by
    obtain ⟨w,hw⟩ := Weighted.appendant_ends codedRules (Weighted.phaseLetter p)
    have h : word p ≠ [] := by simp [word,hw]
    cases e : word p with
    | nil => contradiction
    | cons b bs => simp [stations]; omega

theorem header (p : Nat) : (bank.batch p).head? = some (subtractor 3) := by
  obtain ⟨w,hw⟩ := Weighted.appendant_ends codedRules (Weighted.phaseLetter p)
  have h : word p ≠ [] := by simp [word,hw]
  change (stations 8 1242 (word p)).head? = _
  cases e : word p with
  | nil => contradiction
  | cons b bs => cases b <;> rfl

/-- Count slots without allocating the entire bank. -/
def count (d low : Nat) : List Bool → Nat
  | [] => 0
  | bit :: rest =>
    let next := d + (if bit then 10 else 1)
    let h := if rest.isEmpty then 2 else 6
    (low - (if bit then 4 else 1))/3 + 2 + count next (1241-h-next) rest

theorem count_ok (w : List Bool) (d low : Nat) :
    (stations d low w).length = count d low w := by
  have red (n : Nat) : (reductions n).length = n/3 := by
    unfold reductions
    split
    · simp; omega
    · rw [List.length_append,List.length_replicate,List.length_singleton]; omega
  induction w generalizing d low with
  | nil => rfl
  | cons b bs ih => simp [stations, count, red, ih]; omega

def slots (p : Nat) := ((List.range p).map fun k => count 8 1242 (word k)).sum

theorem slots_ok (p : Nat) : bank.offset p = (slots p : Int) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have h : bank.offset (p+1) = bank.offset p + (bank.batch p).length := by
      simp [Bank.offset,Bank.leading,List.range_succ]
    rw [h,ih]
    change (slots p:Int) + ((stations 8 1242 (word p)).length:Int) = _
    rw [count_ok]
    simp [slots,List.range_succ]

/-- A station cursor initially at zero moves left by one batch per pop. -/
theorem move {p : Nat} {L : Int} (c : bank.cursor p L) :
    bank.cursor (Weighted.next p) (L - (bank.batch p).length) := by
  obtain ⟨hp,k,rfl⟩ := c
  have inc : bank.offset (p+1) = bank.offset p + (bank.batch p).length := by
    simp [Bank.offset, Bank.leading, List.range_succ]
  refine ⟨Nat.mod_lt _ (by decide),?_⟩
  by_cases e : p+1=396
  · rw [e] at inc
    refine ⟨k+1,?_⟩
    rw [show Weighted.next p=0 by simp [Weighted.next,e],show bank.offset 0=0 by rfl,
        Int.add_mul,Int.one_mul]
    omega
  · refine ⟨k,?_⟩
    rw [Weighted.next,Nat.mod_eq_of_lt (by omega)]
    omega

def front : Nat → Int
  | 0 => 0
  | i+1 => front i - (bank.batch (i%396)).length

theorem location (i : Nat) : bank.cursor (i%396) (front i) := by
  induction i with
  | zero => exact ⟨by decide,0,by rw [Int.zero_mul, Int.add_zero]; rfl⟩
  | succ i ih =>
    have h := move ih
    rw [Weighted.next, Nat.mod_add_mod] at h
    exact h

theorem pop_phase {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) (i : Nat) :
    (Bank.pop (input M z) i).1 = i%396 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have guard : 3 ≤ (Bank.pop (input M z) i).2.count true :=
      Weighted.guarded_orbit _ codedRules i
    unfold Bank.pop at *
    rw [Weighted.run_add]
    cases e : Weighted.run codedRules i (0,input M z) with
    | mk p w =>
      rw [e] at guard ih
      cases w with
      | nil => simp at guard
      | cons a as =>
        change p=i%396 at ih
        change (p+1)%396=_
        rw [ih,Nat.mod_add_mod]

#eval (slots 396, slots 98)
end Detector.Program
