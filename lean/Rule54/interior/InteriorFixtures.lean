import InteriorClaims
import Specification

/-! From three blocks to one collision. The blocks cover everything that
the collision can influence, and the rest of each row is background. -/
namespace Interior
open Rule54 Rule54.HashLife Rule54Lean Rule54Lean.Manifest Rule54Lean.BulkCases Replay

/-- No translate of the probes occurs in the collision at any elementary
step from its first row up to, but not including, its last row. -/
def Absent (f : Fixture) : Prop :=
  ∀ s < 4*f.ticks, ∀ p : Int, ¬Core (steps s (ungroup (paint f.before))) p

theorem steps_shift (s : Nat) (r t : Row) (i j : Int)
    (h : ∀ d : Int, -(s:Int) ≤ d → d ≤ s → r (i+d) = t (j+d)) : steps s r i = steps s t j := by
  induction s generalizing i j with
  | zero => simpa using h 0 (by decide) (by decide)
  | succ s ih =>
    have at' (k : Int) (lo : -1 ≤ k) (hi : k ≤ 1) : steps s r (i+k) = steps s t (j+k) := by
      apply ih
      intro d a b
      rw [Int.add_assoc,Int.add_assoc]
      exact h _ (by omega) (by omega)
    have z := at' 0 (by decide) (by decide)
    simp only [Int.add_zero] at z
    change cell _ _ _ = cell _ _ _
    rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,at' (-1) (by decide) (by decide),
      at' 1 (by decide) (by decide),z]

/-- Two of the probes ask for different values at distance four. -/
theorem background {x : BRow} {s : Nat} {p : Int}
    (h : ∀ d : Int, p-s ≤ 4*d+3 → 4*d ≤ p+4+s → x d = 13) : ¬Core (steps s (ungroup x)) p := by
  intro c
  have a := c (0,true) (by decide)
  have b := c (4,false) (by decide)
  have e : steps s (ungroup x) (p+0) = steps s (ungroup x) (p+4) := by
    apply steps_shift
    intro d l u
    unfold ungroup
    rw [h _ (by omega) (by omega),h _ (by omega) (by omega),
      show (p+4+d)%4=(p+0+d)%4 by omega]
  change steps s (ungroup x) (p+0) = true at a
  change steps s (ungroup x) (p+4) = false at b
  rw [e,b] at a
  contradiction

def within (r : Int) (p : Pieces) : Bool :=
  p.all fun z => decide (-r ≤ z.1 ∧ z.1+(z.2.len:Int) ≤ r)

def fits (k : Nat) (a b c : Tree) (s : Small) : Bool :=
  let t : Nat := Nat.shiftLeft 1 k
  let i : Int := t
  let h : Nat := Nat.shiftRight t 1
  Nat.beq s.time t && Nat.ble 64 h && Nat.ble (h+h) t && within h s.before &&
  clean (-i) i s.before && Nat.beq (value (k+1) a) 0 && Nat.beq (value (k+1) c) 0 &&
  Nat.beq (value (k+1) b) (joinParts (-i) s.before)

theorem absent_of (k : Nat) (a b c : Tree) (f : Fixture) (h : T k a b c)
    (ok : fits k a b c (reduce f) = true) : Absent f := by
  have pow : Nat.shiftLeft 1 k = HashLife.ticks k := by
    change 1 <<< k = _
    rw [Nat.shiftLeft_eq,Nat.one_mul,ticks_pow]
  let m : Nat := Nat.shiftRight (HashLife.ticks k) 1
  have ok' : ((((((f.ticks = HashLife.ticks k ∧ 64 ≤ m) ∧ m+m ≤ HashLife.ticks k) ∧
      within m (shrink f.before) = true) ∧
      clean (-(HashLife.ticks k:Int)) (HashLife.ticks k) (shrink f.before) = true) ∧
      value (k+1) a = 0) ∧ value (k+1) c = 0) ∧
      value (k+1) b = joinParts (-(HashLife.ticks k:Int)) (shrink f.before) := by
    simpa only [fits,reduce,pow,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] using ok
  obtain ⟨⟨⟨⟨⟨⟨⟨time,large⟩,half⟩,near⟩,good⟩,ea⟩,ec⟩,eb⟩ := ok'
  rw [value_eq] at ea ec eb
  have st := span_ticks k
  have sp : span (k+1) = span k + span k := rfl
  have tp : HashLife.ticks (k+1) = HashLife.ticks k + HashLife.ticks k := rfl
  obtain ⟨bd,tot⟩ := clean_ok _ _ _ good
  have small : bounds (-(m:Int)) m f.before = true := by
    simp only [within,shrink,List.all_map,List.all_eq_true,Function.comp,decide_eq_true_eq] at near
    simp only [bounds,List.all_eq_true,decide_eq_true_eq]
    exact fun z hz => near z hz
  have out (d : Int) (hd : d < -(m:Int) ∨ (m:Int) ≤ d) : paint f.before d = 13 := exterior small hd
  have ether (t : Tree) (e : packed (k+1) (read (k+1) t) = 0) (lo : Int)
      (hlo : lo + span (k+1) ≤ -span k ∨ span k ≤ lo) :
      window (paint f.before) lo (k+1) = read (k+1) t := by
    apply packed_inj
    rw [e,pack_window]
    apply tzero
    intro j l u
    rw [out j (by omega)]; rfl
  have mid : window (paint f.before) (-span k) (k+1) = read (k+1) b := by
    apply packed_inj
    rw [eb,pack_window,st,tot _ (by omega)]
  have free := h (paint f.before) (-3*span k) (ether a ea _ (by omega))
    (by rw [← mid]; congr 1; omega) (ether c ec _ (by omega))
  intro s hs p
  rw [time] at hs
  by_cases l : 4*(-3*span k)+s ≤ p
  · by_cases u : p+128 ≤ 4*(-3*span k+3*span (k+1))-s
    · exact free s hs p l u
    · exact background fun d hl _ => out d (by omega)
  · exact background fun d _ hu => out d (by omega)

theorem finish (key : Key) (k : Nat) (a b c : Tree) (h : T k a b c)
    (ok : (delay k key && fits k a b c (prepare k key)) = true) : Absent (spec key) := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
  apply absent_of k a b c _ h
  rwa [correct k key h₁]

/-! Consecutive members of a family of collisions. -/
def Run (f : Nat → Key) (lo n : Nat) : Prop := ∀ i, lo ≤ i → i < lo+n → Absent (spec (f i))

theorem Run.one (f : Nat → Key) (i : Nat) (h : Absent (spec (f i))) : Run f i 1 := by
  intro j l u
  rwa [show j = i by omega]

theorem Run.append (f : Nat → Key) (lo m n : Nat) (a : Run f lo m) (b : Run f (lo+m) n) :
    Run f lo (m+n) := by
  intro i l u
  by_cases h : i < lo+m
  · exact a i l h
  · exact b i (by omega) (by omega)

/-- The families, with the amplitude or the weight as the argument. -/
def west (k j n : Nat) : Key := .west k n j
def eastward (k n : Nat) : Key := .eastward k n
def passive (n : Nat) : Key := .passive n
def single (n : Nat) : Key := match n with
  | 0 => .active | 1 => .overflow | 2 => .head 2 | _ => .head 18
def writer (h : Nat) (b : Bool) (i d : Nat) : Key := .writer d h b i

end Interior
