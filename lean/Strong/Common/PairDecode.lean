import Epoch

/-! Reading the write history back from the memory diagonal.

The diagonal of `field k L t` is the sum modulo two of one clock pulse
per write in `L`. A pulse of age `g` ends at index `g`, and every later
write is at least two steps younger. Peeling the oldest remaining pulse
therefore returns every write bit whose slot has started. The last
section applies this to the plane that both hosts produce from real
write and probe particles. -/
namespace CA.Diagonal.Pair.Echo

/-- The pulse of slot `a` seen at diagonal index `x` at step `t`. -/
def trace (k t : Nat) (x : Int) (a : Nat) : Bool :=
  if a*2^k ≤ t then clock (t-a*2^k) x else false

/-- What is left of a diagonal reading after removing the slots below `m`. -/
def resid (k t : Nat) (d : Int → Bool) : Nat → Int → Bool
  | 0 => d
  | m+1 => fun x => resid k t d m x ^^
      ((decide (m*2^k ≤ t) && resid k t d m ((t-m*2^k : Nat) : Int)) && clock (t-m*2^k) x)

/-- The decoder: the write bit of slot `m` read from a diagonal at step `t`. -/
def decodeBit (k t : Nat) (d : Int → Bool) (m : Nat) : Bool :=
  decide (m*2^k ≤ t) && resid k t d m ((t-m*2^k : Nat) : Int)

/-- Parity of the number of occurrences of `m`, matching `fold`. -/
def count (L : List Nat) (m : Nat) : Bool := fold L (fun a => decide (a = m))

theorem fold_ext (L : List Nat) (f g : Nat → Bool) (h : ∀ a, f a = g a) :
    fold L f = fold L g := by
  have e : f = g := funext h
  rw [e]

theorem fold_and (L : List Nat) (f g : Nat → Bool) (c : Bool) :
    (fold L f ^^ (fold L g && c)) = fold L (fun a => f a ^^ (g a && c)) := by
  induction L with
  | nil => cases c <;> rfl
  | cons a as ih =>
    change ((f a ^^ fold as f) ^^ ((g a ^^ fold as g) && c)) =
      ((f a ^^ (g a && c)) ^^ fold as (fun a => f a ^^ (g a && c)))
    rw [←ih]
    cases f a <;> cases g a <;> cases c <;> cases fold as f <;> cases fold as g <;> rfl

theorem clock_edge (g : Nat) : clock g (g : Int) = true := by
  unfold clock line
  rw [(extremes g).2]
  rfl

theorem clock_far (g : Nat) (x : Int) (far : (g : Int)+2 ≤ x) : clock g x = false := by
  unfold clock line
  rw [outside g x (by omega),outside g (x-1) (by omega)]
  rfl

theorem two_le (k : Nat) (hk : 1 ≤ k) : 2 ≤ 2^k := by
  have h := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  rw [Nat.pow_one] at h
  exact h

/-- A younger slot does not reach the right end of an older pulse. -/
theorem trace_younger (k t m a : Nat) (hk : 1 ≤ k) (hm : m*2^k ≤ t) (lt : m < a) :
    trace k t ((t-m*2^k : Nat) : Int) a = false := by
  unfold trace
  split
  · rename_i ha
    have step := Nat.mul_le_mul_right (2^k) (show m+1 ≤ a from lt)
    rw [Nat.add_mul,Nat.one_mul] at step
    have two := two_le k hk
    exact clock_far _ _ (by omega)
  · rfl

theorem trace_self (k t m : Nat) (hm : m*2^k ≤ t) :
    trace k t ((t-m*2^k : Nat) : Int) m = true := by
  unfold trace
  rw [if_pos hm]
  exact clock_edge _

/-- After `m` rounds exactly the slots from `m` on remain. -/
theorem resid_spec (k : Nat) (hk : 1 ≤ k) (L : List Nat) (t : Nat) :
    ∀ (m : Nat) (x : Int), resid k t (fun x => fold L (trace k t x)) m x =
      fold L (fun a => decide (m ≤ a) && trace k t x a)
  | 0, x => by
      apply fold_ext
      intro a
      simp
  | m+1, x => by
      change (resid k t _ m x ^^ ((decide (m*2^k ≤ t) &&
        resid k t _ m ((t-m*2^k : Nat) : Int)) && clock (t-m*2^k) x)) = _
      rw [resid_spec k hk L t m x,resid_spec k hk L t m _]
      by_cases hm : m*2^k ≤ t
      · have top : fold L (fun a => decide (m ≤ a) && trace k t ((t-m*2^k : Nat) : Int) a) =
            fold L (fun a => decide (a = m)) := by
          apply fold_ext
          intro a
          rcases Nat.lt_trichotomy a m with lt|eq|gt
          · rw [decide_eq_false (show ¬ m ≤ a by omega),decide_eq_false (show ¬ a = m by omega)]; rfl
          · subst eq
            rw [trace_self k t a hm]; simp
          · rw [trace_younger k t m a hk hm gt,decide_eq_false (show ¬ a = m by omega)]; simp
        rw [top,decide_eq_true hm,Bool.true_and,fold_and]
        apply fold_ext
        intro a
        by_cases eq : a = m
        · subst eq
          have e : trace k t x a = clock (t-a*2^k) x := by unfold trace; rw [if_pos hm]
          rw [e,decide_eq_true (Nat.le_refl a),decide_eq_true rfl,
            decide_eq_false (by omega)]
          cases clock (t-a*2^k) x <;> rfl
        · rw [decide_eq_false eq]
          have same : decide (m ≤ a) = decide (m+1 ≤ a) := by
            by_cases le : m ≤ a
            · rw [decide_eq_true le,decide_eq_true (by omega)]
            · rw [decide_eq_false le,decide_eq_false (by omega)]
          rw [same]
          cases decide (m+1 ≤ a) && trace k t x a <;> rfl
      · rw [decide_eq_false hm,Bool.false_and,Bool.false_and,Bool.xor_false]
        apply fold_ext
        intro a
        by_cases eq : a = m
        · subst eq
          have e : trace k t x a = false := by unfold trace; rw [if_neg hm]
          rw [e]; simp
        · have same : decide (m ≤ a) = decide (m+1 ≤ a) := by
            by_cases le : m ≤ a
            · rw [decide_eq_true le,decide_eq_true (by omega)]
            · rw [decide_eq_false le,decide_eq_false (by omega)]
          rw [same]

/-- The decoder returns, for every started slot, the parity of its writes. -/
theorem decode_fold (k : Nat) (hk : 1 ≤ k) (L : List Nat) (t m : Nat) (hm : m*2^k ≤ t) :
    decodeBit k t (fun x => fold L (trace k t x)) m = count L m := by
  unfold decodeBit count
  rw [decide_eq_true hm,Bool.true_and,resid_spec k hk L t m _]
  apply fold_ext
  intro a
  rcases Nat.lt_trichotomy a m with lt|eq|gt
  · rw [decide_eq_false (show ¬ m ≤ a by omega),decide_eq_false (show ¬ a = m by omega)]; rfl
  · subst eq
    rw [trace_self k t a hm]; simp
  · rw [trace_younger k t m a hk hm gt,decide_eq_false (show ¬ a = m by omega)]; simp

/-- The same statement for the painted line of superposed writes. -/
theorem decode_field (k : Nat) (hk : 1 ≤ k) (L : List Nat) (t m : Nat) (hm : m*2^k ≤ t) :
    decodeBit k t (fun x => field k L t x x) m = count L m := by
  have e : (fun x => field k L t x x) = (fun x => fold L (trace k t x)) := by
    funext x
    rw [superpose k L t hk x]
    rfl
  rw [e]
  exact decode_fold k hk L t m hm

/-- With a write in slot zero the line shows its own age: the last live
diagonal site is `t+1`. -/
theorem field_top (k : Nat) (hk : 1 ≤ k) (L : List Nat) (t : Nat) :
    field k L t ((t : Int)+1) ((t : Int)+1) = count L 0 := by
  rw [superpose k L t hk]
  unfold count
  apply fold_ext
  intro a
  by_cases z : a = 0
  · subst z
    have e : clock t ((t : Int)+1) = true := by
      unfold clock line
      rw [show (t : Int)+1-1 = (t : Int) by omega,(extremes t).2]
      simp
    simp [e]
  · have pos := Nat.mul_le_mul_right (2^k) (show 1 ≤ a by omega)
    rw [Nat.one_mul] at pos
    have two := two_le k hk
    rw [decide_eq_false z]
    split
    · exact clock_far _ _ (by omega)
    · rfl

theorem field_beyond (k : Nat) (hk : 1 ≤ k) (L : List Nat) (t : Nat) (x : Int)
    (far : (t : Int)+2 ≤ x) : field k L t x x = false := by
  rw [superpose k L t hk]
  have e : (fun m => if m*2^k ≤ t then clock (t-m*2^k) x else false) = fun _ => false := by
    funext a
    split
    · exact clock_far _ _ (by omega)
    · rfl
  rw [e]
  induction L with
  | nil => rfl
  | cons a as ih => change (false ^^ fold as (fun _ => false)) = false; rw [ih]; rfl

#print axioms decode_field
#print axioms field_top
#print axioms field_beyond
end CA.Diagonal.Pair.Echo

namespace CA.Echo.Port
open Diagonal.Pair.Echo

/-- In the list of writes before slot `q`, slot `m` occurs once if it was
written and not at all otherwise. -/
theorem count_history (W : Stream) (m : Nat) :
    ∀ q, count (history W q) m = (decide (m < q) && W m)
  | 0 => by simp [history,count,fold]
  | q+1 => by
      have ih := count_history W m q
      unfold count at ih ⊢
      unfold history
      by_cases w : W q = true
      · rw [if_pos w]
        change (decide (q = m) ^^ fold (history W q) (fun a => decide (a = m))) = _
        rw [ih]
        rcases Nat.lt_trichotomy m q with lt|eq|gt
        · rw [decide_eq_false (by omega),decide_eq_true lt,decide_eq_true (by omega)]; simp
        · subst eq
          rw [decide_eq_true rfl,decide_eq_false (by omega),decide_eq_true (by omega),w]; rfl
        · rw [decide_eq_false (by omega),decide_eq_false (by omega),decide_eq_false (by omega)]; rfl
      · rw [if_neg w,ih]
        rcases Nat.lt_trichotomy m q with lt|eq|gt
        · rw [decide_eq_true lt,decide_eq_true (by omega)]
        · subst eq
          have f : W m = false := by cases h : W m <;> simp_all
          rw [f]; simp
        · rw [decide_eq_false (by omega),decide_eq_false (by omega)]

/-- **The decoder on the plane of either host.** Start from the two clock
particles, let the write and probe particles of slots `1, …, n` arrive as
in `execute`, and remove each returned probe. The hypothesis is the
weaker of the two admissibility conditions: no probe in slot zero or in a
write slot, and no two writes a power of two apart. The diagonal of the resulting
plane gives back every write bit up to slot `n`. The local origin of the
packed picture is at `(20, 20)`. -/
theorem decode_execute (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (size : 32 ≤ 2^k) (W A : Stream) (ok : AllowedGap W A)
    (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int))
    (n m : Nat) (hm : m ≤ n) :
    decodeBit k ((n+1)*2^k-4) (fun i => execute r k s W A n (i+20) (i+20)) m = W m := by
  rw [exact_execution_gap r hr k hk size W A ok s hs xl xr n]
  have e : (fun i : Int => before k W (n+1) (i+20) (i+20)) =
      (fun i => field k (history W (n+1)) ((n+1)*2^k-4) i i) := by
    funext i
    unfold before slice
    rw [show i+20-20+0 = i by omega]
  have le := Nat.mul_le_mul_right (2^k) (show m+1 ≤ n+1 by omega)
  rw [Nat.add_mul,Nat.one_mul] at le
  rw [e,decode_field k (by omega) _ _ m (by omega),count_history,
    decide_eq_true (by omega),Bool.true_and]

/-- The same plane shows its own age, because slot zero carries the clock
mark: the last live diagonal site is `(n+1)*2^k-4+1` past the write site. -/
theorem execute_top (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (size : 32 ≤ 2^k) (W A : Stream) (ok : AllowedGap W A)
    (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int))
    (n : Nat) (i : Int) :
    (i = (((n+1)*2^k-4 : Nat) : Int)+1 →
      execute r k s W A n (i+20) (i+20) = W 0) ∧
    ((((n+1)*2^k-4 : Nat) : Int)+2 ≤ i →
      execute r k s W A n (i+20) (i+20) = false) := by
  rw [exact_execution_gap r hr k hk size W A ok s hs xl xr n]
  have e : before k W (n+1) (i+20) (i+20) =
      field k (history W (n+1)) ((n+1)*2^k-4) i i := by
    unfold before slice
    rw [show i+20-20+0 = i by omega]
  rw [e]
  constructor
  · intro h
    subst h
    rw [field_top k (by omega),count_history,decide_eq_true (by omega),Bool.true_and]
  · intro h
    exact field_beyond k (by omega) _ _ i h

#print axioms count_history
#print axioms decode_execute
#print axioms execute_top
end CA.Echo.Port
