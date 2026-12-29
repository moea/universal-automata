import LowerBound

/-! The rule comparisons in Sections 1 and 2. The bits are in the order
0, 1, 2 adjacent, 2 opposite, 3, 4 for births and then survivals. -/
namespace Detector.Counts
open CA Detector.Pairs

def outerTotalistic (n : Nat) : Bool :=
  (n.testBit 2 == n.testBit 3) && (n.testBit 8 == n.testBit 9)

/-- For totals 1 to 4, moving a live neighbour to the centre changes nothing. -/
def totalistic (n : Nat) : Bool :=
  outerTotalistic n && (n.testBit 1 == n.testBit 6) && (n.testBit 2 == n.testBit 7) &&
    (n.testBit 4 == n.testBit 8) && (n.testBit 5 == n.testBit 10)

def blinking (n : Nat) : Bool := n.testBit 0 && !(n.testBit 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem catalogue :
    (Weak.allRules.filter outerTotalistic).length = 65 ∧
    allIntrinsic.filter outerTotalistic = [252,3312] ∧
    (Weak.extra.filter outerTotalistic).length = 53 ∧
    Weak.allRules.filter totalistic = [990,206,2254,1841] ∧
    [990,206,2254,1841].map Weak.exchange = [2115,2255,2254,1841] ∧
    (Weak.allRules.filter blinking).length = 30 ∧
    Weak.allRules.filter (fun n => Weak.exchange n == n) =
      [3164,931,2646,2614,1449,1481,2254,679,2726,1369,3416,1589,1621,1841,
       2474,2506,599,3496,315,3780] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The Rule 110 strip contributes one blinking outer-totalistic class. -/
theorem extended :
    (Weak.augmented.filter outerTotalistic).length = 66 ∧
    (Weak.augmented.filter blinking).length = 31 ∧
    Weak.augmented.filter totalistic = [990,206,2254,1841] ∧
    Weak.exchange 1121 = 1949 := by decide +kernel

/-- On all 32 inputs, the counting descriptions are exact. The last
conjunct isolates the one entry which distinguishes Banks from 3312. -/
theorem comparison : ∀ m u r d l : Bool,
    let n := u.toNat + r.toNat + d.toNat + l.toNat
    (Rule.ofNat 252).next m u r d l = (m ^^ decide (n ≥ 2)) ∧
    (Rule.ofNat 3312).next m u r d l = (if n = 2 then false else if n ≥ 3 then true else m) ∧
    (Rule.ofNat 990).next m u r d l = decide (1 ≤ n + m.toNat ∧ n + m.toNat ≤ 3) ∧
    ((Rule.ofNat 3824).next m u r d l != (Rule.ofNat 3312).next m u r d l) =
      (m && decide (n = 2) && (u == d)) := by decide +kernel

open CA.Weak

/-- On every colour that can arise after one uniform update, a single
exceptional neighbour has no effect. The first step may enlarge the box. -/
def bounded (n : Nat) : Bool :=
  let b := n.testBit 0
  let s := n.testBit 11
  ((n.testBit 1 == b) || (b && s)) &&
    ((n.testBit 10 == s) || (!b && !s))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem box :
    (Weak.catalogue.filter bounded).length = 1536 ∧
    (classes.filter bounded).length = 784 ∧
    (Weak.allRules.filter bounded).length = 49 ∧
    ((withExchanges Weak.allRules).filter bounded).length = 90 ∧
    extra.filter bounded =
      [3164,931,3156,188,679,724,1368,3416,599,1448,3496,315,3780] ∧
    ((allIntrinsic ++ rulesD).filter fun n => !bounded n) = [453,461,81] ∧
    (∀ n ∈ Weak.catalogue, bounded n = bounded (exchange n)) := by decide +kernel

/-- The first 50 representatives in the grid count. For all 82 classes with
unrestricted tests and fixed exteriors see sparse_finite_bound in SparseCount. -/
def fixedStarts := allIntrinsic ++ rulesD ++ Strip54.rules ++ [931,3156]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fixed_counts :
    fixedStarts.length = 50 ∧ (withExchanges fixedStarts).length = 98 ∧
    (fixedStarts.map Strip54.representative).Nodup ∧
    (∀ n ∈ fixedStarts, n ∈ Weak.allRules) ∧
    (fixedStarts.filter bounded).length = 39 := by decide +kernel

def bg (n : Nat) (b : Bool) := if b then n.testBit 11 else n.testBit 0

def outside (R x y : Int) := x < -R ∨ R < x ∨ y < -R ∨ R < y
def inBox (R : Int) (b : Bool) (c : Config Bool) :=
  ∀ x y, outside R x y → c x y = b

theorem safe {n : Nat} (h : bounded n) (a : Bool) :
    let b := bg n a
    ∀ z : Bool, (Rule.ofNat n).next b z b b b = bg n b ∧
      (Rule.ofNat n).next b b z b b = bg n b ∧
      (Rule.ofNat n).next b b b z b = bg n b ∧
      (Rule.ofNat n).next b b b b z = bg n b := by
  have e : ∀ (u v w t a : Bool),
      ((v == u || u && t) && (w == t || !u && !t)) = true →
      (if (if a then t else u) then w = t else v = u) := by decide
  have eq := e _ _ _ _ a h
  change (if bg n a then n.testBit 10 = n.testBit 11 else n.testBit 1 = n.testBit 0) at eq
  dsimp only
  cases b : bg n a <;> rw [b] at eq <;> simp at eq <;> intro z <;> cases z <;>
    simp [Rule.next, Rule.ofNat, cls, bg, eq] <;> first | exact eq | rfl

theorem expand (n : Nat) {R : Int} {b : Bool} {c : Config Bool} (h : inBox R b c) :
    inBox (R+1) (bg n b) ((Rule.ofNat n).ca.step c) := by
  intro x y o
  unfold outside at o
  rw [Rule.step_eq, h x y (by unfold outside; omega), h x (y-1) (by unfold outside; omega),
    h (x+1) y (by unfold outside; omega), h x (y+1) (by unfold outside; omega),
    h (x-1) y (by unfold outside; omega)]
  cases b <;> rfl

theorem preserve {n : Nat} (ok : bounded n) {R : Int} {a : Bool} {c : Config Bool}
    (h : inBox R (bg n a) c) : inBox R (bg n (bg n a)) ((Rule.ofNat n).ca.step c) := by
  intro x y o
  rw [Rule.step_eq, h x y o]
  rcases o with l | r | u | d
  · rw [h x (y-1) (.inl l), h x (y+1) (.inl l), h (x-1) y (by unfold outside; omega)]
    exact (safe ok a _).2.1
  · rw [h x (y-1) (.inr (.inl r)), h x (y+1) (.inr (.inl r)), h (x+1) y (by unfold outside; omega)]
    exact (safe ok a _).2.2.2
  · rw [h (x+1) y (.inr (.inr (.inl u))), h (x-1) y (.inr (.inr (.inl u))),
        h x (y-1) (by unfold outside; omega)]
    exact (safe ok a _).2.2.1
  · rw [h (x+1) y (.inr (.inr (.inr d))), h (x-1) y (.inr (.inr (.inr d))),
        h x (y+1) (by unfold outside; omega)]
    exact (safe ok a _).1

theorem confined {n : Nat} (ok : bounded n) {R : Int} {b : Bool} {c : Config Bool}
    (h : inBox R b c) (t : Nat) :
    inBox (R+1) (iter (bg n) t b) (iter (Rule.ofNat n).ca.step t c) := by
  suffices ∀ s, inBox (R+1) (bg n (iter (bg n) s b))
      (iter (Rule.ofNat n).ca.step (s+1) c) by
    cases t with
    | zero => exact fun x y o => h x y (by unfold outside at *; omega)
    | succ s => rw [iter_add (bg n) s 1]; exact this s
  intro s
  induction s with
  | zero => exact expand n h
  | succ s ih =>
    rw [iter_add (bg n) s 1, iter_add _ (s+1) 1]
    exact preserve ok ih

end Detector.Counts
