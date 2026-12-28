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
    (Weak.allRules.filter outerTotalistic).length = 64 ∧
    allIntrinsic.filter outerTotalistic = [252,3312] ∧
    (Weak.extra.filter outerTotalistic).length = 53 ∧
    Weak.allRules.filter totalistic = [990,206,2254,1841] ∧
    [990,206,2254,1841].map exchangeNumber = [2115,2255,2254,1841] ∧
    (Weak.allRules.filter blinking).length = 29 ∧
    Weak.allRules.filter (fun n => exchangeNumber n == n) =
      [3164,931,2646,2614,1449,1481,2254,679,2726,1369,3416,1589,1621,1841,
       2474,2506,599,3496,315,3780] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The Rule 110 strip contributes one blinking outer-totalistic class. -/
theorem extended :
    (Weak.augmented.filter outerTotalistic).length = 65 ∧
    (Weak.augmented.filter blinking).length = 30 ∧
    Weak.augmented.filter totalistic = [990,206,2254,1841] ∧
    exchangeNumber 1121 = 1949 := by decide +kernel

/-- Entries used by the finite-box argument on both backgrounds. -/
theorem box :
    let circuits := allIntrinsic ++ rulesD
    let base := circuits.filter (fun n => !blinking n)
    let extra := [3156,3164]
    let xs := base ++ extra ++ [931]
    circuits.filter blinking = [453,461] ∧ base.length = 36 ∧
    (∀ n ∈ base ++ extra, !(n.testBit 0) && !(n.testBit 1) &&
      (!(n.testBit 11) || n.testBit 10)) ∧
    (base.filter (fun n => n.testBit 11)).length = 27 ∧
    (∀ n ∈ extra, n.testBit 10 && n.testBit 11) ∧
    xs.length = 39 ∧ (xs ++ xs.map exchangeNumber).eraseDups.length = 76 := by decide +kernel

/-- On all 32 inputs, the counting descriptions are exact. The last
conjunct isolates the one entry which distinguishes Banks from 3312. -/
theorem comparison : ∀ m u r d l : Bool,
    let n := u.toNat + r.toNat + d.toNat + l.toNat
    (Rule.ofNat 252).next m u r d l = (m ^^ decide (n ≥ 2)) ∧
    (Rule.ofNat 3312).next m u r d l = (if n = 2 then false else if n ≥ 3 then true else m) ∧
    (Rule.ofNat 990).next m u r d l = decide (1 ≤ n + m.toNat ∧ n + m.toNat ≤ 3) ∧
    ((Rule.ofNat 3824).next m u r d l != (Rule.ofNat 3312).next m u r d l) =
      (m && decide (n = 2) && (u == d)) := by decide +kernel

end Detector.Counts
