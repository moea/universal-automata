import Universal.Rules

/-! Exhaust the local cases needed in the finite-change argument.
Each code is a vertically periodic array. The target column parity is
fixed before the elementary input triple is chosen. At intermediate
ticks on a width-two code, both physical columns must still have fixed
values on the two rows bordering the cut. -/
namespace CA.Band
structure Code where
  hosts : List Nat
  width : Nat
  period : Nat
  height : Nat
  cut : Nat
  inverted : Bool
  atPixel : Bool → Nat → Bool → Nat → Nat → Bool

def one (ns : List Nat) (cut : Nat) (even odd : List String) : Code :=
  ⟨ns, 1, even.length, (even.getD 0 "").length, cut, false,
    fun p i m _ y =>
      match (((if p then odd else even).getD i "").toList.getD y '?') with
      | 'a' => m
      | 'A' => !m
      | '1' => true
      | _ => false⟩

def pair (ns : List Nat) (cut : Nat) (z o : List String) : Code :=
  ⟨ns, 2, 1, 6, cut, true, fun _ _ m j y =>
    (((if m then o else z).getD j "").toList.getD y '?') == '1'⟩

def spacer : Code :=
  ⟨[1205,1269], 2, 2, 10, 4, false, fun p x m j y =>
    let row := [27,15,30,28,28,28,15,19,19,19].getD y 0
    row.testBit (if j == 1 then 4 else 2*((p.toNat+x)%2)+m.toNat)⟩

def casesList : List Code :=
  let a := "a111010"
  let b := "a010111"
  [one [2709,2741,2773,2805] 3 ["a1a010"] ["a1a010"],
   one [678,679,2726] 2 ["1A00","a011"] ["A100","0a11"],
   one [1368,1369,3416] 2 ["1A00","a011"] ["a011","1A00"],
   one [1557,1589,1621] 2 ["0A10","a110"] ["a110","0A10"],
   one [2442,2474,2506] 2 ["0A10","a110"] ["A001","1a01"],
   one [2717,2749,2781,2813] 2 [a,a,b,b] [b,b,a,a],
   one [2254] 2 ["AA010","aa101"] ["AA010","aa101"],
   one [1841] 2 ["AA010","aa101"] ["aa101","AA010"],
   pair [398,430,462,494] 1 ["101010","101010"] ["001000","001000"],
   pair [902,934,966,998] 4 ["111111","000000"] ["000011","000000"],
   spacer]

def test (c : Code) (n : Nat) (p : Bool) (i : Nat) (l m r : Bool) : Bool :=
  let w : Int := c.width
  let f := (Rule.ofNat n).ca.step
  let init : Config Bool := fun x y =>
    let k := x / w
    c.atPixel p (((i:Int)+k) % c.period).toNat (if k < 0 then l else if k > 0 then r else m)
      (x % w).toNat (y % c.height).toNat
  let empty : Config Bool := fun x y =>
    c.atPixel p (((i:Int)+x/w) % c.period).toNat false (x % w).toNat (y % c.height).toNat
  let final := iter f c.width init
  (List.range c.width).all fun j =>
    ((List.range c.height).all fun y =>
      final j y == c.atPixel (!p) i (m ^^ (l || r)) j y) &&
    ([c.cut,c.cut+1].all fun y =>
      init j y == empty j y && (c.width == 1 || f init j y == f empty j y))

def good (c : Code) : Prop :=
  (c.width = 1 ∨ c.width = 2) ∧ (c.period = 1 ∨ c.period = 2 ∨ c.period = 4) ∧
  c.cut+1 < c.height ∧
  (∀ i ∈ [1,3], ∀ m, c.atPixel false (i%c.period) m 0 0 = (m ^^ c.inverted)) ∧
  ∀ n ∈ c.hosts, ∀ p, ∀ i ∈ List.range c.period, ∀ l m r, test c n p i l m r = true

instance (c : Code) : Decidable (good c) := by unfold good; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem all_cases : ∀ c ∈ casesList, good c := by decide +kernel

end CA.Band
