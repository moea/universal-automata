import GateLogic
/-! Finite discrepancy bounds, including odd physical ticks. -/
namespace CA.Gate
open GatePlane

set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option exponentiation.threshold 5000

def dist (x y : Int) : Nat := x.natAbs + y.natAbs

def diamond : Nat :=
  (List.range 64).foldl (fun z j =>
    let k := 48 - (Int.ofNat j - 32).natAbs
    let lo := 32-k
    let hi := min 64 (33+k)
    z ||| ((2^(hi-lo)-1) <<< (64*j+lo))) 0

theorem diamond_bit : ∀ x y : Fin 64,
    diamond.testBit (y.val*64+x.val) =
      decide (dist ((x.val:Int)-32) ((y.val:Int)-32) ≤ 48) := by decide +kernel

def limited (r : Nat) : Nat → Bool → Nat → Bool
  | 0, _, s => s &&& diamond == s
  | n+1,b,s => (s &&& diamond == s) && (s &&& mask 2 == s) &&
      limited r n (!b) (GatePlane.next r b s)

theorem outside (s : Nat) (b : Bool) (h : s &&& diamond = s) (x y : Int)
    (far : 48 < dist (x-32) (y-32)) : pic b s x y = b := by
  unfold pic
  split
  · have hm := diamond_bit ⟨x.toNat,by omega⟩ ⟨y.toNat,by omega⟩
    simp only [Int.toNat_of_nonneg (show 0 ≤ x by omega),
      Int.toNat_of_nonneg (show 0 ≤ y by omega),decide_eq_false (Nat.not_le.mpr far)] at hm
    have off : s.testBit (y.toNat*64+x.toNat) = false := by
      rw [←h,Nat.testBit_and,hm,Bool.and_false]
    unfold cellAt
    rw [Nat.testBit_xor,off,back b _ (by omega),Bool.false_xor]
  · rfl

theorem confined (r : Nat) (hr : r ∈ [453,461]) (n k : Nat) (s : Nat) (b : Bool)
    (h : limited r n b s = true) (hk : k ≤ n) (x y : Int)
    (far : 48 < dist (x-32) (y-32)) :
    run r k (pic b s) x y = (b ^^ decide (k%2=1)) := by
  induction n generalizing k s b with
  | zero =>
    have : k=0 := by omega
    subst k
    simp only [limited,beq_iff_eq] at h
    simpa [run,iter] using outside s b h x y far
  | succ n ih =>
    simp only [limited,Bool.and_eq_true,beq_iff_eq] at h
    cases k with
    | zero => simpa [run,iter] using outside s b h.1.1 x y far
    | succ k =>
      have eq : run r (k+1) (pic b s) =
          run r k (pic (!b) (GatePlane.next r b s)) := by
        unfold run
        rw [iter,once r hr _ _ h.1.2]
      rw [eq,ih k _ _ h.2 (by omega)]
      by_cases a : k%2=1
      · rw [decide_eq_true a,decide_eq_false (by omega)]
        cases b <;> rfl
      · rw [decide_eq_false a,decide_eq_true (by omega)]
        cases b <;> rfl

def Localized (r duration : Nat) (c : Point) (s : Sites) : Prop :=
  ∀ k ≤ duration, ∀ x y : Int, 48 < dist (x-c.1) (y-c.2) →
    run r k (draw s) x y = decide (k%2=1)

theorem limit (r t : Nat) (p : Point) (s : Sites) (hr : r ∈ [453,461])
    (ok : (inside p s && limited r t false (pack p s)) = true) :
    Localized r t p s := by
  simp only [Bool.and_eq_true] at ok
  intro k hk x y far
  rw [shown p s ok.1,run_shift]
  unfold shift
  have d : 48 < dist (x-(p.1-32)-32) (y-(p.2-32)-32) := by
    rw [show x-(p.1-32)-32=x-p.1 by omega,show y-(p.2-32)-32=y-p.2 by omega]
    exact far
  simpa using confined r hr _ _ _ _ ok.2 hk _ _ d

#print axioms limit
end CA.Gate
