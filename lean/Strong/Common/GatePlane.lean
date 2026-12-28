import Universal.Grid

/-! A finite computation on the whole alternating plane. All changes at
every tick have a two-pixel margin. In particular no outgoing debris can
be discarded by the edges of the simulation box. -/
namespace CA.GatePlane
abbrev host (r : Nat) := Rule.ofNat r
def full : Nat := 2 ^ (64*64) - 1
def mask (d : Nat) : Nat :=
  (List.range 64).foldl (fun z j =>
    if d ≤ j ∧ j < 64-d then z ||| ((2^(64-2*d)-1) <<< (64*j+d)) else z) 0

def fill (b : Bool) := if b then full else 0
def pic (b : Bool) (s : Nat) : Config Bool := fun x y =>
  if 0 ≤ x ∧ x < 64 ∧ 0 ≤ y ∧ y < 64 then
    cellAt 64 (s ^^^ fill b) x.toNat y.toNat else b

def next (r : Nat) (b : Bool) (s : Nat) : Nat :=
  ((host r).packedStep 64 full (s ^^^ fill b) ^^^ fill (!b)) &&& mask 1

def valid (r finish : Nat) : Nat → Bool → Nat → Bool
  | 0,b,s => !b && s == finish
  | n+1,b,s => (s &&& mask 2 == s) && valid r finish n (!b) (next r b s)

set_option exponentiation.threshold 5000
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem masks (d : Nat) (hd : d ∈ [1,2]) (x y : Nat) (hx : x < 64) (hy : y < 64) :
    (mask d).testBit (y*64+x) = decide (d ≤ x ∧ x+d < 64 ∧ d ≤ y ∧ y+d < 64) := by
  have k : ∀ z ∈ [1,2], ∀ i j : Fin 64,
      (mask z).testBit (j.val*64+i.val) =
      decide (z ≤ i.val ∧ i.val+z < 64 ∧ z ≤ j.val ∧ j.val+z < 64) := by decide +kernel
  exact k d hd ⟨x,hx⟩ ⟨y,hy⟩

theorem back (b : Bool) (i : Nat) (hi : i < 64*64) : (fill b).testBit i = b := by
  cases b
  · simp [fill]
  · change (2^(64*64)-1 : Nat).testBit i = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true hi]

theorem edge (s : Nat) (b : Bool) (h : s &&& mask 2 = s) (x y : Int)
    (out : ¬(2 ≤ x ∧ x < 62 ∧ 2 ≤ y ∧ y < 62)) : pic b s x y = b := by
  unfold pic
  split
  · have off : s.testBit (y.toNat*64+x.toNat) = false := by
      rw [←h,Nat.testBit_and,masks 2 (by decide) _ _ (by omega) (by omega)]
      rw [decide_eq_false (by omega),Bool.and_false]
    unfold cellAt
    rw [Nat.testBit_xor,off,back b _ (by omega),Bool.false_xor]
  · rfl

private theorem onBoard {p : Prop} [Decidable p] (h : p) {a b : Bool} :
    (if p then a else b) = a := by simp [h]

theorem once (r : Nat) (hr : r ∈ [453,461]) (s : Nat) (b : Bool) (h : s &&& mask 2 = s) :
    (host r).ca.step (pic b s) = pic (!b) (next r b s) := by
  funext x y
  rw [Rule.step_eq]
  by_cases ok : 1 ≤ x ∧ x < 63 ∧ 1 ≤ y ∧ y < 63
  · simp only [pic,onBoard (show 0 ≤ x ∧ x < 64 ∧ 0 ≤ y ∧ y < 64 by omega),
      onBoard (show 0 ≤ x ∧ x < 64 ∧ 0 ≤ y-1 ∧ y-1 < 64 by omega),
      onBoard (show 0 ≤ x+1 ∧ x+1 < 64 ∧ 0 ≤ y ∧ y < 64 by omega),
      onBoard (show 0 ≤ x ∧ x < 64 ∧ 0 ≤ y+1 ∧ y+1 < 64 by omega),
      onBoard (show 0 ≤ x-1 ∧ x-1 < 64 ∧ 0 ≤ y ∧ y < 64 by omega)]
    rw [show (x-1).toNat = x.toNat-1 by omega,show (x+1).toNat = x.toNat+1 by omega,
        show (y-1).toNat = y.toNat-1 by omega,show (y+1).toNat = y.toNat+1 by omega]
    rw [← (host r).cellAt_packedStep 64 64 _ _ _ (by omega) (by omega) (by omega) (by omega)]
    unfold cellAt next full
    rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor,masks 1 (by decide) _ _ (by omega) (by omega),
        decide_eq_true (by omega),Bool.and_true,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  · rw [edge s b h _ _ (by omega),edge s b h _ _ (by omega),edge s b h _ _ (by omega),
        edge s b h _ _ (by omega),edge s b h _ _ (by omega)]
    have flip : (host r).next b b b b b = !b := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> cases b <;> rfl
    rw [flip]
    unfold pic
    split
    · unfold cellAt next
      rw [Nat.testBit_xor,Nat.testBit_and,masks 1 (by decide) _ _ (by omega) (by omega),
          decide_eq_false (by omega),Bool.and_false,Bool.false_xor,back _ _ (by omega)]
    · rfl

theorem sound (r : Nat) (hr : r ∈ [453,461]) (f n s : Nat) (b : Bool) (h : valid r f n b s = true) :
    iter (host r).ca.step n (pic b s) = pic false f := by
  induction n generalizing b s with
  | zero =>
    simp only [valid,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at h
    rw [h.1,h.2]
    rfl
  | succ n ih =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
    rw [iter,once r hr _ _ h.1]
    exact ih _ _ h.2

#print axioms sound
end CA.GatePlane
