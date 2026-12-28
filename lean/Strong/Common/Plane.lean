import Universal.Grid

/-! A finite computation on the whole alternating plane. All changes at
every tick have a two-pixel margin. In particular no outgoing debris can
be discarded by the edges of the simulation box. -/
namespace CA.Sparse461
abbrev host := Rule.ofNat 461
def full : Nat := 2 ^ (40*40) - 1
def mask (d : Nat) : Nat :=
  (List.range 40).foldl (fun z j =>
    if d ≤ j ∧ j < 40-d then z ||| ((2^(40-2*d)-1) <<< (40*j+d)) else z) 0

def fill (b : Bool) := if b then full else 0
def pic (b : Bool) (s : Nat) : Config Bool := fun x y =>
  if 0 ≤ x ∧ x < 40 ∧ 0 ≤ y ∧ y < 40 then
    cellAt 40 (s ^^^ fill b) x.toNat y.toNat else b

def next (b : Bool) (s : Nat) : Nat :=
  (host.packedStep 40 full (s ^^^ fill b) ^^^ fill (!b)) &&& mask 1

def valid (finish : Nat) : Nat → Bool → Nat → Bool
  | 0,b,s => !b && s == finish
  | n+1,b,s => (s &&& mask 2 == s) && valid finish n (!b) (next b s)

-- The packed 40 × 40 masks use 1600 bits and evaluate by kernel reduction.
set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem masks (d : Nat) (hd : d ∈ [1,2]) (x y : Nat) (hx : x < 40) (hy : y < 40) :
    (mask d).testBit (y*40+x) = decide (d ≤ x ∧ x+d < 40 ∧ d ≤ y ∧ y+d < 40) := by
  have k : ∀ z ∈ [1,2], ∀ i j : Fin 40,
      (mask z).testBit (j.val*40+i.val) =
      decide (z ≤ i.val ∧ i.val+z < 40 ∧ z ≤ j.val ∧ j.val+z < 40) := by decide +kernel
  exact k d hd ⟨x,hx⟩ ⟨y,hy⟩

theorem back (b : Bool) (i : Nat) (hi : i < 40*40) : (fill b).testBit i = b := by
  cases b
  · simp [fill]
  · change (2^(40*40)-1 : Nat).testBit i = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true hi]

theorem edge (s : Nat) (b : Bool) (h : s &&& mask 2 = s) (x y : Int)
    (out : ¬(2 ≤ x ∧ x < 38 ∧ 2 ≤ y ∧ y < 38)) : pic b s x y = b := by
  unfold pic
  split
  · have off : s.testBit (y.toNat*40+x.toNat) = false := by
      rw [←h,Nat.testBit_and,masks 2 (by decide) _ _ (by omega) (by omega)]
      rw [decide_eq_false (by omega),Bool.and_false]
    unfold cellAt
    rw [Nat.testBit_xor,off,back b _ (by omega),Bool.false_xor]
  · rfl

private theorem onBoard {p : Prop} [Decidable p] (h : p) {a b : Bool} :
    (if p then a else b) = a := by simp [h]

theorem once (s : Nat) (b : Bool) (h : s &&& mask 2 = s) :
    host.ca.step (pic b s) = pic (!b) (next b s) := by
  funext x y
  rw [Rule.step_eq]
  by_cases ok : 1 ≤ x ∧ x < 39 ∧ 1 ≤ y ∧ y < 39
  · simp only [pic,onBoard (show 0 ≤ x ∧ x < 40 ∧ 0 ≤ y ∧ y < 40 by omega),
      onBoard (show 0 ≤ x ∧ x < 40 ∧ 0 ≤ y-1 ∧ y-1 < 40 by omega),
      onBoard (show 0 ≤ x+1 ∧ x+1 < 40 ∧ 0 ≤ y ∧ y < 40 by omega),
      onBoard (show 0 ≤ x ∧ x < 40 ∧ 0 ≤ y+1 ∧ y+1 < 40 by omega),
      onBoard (show 0 ≤ x-1 ∧ x-1 < 40 ∧ 0 ≤ y ∧ y < 40 by omega)]
    rw [show (x-1).toNat = x.toNat-1 by omega,show (x+1).toNat = x.toNat+1 by omega,
        show (y-1).toNat = y.toNat-1 by omega,show (y+1).toNat = y.toNat+1 by omega]
    rw [← host.cellAt_packedStep 40 40 _ _ _ (by omega) (by omega) (by omega) (by omega)]
    unfold cellAt next full
    rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor,masks 1 (by decide) _ _ (by omega) (by omega),
        decide_eq_true (by omega),Bool.and_true,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  · rw [edge s b h _ _ (by omega),edge s b h _ _ (by omega),edge s b h _ _ (by omega),
        edge s b h _ _ (by omega),edge s b h _ _ (by omega)]
    have flip : host.next b b b b b = !b := by cases b <;> rfl
    rw [flip]
    unfold pic
    split
    · unfold cellAt next
      rw [Nat.testBit_xor,Nat.testBit_and,masks 1 (by decide) _ _ (by omega) (by omega),
          decide_eq_false (by omega),Bool.and_false,Bool.false_xor,back _ _ (by omega)]
    · rfl

theorem sound (f n s : Nat) (b : Bool) (h : valid f n b s = true) :
    iter host.ca.step n (pic b s) = pic false f := by
  induction n generalizing b s with
  | zero =>
    simp only [valid,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at h
    rw [h.1,h.2]
    rfl
  | succ n ih =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
    rw [iter,once _ _ h.1]
    exact ih _ _ h.2

def move (i : Int) (p : Config Bool) : Config Bool := fun x y => p (x-i) (y-i)

theorem forward (s t : Nat) (hs : s &&& mask 2 = s) (ht : t &&& mask 2 = t)
    (e : s <<< 41 = t) : pic false t = move 1 (pic false s) := by
  funext x y
  unfold move
  by_cases ok : 1 ≤ x ∧ x < 40 ∧ 1 ≤ y ∧ y < 40
  · rw [← e]
    simp only [pic,onBoard (show 0 ≤ x ∧ x < 40 ∧ 0 ≤ y ∧ y < 40 by omega),
      onBoard (show 0 ≤ x-1 ∧ x-1 < 40 ∧ 0 ≤ y-1 ∧ y-1 < 40 by omega),
      fill,Bool.false_eq_true,ite_false,Nat.xor_zero,cellAt,Nat.testBit_shiftLeft]
    rw [show y.toNat*40+x.toNat-41=(y-1).toNat*40+(x-1).toNat by omega,
        decide_eq_true (by omega),Bool.true_and]
  · rw [edge _ _ ht _ _ (by omega),edge _ _ hs _ _ (by omega)]

theorem backward (s t : Nat) (hs : s &&& mask 2 = s) (ht : t &&& mask 2 = t)
    (e : t <<< 41 = s) : pic false t = move (-1) (pic false s) := by
  rw [forward t s ht hs e]
  funext x y
  unfold move
  rw [show x-(-1)-1=x by omega,show y-(-1)-1=y by omega]

#print axioms sound
end CA.Sparse461
