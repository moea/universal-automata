import CircuitOccurrence

/-! Check all relative translations of circuit readouts, packing one bit
per residue in the same padded coordinates as `CA.Shape.box`. The masks
are upper bounds on the colours that can occur. Relating them to the
local histories is a separate obligation. -/
namespace CA.Weak.CircuitOccurrence

structure PackedMasks where
  dynamic : Nat → Nat
  possible : Nat → Bool → Nat

namespace PackedMasks

def pos (c : Chart) (x y : Nat) := (y+1) * (c.W+2) + (x+1)

def view (m : PackedMasks) (c : Chart) : Masks where
  dynamic q x y := (m.dynamic q).testBit (pos c x y)
  possible q x y b := (m.possible q b).testBit (pos c x y)

/-- A vertical band of width n starting at column o. -/
def band (c : Chart) (o n : Nat) :=
  rep ((2^n - 1) <<< (o+1)) (c.W+2) c.H <<< (c.W+2)

private theorem in_band {c : Chart} {x y o n : Nat} (hy : y < c.H)
    (lo : o ≤ x) (hi : x < o+n) : (band c o n).testBit (pos c x y) = true := by
  simp only [band, pos, Nat.succ_mul, Nat.testBit_shiftLeft]
  rw [show y * (c.W+2) + (c.W+2) + (x+1) - (c.W+2) = y * (c.W+2) + (x+1) by omega]
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, testBit_rep _ _ _ _ ?_ _ hy⟩
  simp only [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

/-- Rotate the columns so the bit at x+a is tested at x. -/
def across (c : Chart) (s a : Nat) :=
  ((s >>> a) &&& band c 0 (c.W-a)) ||| ((s <<< (c.W-a)) &&& band c (c.W-a) a)

private theorem across_hit {c : Chart} {x y s a : Nat}
    (hx : x < c.W) (hy : y < c.H) (ha : a < c.W)
    (hit : s.testBit (pos c ((x+a)%c.W) y) = true) :
    (across c s a).testBit (pos c x y) = true := by
  simp only [across, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
  by_cases h : x+a < c.W
  · left
    refine ⟨?_, in_band hy (by omega) (by omega)⟩
    rw [Nat.testBit_shiftRight, show a + pos c x y = pos c (x+a) y by unfold pos; omega]
    rwa [Nat.mod_eq_of_lt h] at hit
  · right
    refine ⟨?_, in_band hy (by omega) (by omega)⟩
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by unfold pos; omega, ?_⟩
    rw [show pos c x y - (c.W-a) = pos c (x+a-c.W) y by unfold pos; omega]
    rwa [Nat.mod_eq_sub_mod (by omega : x+a ≥ c.W), Nat.mod_eq_of_lt (by omega)] at hit

/-- A set bit at displacement (x,y) allows a match to s at offset (a,b). -/
def shift (c : Chart) (s a b : Nat) :=
  let v := across c s (a % c.W)
  let r := b % c.H
  (v >>> (r * (c.W+2))) ||| (v <<< ((c.H-r) * (c.W+2)))

theorem shift_hit {c : Chart} {x y s a b : Nat} (hx : x < c.W) (hy : y < c.H)
    (hit : s.testBit (pos c ((x+a)%c.W) ((y+b)%c.H)) = true) :
    (shift c s a b).testBit (pos c x y) = true := by
  have ha := Nat.mod_lt a (by omega : 0 < c.W)
  have hb := Nat.mod_lt b (by omega : 0 < c.H)
  rw [← Nat.add_mod_mod x, ← Nat.add_mod_mod y] at hit
  have h := across_hit hx (Nat.mod_lt _ (by omega : 0 < c.H)) ha hit
  simp only [shift, Nat.testBit_or, Bool.or_eq_true]
  by_cases e : y + b%c.H < c.H
  · left
    rw [Nat.testBit_shiftRight]
    rw [Nat.mod_eq_of_lt e] at h
    rwa [show (b%c.H)*(c.W+2)+pos c x y = pos c x (y+b%c.H) by
      simp only [pos, Nat.succ_mul, Nat.add_mul]; omega]
  · right
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt e),
      Nat.mod_eq_of_lt (by omega : y + b%c.H - c.H < c.H)] at h
    have ar : pos c x y = pos c x (y + b%c.H - c.H) + (c.H - b%c.H)*(c.W+2) := by
      have eq : y = y + b%c.H - c.H + (c.H - b%c.H) := by omega
      conv => lhs; rw [eq]
      simp only [pos, Nat.succ_mul, Nat.add_mul]; omega
    rwa [Nat.testBit_shiftLeft, ar, Nat.add_sub_cancel, decide_eq_true (Nat.le_add_left _ _),
      Bool.true_and]

def keep (m : PackedMasks) (c : Chart) (q : Nat) :
    List (Nat × Nat × Bool) → Nat → Nat
  | [], s => s
  | (a,b,v)::gs, s => keep m c q gs (s &&& shift c (m.possible q v) a b)

private theorem keep_hit (m : PackedMasks) (c : Chart) (q x y : Nat)
    (hx : x < c.W) (hy : y < c.H) (gs : List (Nat × Nat × Bool))
    (hits : ∀ g ∈ gs, (m.view c).possible q ((x+g.1)%c.W) ((y+g.2.1)%c.H) g.2.2)
    (s : Nat) (h : s.testBit (pos c x y) = true) :
    (m.keep c q gs s).testBit (pos c x y) = true := by
  induction gs generalizing s with
  | nil => exact h
  | cons g gs ih =>
    rcases g with ⟨a,b,v⟩
    rw [keep]
    apply ih (fun z hz => hits z (List.mem_cons_of_mem _ hz))
    rw [Nat.testBit_and, h, Bool.true_and]
    exact shift_hit hx hy (hits (a,b,v) (by simp))

def candidates (m : PackedMasks) (c : Chart) (q : Nat) : Nat :=
  m.keep c q c.guards (shift c (m.dynamic q) c.px (c.H-1) &&& band c 0 c.W)

def check (m : PackedMasks) (c : Chart) : Bool :=
  (List.range c.P).all fun q => m.candidates c q == if q = 0 then 2^(pos c 0 0) else 0

theorem aligned {m : PackedMasks} {c : Chart} (h : m.check c = true) :
    Aligned c (m.view c) := by
  intro q hq x y hx hy hd guards
  have eq := eq_of_beq (List.all_eq_true.mp h q (List.mem_range.mpr hq))
  have hit : (m.candidates c q).testBit (pos c x y) = true := by
    apply keep_hit _ _ _ _ _ hx hy _ guards
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨shift_hit hx hy hd, in_band hy (by omega) (by omega)⟩
  rw [eq] at hit
  split at hit
  · rw [Nat.testBit_two_pow, decide_eq_true_eq] at hit
    simp only [pos, Nat.succ_mul, Nat.zero_mul] at hit
    have : y = 0 := by
      by_cases e : y = 0
      · exact e
      have := Nat.mul_pos (Nat.pos_of_ne_zero e) (by omega : 0 < c.W+2)
      omega
    exact ⟨by assumption, by omega, this⟩
  · simp at hit

#print axioms aligned
end PackedMasks
end CA.Weak.CircuitOccurrence
