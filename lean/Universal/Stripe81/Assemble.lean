import Universal.Stripe81.StripeBase

/-! Assemble the certified strips on the infinite plane. Rows are numbered
downwards. Row `-k` contains generation `k`, with cell `-i` in column `i`.
Its local clock starts at `-516*k` so all inactive strips start in phase. -/
namespace CA.Stripe

private def tile (f : Elementary) (a : Int → Bool) (i j : Int) : Kind :=
  if j ≤ 0 then
    let b := iter (rowStep f) (-j).toNat a
    .block (b (-i-1)) (b (-i)) (b (-i+1))
  else if j = 1 then .cap (a (-i)) else .blank

private def phase (j : Int) (t : Nat) : Int :=
  if j ≤ 0 then (t : Int) + 516*j else t

private theorem allowed (f : Elementary) (a : Int → Bool) (i j : Int) (t : Nat) :
    legal (tile f a i j) (phase j t) := by
  unfold tile phase
  split
  · trivial
  · split <;> exact Int.natCast_nonneg t

variable {f : Elementary}

private def ev (v : Valid f) (a : Int → Bool) (i j : Int) (t : Nat) :=
  v.view (tile f a i j) (phase j t)

/- The two adjacent views agree on both cells straddling a seam. Horizontal
neighbours use the same two input bits, in reverse spatial order. -/
private theorem across (v : Valid f) (a : Int → Bool) (i j : Int) (t : Nat)
    (y : Int) (y0 : 0 ≤ y) (y1 : y < 128) (d : Int) (d0 : 0 ≤ d) (d1 : d < 2) :
    ev v a i j t (63+d) y = ev v a (i+1) j t (d-1) y := by
  refine (v.horiz _ _ y (allowed f a i j t) y0 y1 d d0 d1).2.trans
    (Eq.trans ?_ (v.horiz _ _ y (allowed f a (i+1) j t) y0 y1 d d0 d1).1.symm)
  by_cases h : j ≤ 0
  · simp only [tile, ite_eq_left h, show -(i+1) = -i-1 by omega,
      show -i-1+1 = -i by omega]
  · by_cases h' : j = 1
    · simp only [tile, ite_eq_right h, ite_eq_left h']
    · simp only [tile, ite_eq_right h, ite_eq_right h']

/- For two consecutive generations, the output of the lower strip is the
central bit of the upper strip. Its port runs 516 ticks behind. -/
private theorem along (v : Valid f) (a : Int → Bool) (i j : Int) (t : Nat)
    (x : Int) (x0 : 0 ≤ x) (x1 : x < 64) (d : Int) (d0 : 0 ≤ d) (d1 : d < 2) :
    ev v a i j t x (127+d) = ev v a i (j+1) t x (d-1) := by
  refine (v.vert _ _ x (allowed f a i j t) x0 x1 d d0 d1).2.trans
    (Eq.trans ?_ (v.vert _ _ x (allowed f a i (j+1) t) x0 x1 d d0 d1).1.symm)
  rcases (show j < 0 ∨ j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with h | rfl | rfl | h
  · have e : iter (rowStep f) (-j).toNat a = rowStep f (iter (rowStep f) (-(j+1)).toNat a) := by
      rw [show (-j).toNat = (-(j+1)).toNat + 1 by omega, iter_add]
      rfl
    simp only [tile, phase, ite_eq_left (show j ≤ 0 by omega), ite_eq_left (show j+1 ≤ 0 by omega),
      e, show (t : Int) + 516*(j+1) - 516 = t + 516*j by omega]
    rfl
  · simp [tile, phase, iter]
  · rfl
  · simp only [tile, phase, ite_eq_right (show ¬ j ≤ 0 by omega), ite_eq_right (show ¬ j+1 ≤ 0 by omega),
      ite_eq_right (show j ≠ 1 by omega), ite_eq_right (show j+1 ≠ 1 by omega)]

private theorem tiling (v : Valid f) (a : Int → Bool) (G : Nat) :
    Tiling (Rule.ofNat 81) 64 128 G (ev v a) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j t x y _ x0 x1 y0 y1
    have e : phase j (t+1) = phase j t + 1 := by unfold phase; split <;> omega
    unfold ev
    rw [e]
    exact v.step _ _ x y (allowed f a i j t) x0 x1 y0 y1
  · intro i j t y _ y0 y1
    exact across v a i j t y y0 y1 1 (by decide) (by decide)
  · intro i j t y _ y0 y1
    have e := across v a (i-1) j t y y0 y1 0 (by decide) (by decide)
    rw [show i-1+1 = i by omega] at e
    exact e.symm
  · intro i j t x _ x0 x1
    exact along v a i j t x x0 x1 1 (by decide) (by decide)
  · intro i j t x _ x0 x1
    have e := along v a i (j-1) t x x0 x1 0 (by decide) (by decide)
    rw [show j-1+1 = j by omega] at e
    exact e.symm

private def picture (v : Valid f) (u : Bool) (x y : Int) : Bool :=
  if y / 128 ≤ 0 then v.rest x (y % 128)
  else if y / 128 = 1 then v.seed u x (y % 128) else false

private theorem begins (v : Valid f) (a : Int → Bool) :
    (fun x y => picture v (a (-(x / 64))) (x % 64) y) = whole 64 128 (ev v a) 0 := by
  funext x y
  simp only [whole, picture, ev, tile, phase]
  symm
  split
  · apply v.init <;> omega
  · split
    · apply v.load <;> omega
    · apply v.dark <;> omega

/-- Every certified family of strips realizes its elementary rule on arbitrary initial rows. -/
theorem runs (v : Valid f) : RunsRowWith (rowStep f) (Rule.ofNat 81) 64 128 516 4 0 19 false := by
  refine ⟨by decide, by decide, by decide, by decide, false, picture v, ?_, ?_, ?_⟩
  · intro x y hy
    simp only [picture, ite_eq_left (show y / 128 ≤ 0 by omega),
      ite_eq_left (show (y - (↑(128 : Nat) : Int)) / 128 ≤ 0 by omega),
      show (y - (↑(128 : Nat) : Int)) % 128 = y % 128 by omega, and_self]
  · intro u x y hy
    simp only [picture, ite_eq_right (show ¬ y / 128 ≤ 0 by omega), ite_eq_right (show y / 128 ≠ 1 by omega)]
  · intro a k i
    simp only [Int.zero_mul, Int.zero_sub, Bool.false_xor]
    change iter (Rule.ofNat 81).ca.step (516*k+4)
      (fun x y => picture v (a (-(x / 64))) (x % 64) y) (64 * (-i) + 19) (127 - 128 * k) = _
    rw [begins, (tiling v a (516*k+4)).whole_eq _ (Nat.le_refl _)]
    simp only [whole, show (64 * (-i) + 19) / 64 = -i by omega,
      show (64 * (-i) + 19) % 64 = 19 by omega,
      show (127 - 128 * (k : Int)) / 128 = -(k : Int) by omega,
      show (127 - 128 * (k : Int)) % 128 = 127 by omega,
      ev, tile, phase, ite_eq_left (show -(k : Int) ≤ 0 by omega),
      show (↑(516*k+4 : Nat) : Int) + 516 * (-(k : Int)) = 4 by omega,
      Int.neg_neg, Int.toNat_natCast, v.read]

end CA.Stripe
