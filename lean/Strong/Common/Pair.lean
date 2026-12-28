import Grow

/-! Elementary Rule 90 on one bare diagonal. Each active bit at i
occupies (i,i) and (i+1,i+1). Successive inputs use alternating parity. -/
namespace CA.Diagonal.Pair

abbrev Row := Int → Bool
def rule90 (w : Row) : Row := fun i => w (i-1) ^^ w (i+1)
def Alt (t : Nat) (w : Row) := ∀ i : Int, (i+t)%2 ≠ 0 → w i = false

def line (w : Row) (i : Int) : Bool := w i || w (i-1)
def paint (w : Row) : Config Bool := fun x y => decide (x=y) && line w x

private def local5 (v : Int) (a b c d e : Bool) : Config Bool := fun i j =>
  decide (v+i=j) &&
    (if i = -2 then a else if i = -1 then b else if i = 0 then c else if i = 1 then d else e)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem trial : ∀ n ∈ [453,461], ∀ k : Fin 7, ∀ a b c d e : Bool,
    ((a=b ∧ c=d) ∨ (b=c ∧ d=e)) →
    iter (Rule.ofNat n).ca.step 2 (local5 (k.val-3 : Int) a b c d e) 0 0 =
      (decide (k.val=3) && (b ^^ d)) := by decide +kernel

private def off (x y : Int) := max (-3) (min 3 (x-y))

private theorem view (w : Row) (x y i j : Int)
    (a : -2 ≤ i+j) (b : i+j ≤ 2) (c : -2 ≤ i-j) (d : i-j ≤ 2) :
    paint w (x+i) (y+j) = local5 (off x y) (line w (x-2)) (line w (x-1))
      (line w x) (line w (x+1)) (line w (x+2)) i j := by
  unfold paint local5 off
  congr 1
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · split <;> try (congr 1; omega)
    split <;> try (congr 1; omega)
    split <;> try (congr 1; omega)
    split <;> congr 1 <;> omega

private theorem matched (t : Nat) (w : Row) (h : Alt t w) (x : Int) :
    ((line w (x-2) = line w (x-1) ∧ line w x = line w (x+1)) ∨
     (line w (x-1) = line w x ∧ line w (x+1) = line w (x+2))) ∧
    (line w (x-1) ^^ line w (x+1)) = line (rule90 w) x := by
  unfold line rule90
  rw [show x-1-1=x-2 by omega, show x+1-1=x by omega,
      show x+2-1=x+1 by omega, show x-1+1=x by omega]
  by_cases hx : (x+t)%2 = 0
  · rw [h (x-1) (by omega),h (x+1) (by omega),h (x-2-1) (by omega)]
    simp
  · rw [h x hx,h (x-2) (by omega),h (x+2) (by omega)]
    simp

theorem advance (n : Nat) (hn : n ∈ [453,461]) (t : Nat) (w : Row) (h : Alt t w) :
    iter (Rule.ofNat n).ca.step 2 (paint w) = paint (rule90 w) := by
  funext x y
  rw [patch_eq n _ _ x y (view w x y)]
  have m := matched t w h x
  have a := trial n hn ⟨(off x y+3).toNat,by unfold off; omega⟩ _ _ _ _ _ m.1
  simp only [show ((off x y+3).toNat : Int)-3 = off x y by unfold off; omega,m.2] at a
  rw [a, paint]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold off
  omega

theorem alternate (t : Nat) (w : Row) (h : Alt t w) : Alt (t+1) (rule90 w) := by
  intro i hi
  unfold rule90
  rw [h (i-1) (by omega),h (i+1) (by omega)]
  rfl

theorem parity (w : Row) (h : Alt 0 w) (t : Nat) : Alt t (iter rule90 t w) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [iter_add]
    exact alternate t _ ih

theorem orbit (n : Nat) (hn : n ∈ [453,461]) (w : Row) (h : Alt 0 w) (t : Nat) :
    iter (Rule.ofNat n).ca.step (2*t) (paint w) = paint (iter rule90 t w) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,iter_add,ih,advance n hn t _ (parity w h t),iter_add rule90]
    rfl

theorem read (n : Nat) (hn : n ∈ [453,461]) (w : Row) (h : Alt 0 w)
    (t : Nat) (i : Int) (hi : (i+t)%2 = 0) :
    iter (Rule.ofNat n).ca.step (2*t) (paint w) i i = iter rule90 t w i := by
  rw [orbit n hn w h t,paint,line,parity w h t (i-1) (by omega)]
  simp

theorem finite_seed (w : Row) (r : Int) (h : ∀ i, i < -r ∨ r < i → w i = false)
    (x y : Int) (far : x < -r ∨ r+1 < x ∨ x ≠ y) : paint w x y = false := by
  unfold paint line
  by_cases eq : x = y
  · rw [h x (by omega),h (x-1) (by omega), Bool.or_false,Bool.and_false]
  · rw [decide_eq_false eq,Bool.false_and]

#print axioms orbit
#print axioms read
end CA.Diagonal.Pair
