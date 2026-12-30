import LogspaceWriters

/-! Indexed queries on generated words. A query may use a register limit
linear in the input length plus its index. Tabulation over a generated
length turns this into the ordinary linear bound in the input alone. -/
namespace Detector.Loader

/-- Compute a natural number at an arbitrary index. The index need not
be within the input word. -/
def Access (a : List Bool → Nat → Nat) : Prop :=
  ∃ (p : Expr) (c : Nat), ∀ (w : List Bool) (i B : Nat), c * (w.length+i+1) ≤ B →
    1 ≤ B → p.eval w B i 0 = a w i

def TestBit (f : List Bool → Nat → Bool) : Prop :=
  Access (fun w i => (f w i).toNat)

/-- Two nonnegative parts represent an integer without a sign convention
at zero. -/
structure Signed (z : List Bool → Nat → Int) : Prop where
  toNat : Access (fun w i => (z w i).toNat)
  negative : Access (fun w i => (-(z w i)).toNat)

private theorem splitBudget {a b n B : Nat} (h : (a+b)*n ≤ B) :
    a*n ≤ B ∧ b*n ≤ B := by
  rw [Nat.add_mul] at h
  omega

private theorem growBudget {a n B : Nat} (h : a*(n+1) ≤ B) : a ≤ B := by
  rw [Nat.mul_succ] at h
  omega

namespace Access
variable {a b u v : List Bool → Nat → Nat}

theorem congr (ha : Access a) (e : ∀ w i, a w i = b w i) : Access b :=
  funext (fun w => funext (e w)) ▸ ha

private theorem sized (ha : Access a) :
    ∃ (p : Expr) (c : Nat), (∀ (w : List Bool) (i B : Nat), c * (w.length+i+1) ≤ B →
      1 ≤ B → p.eval w B i 0 = a w i) ∧ (∀ w i, a w i ≤ c * (w.length+i+1)) := by
  obtain ⟨p,c,h⟩ := ha
  refine ⟨p,c+1,fun w i B fit => h w i B (splitBudget fit).1,fun w i => ?_⟩
  generalize he : (c+1)*(w.length+i+1) = B
  rw [Nat.succ_mul] at he
  rw [← h w i B (by omega) (by omega)]
  exact p.bounded w (by omega) (by omega) (by omega)

theorem linear (ha : Access a) : ∃ c : Nat, ∀ w i, a w i ≤ c * (w.length+i+1) := by
  obtain ⟨_,c,_,h⟩ := ha.sized
  exact ⟨c,h⟩

theorem index : Access (fun _ i => i) :=
  ⟨.x, 1, fun _ _ _ _ _ => rfl⟩

theorem inputLen : Access (fun w _ => w.length) := by
  refine ⟨.size,1,fun w i B h _ => ?_⟩
  exact Nat.min_eq_right (by omega)

theorem const (n : Nat) : Access (fun _ _ => n) :=
  ⟨.lit n,n,fun _ _ _ h _ => Nat.min_eq_right (growBudget h)⟩

theorem add (ha : Access a) (hb : Access b) : Access (fun w i => a w i + b w i) := by
  obtain ⟨p,c,hp,sp⟩ := ha.sized
  obtain ⟨q,d,hq,sq⟩ := hb.sized
  refine ⟨.add p q,c+d,fun w i B h hB => ?_⟩
  rw [Expr.eval,hp w i B (splitBudget h).1 hB,hq w i B (splitBudget h).2 hB]
  rw [Nat.add_mul] at h
  exact Nat.min_eq_right (Nat.le_trans (Nat.add_le_add (sp w i) (sq w i)) h)

theorem sub (ha : Access a) (hb : Access b) : Access (fun w i => a w i - b w i) := by
  obtain ⟨p,c,hp⟩ := ha
  obtain ⟨q,d,hq⟩ := hb
  refine ⟨.sub p q,c+d,fun w i B h hB => ?_⟩
  rw [Expr.eval,hp w i B (splitBudget h).1 hB,hq w i B (splitBudget h).2 hB]

theorem ifLt (ha : Access a) (hb : Access b) (hu : Access u) (hv : Access v) :
    Access (fun w i => if a w i < b w i then u w i else v w i) := by
  obtain ⟨p,c,hp⟩ := ha
  obtain ⟨q,d,hq⟩ := hb
  obtain ⟨yes,e,hy⟩ := hu
  obtain ⟨n,f,hn⟩ := hv
  refine ⟨.ifLt p q yes n,(c+d)+(e+f),fun w i B h hB => ?_⟩
  obtain ⟨h₁,h₂⟩ := splitBudget h
  rw [Expr.eval,hp w i B (splitBudget h₁).1 hB,hq w i B (splitBudget h₁).2 hB,
    hy w i B (splitBudget h₂).1 hB,hn w i B (splitBudget h₂).2 hB]

theorem lt (ha : Access a) (hb : Access b) :
    TestBit (fun w i => decide (a w i < b w i)) := by
  apply (ha.ifLt hb (const 1) (const 0)).congr
  intro w i
  split <;> simp [*]

theorem equal (ha : Access a) (hb : Access b) :
    TestBit (fun w i => decide (a w i = b w i)) := by
  apply (ha.ifLt hb (const 0) (hb.ifLt ha (const 0) (const 1))).congr
  intro w i
  by_cases h : a w i = b w i
  · simp [h]
  simp only [h, decide_false, Bool.toNat_false]
  split
  · rfl
  split <;> omega

/-- Call a query at a computed index. -/
theorem atIndex (ha : Access a) (hb : Access b) :
    Access (fun w i => a w (b w i)) := by
  obtain ⟨p,c,hp⟩ := ha
  obtain ⟨q,d,hq,sq⟩ := hb.sized
  refine ⟨.call q p,d+c*(d+1),fun w i B h hB => ?_⟩
  obtain ⟨h₁,h₂⟩ := splitBudget h
  rw [Expr.eval,hq w i B h₁ hB]
  apply hp _ _ _ _ hB
  rw [Nat.mul_assoc,Nat.succ_mul] at h₂
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by have := sq w i; omega)) h₂

private theorem folded {B n : Nat} {f S : Nat → Nat} (base : S 0 = 0)
    (step : ∀ j, j < n → S j + f j = S (j+1)) (fit : S n ≤ B) :
    sumLoop B f n 0 = S n := by
  suffices ∀ a, a + S n ≤ B → sumLoop B f n a = a + S n by
    simpa using this 0 (by omega)
  induction n with
  | zero => simp [sumLoop,base]
  | succ n ih =>
    intro a ha
    rw [← step n (Nat.lt_succ_self _)] at fit ha ⊢
    rw [sumLoop,Nat.min_eq_right (by omega),
      ih (fun j h => step j (by omega)) (by omega) _ (by omega)]
    omega

/-- A single loop implements even a large fixed scale factor. -/
theorem mul (ha : Access a) (k : Nat) : Access (fun w i => a w i * k) := by
  obtain ⟨p,c,hp,sp⟩ := ha.sized
  refine ⟨.sum (.lit k) (.call .y p), c+k+k*c,fun w i B h hB => ?_⟩
  obtain ⟨h₁,h₂⟩ := splitBudget h
  obtain ⟨hc,hk⟩ := splitBudget h₁
  simp only [Expr.eval,Nat.min_eq_right (growBudget hk),hp w i B hc hB]
  apply folded (S := fun j => a w i * j) rfl
  · exact fun _ _ => (Nat.mul_succ ..).symm
  · rw [Nat.mul_comm]
    rw [Nat.mul_assoc] at h₂
    exact Nat.le_trans (Nat.mul_le_mul_left _ (sp w i)) h₂

/-- Count positive multiples of k through the argument. The nested query
uses only an index at most the argument. -/
theorem div (ha : Access a) (k : Nat) (hk : 0 < k) : Access (fun w i => a w i / k) := by
  suffices q : Access (fun _ i => i / k) from q.atIndex ha
  obtain ⟨p,c,hp⟩ := (index.add (const 1)).mul k
  refine ⟨.sum .x (.ifLt .y (.call .x p) (.lit 0) (.lit 1)), c+1,fun w i B h hB => ?_⟩
  rw [Nat.succ_mul] at h
  rw [Expr.eval,Expr.eval]
  refine (folded (S := fun j => min j (i/k)) (by simp) ?_ (by dsimp; omega)).trans
    (Nat.min_eq_right (Nat.div_le_self _ _))
  · intro j hj
    have low := Nat.mul_le_mul_left c (show w.length+j+1 ≤ w.length+i+1 by omega)
    have ok := hp w j B (by omega) hB
    simp only [Expr.eval,ok,Nat.min_zero,Nat.min_eq_right hB]
    have := Nat.le_div_iff_mul_le (x := j+1) (y := i) hk
    split <;> omega

theorem mod (ha : Access a) (k : Nat) (hk : 0 < k) : Access (fun w i => a w i % k) := by
  apply (ha.sub ((ha.div k hk).mul k)).congr
  exact fun _ _ => Nat.mod_eq_sub_div_mul.symm

end Access

namespace TestBit
variable {f g r : List Bool → Nat → Bool}

theorem congr (hf : TestBit f) (e : ∀ w i, f w i = g w i) : TestBit g :=
  funext (fun w => funext (e w)) ▸ hf

theorem const (b : Bool) : TestBit (fun _ _ => b) := Access.const b.toNat

theorem toNat (hf : TestBit f) : Access (fun w i => (f w i).toNat) := hf

theorem select {a b : List Bool → Nat → Nat} (hf : TestBit f) (ha : Access a) (hb : Access b) :
    Access (fun w i => if f w i then a w i else b w i) := by
  apply ((Access.const 0).ifLt hf.toNat ha hb).congr
  intro w i
  cases f w i <;> rfl

theorem ite (hf : TestBit f) (hg : TestBit g) (hr : TestBit r) :
    TestBit (fun w i => if f w i then g w i else r w i) := by
  apply (hf.select hg.toNat hr.toNat).congr
  intro w i
  dsimp; split <;> rfl

theorem and (hf : TestBit f) (hg : TestBit g) :
    TestBit (fun w i => f w i && g w i) := by
  apply (hf.ite hg (const false)).congr
  intro w i
  cases f w i <;> rfl

theorem or (hf : TestBit f) (hg : TestBit g) :
    TestBit (fun w i => f w i || g w i) := by
  apply (hf.ite (const true) hg).congr
  intro w i
  cases f w i <;> rfl

theorem not (hf : TestBit f) : TestBit (fun w i => !(f w i)) := by
  apply (hf.ite (const false) (const true)).congr
  intro w i
  cases f w i <;> rfl

theorem xor (hf : TestBit f) (hg : TestBit g) :
    TestBit (fun w i => f w i ^^ g w i) := by
  apply (hf.ite hg.not hg).congr
  intro w i
  cases f w i <;> cases g w i <;> rfl

theorem atIndex {a : List Bool → Nat → Nat} (hf : TestBit f) (ha : Access a) :
    TestBit (fun w i => f w (a w i)) := hf.toNat.atIndex ha

/-- Finite disjunction without assumptions about the enumeration. -/
theorem any {α : Type} (xs : List α) {test : α → List Bool → Nat → Bool}
    (ht : ∀ x, TestBit (test x)) :
    TestBit (fun w i => xs.any (fun x => test x w i)) := by
  induction xs with
  | nil => exact const false
  | cons x xs ih => exact (ht x).or ih

end TestBit

theorem Access.int {a : List Bool → Nat → Nat} (ha : Access a) :
    Signed (fun w i => (a w i : Int)) := by
  constructor
  · simpa
  · simpa using Access.const 0

namespace Signed
variable {x y : List Bool → Nat → Int}

theorem congr (hx : Signed x) (e : ∀ w i, x w i = y w i) : Signed y :=
  funext (fun w => funext (e w)) ▸ hx

theorem const (z : Int) : Signed (fun _ _ => z) :=
  ⟨Access.const _,Access.const _⟩

theorem neg (hx : Signed x) : Signed (fun w i => -(x w i)) :=
  ⟨hx.negative,by simpa using hx.toNat⟩

theorem add (hx : Signed x) (hy : Signed y) : Signed (fun w i => x w i + y w i) := by
  have pos := hx.toNat.add hy.toNat
  have neg := hx.negative.add hy.negative
  exact ⟨(pos.sub neg).congr (by intros; omega), (neg.sub pos).congr (by intros; omega)⟩

theorem sub (hx : Signed x) (hy : Signed y) : Signed (fun w i => x w i - y w i) := by
  apply (hx.add hy.neg).congr
  exact fun w i => (Int.sub_eq_add_neg ..).symm

theorem lt (hx : Signed x) (hy : Signed y) :
    TestBit (fun w i => decide (x w i < y w i)) := by
  apply ((Access.const 0).lt (hy.sub hx).toNat).congr
  intro w i
  simp only [decide_eq_decide]
  omega

theorem equal (hx : Signed x) (hy : Signed y) :
    TestBit (fun w i => decide (x w i = y w i)) := by
  apply ((hx.toNat.equal hy.toNat).and (hx.negative.equal hy.negative)).congr
  intro w i
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem mul (hx : Signed x) (k : Int) : Signed (fun w i => x w i * k) := by
  have scaled (c : Nat) : Signed (fun w i => x w i * (c : Int)) := by
    apply ((hx.toNat.mul c).int.sub (hx.negative.mul c).int).congr
    intro w i
    rw [Int.natCast_mul,Int.natCast_mul,← Int.sub_mul]
    congr 1
    omega
  by_cases h : 0 ≤ k
  · simpa only [Int.toNat_of_nonneg h] using scaled k.toNat
  · simpa only [Int.toNat_of_nonneg (show 0 ≤ -k by omega),Int.mul_neg,Int.neg_neg] using
      (scaled (-k).toNat).neg

theorem atIndex {a : List Bool → Nat → Nat} (hx : Signed x) (ha : Access a) :
    Signed (fun w i => x w (a w i)) :=
  ⟨hx.toNat.atIndex ha,hx.negative.atIndex ha⟩

/-- For negative coordinates use floor division, so the block containing
coordinate -1 always has index -1. -/
theorem div (hx : Signed x) (k : Int) (hk : 0 < k) : Signed (fun w i => x w i / k) := by
  have h : 0 < k.toNat := by omega
  have pos := hx.toNat.div k.toNat h
  have neg := (((hx.negative.sub (Access.const 1)).div k.toNat h).add (Access.const 1))
  have quot (n : Nat) : (n : Int) / k = ↑(n/k.toNat) := by
    rw [Int.natCast_ediv,Int.toNat_of_nonneg (by omega)]
  have value : Signed (fun w i =>
      if decide (x w i < 0) then -((((-x w i).toNat-1)/k.toNat+1 : Nat) : Int)
      else ((x w i).toNat/k.toNat : Nat)) := by
    have pick := hx.lt (const 0)
    constructor
    · apply (pick.select neg.int.neg.toNat pos.int.toNat).congr
      intro w i
      split <;> rfl
    · apply (pick.select neg.int.neg.negative pos.int.negative).congr
      intro w i
      split <;> rfl
  apply value.congr
  intro w i
  cases x w i with
  | ofNat n =>
    rw [Int.ofNat_eq_coe,quot]
    simp only [show ¬ (n : Int) < 0 by omega, decide_false, Bool.false_eq_true,
      if_false, Int.toNat_natCast]
  | negSucc n =>
    rw [Int.negSucc_ediv n hk]
    change _ = -((n : Int) / k + 1)
    rw [quot]
    simp only [show Int.negSucc n < 0 by omega, decide_true, if_true,
      show (-Int.negSucc n).toNat-1 = n by omega, Int.natCast_add, Int.natCast_one]

theorem mod (hx : Signed x) (k : Int) (hk : 0 < k) : Signed (fun w i => x w i % k) := by
  apply (hx.sub ((hx.div k hk).mul k)).congr
  intro w i
  rw [Int.emod_def,Int.mul_comm]

end Signed

namespace Generates
variable {f g : List Bool → List Bool}

theorem length (hf : Generates f) : Access (fun w _ => (f w).length) := by
  obtain ⟨p,c,hp⟩ := hf
  refine ⟨p.len,c,fun w i B h hb => ?_⟩
  have fit : c*(w.length+1) ≤ B :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) h
  exact (hp w B fit hb).len _ _

/-- Random access to any generated word, with zero outside its range. -/
theorem peek {a : List Bool → Nat → Nat} (hf : Generates f) (ha : Access a) :
    TestBit (fun w i => digit (f w) (a w i)) := by
  obtain ⟨p,c,hp⟩ := hf
  obtain ⟨q,d,hq⟩ := ha
  refine ⟨p.peek q,c+d,fun w i B h hb => ?_⟩
  have fit : c*(w.length+1) ≤ B :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (splitBudget h).1
  rw [(hp w B fit hb).peek,hq w i B (splitBudget h).2 hb]

/-- The length expression is evaluated at index zero. A caller may
tabulate a query at all smaller indices in increasing order. -/
theorem tabulate (n : List Bool → Nat) (g : List Bool → Nat → Bool)
    (hn : Access (fun w _ => n w)) (hg : TestBit g) :
    Generates (fun w => List.ofFn (fun i : Fin (n w) => g w i)) := by
  obtain ⟨p,c,hp,sp⟩ := hn.sized
  obtain ⟨q,d,hq⟩ := hg
  refine ⟨⟨p,q⟩,c+d*(c+1),fun w B h hb => ?_⟩
  obtain ⟨hc,hd⟩ := splitBudget h
  constructor
  · rw [List.length_ofFn]
    exact hp w 0 B hc hb
  · intro i hi
    rw [List.length_ofFn] at hi
    have fit : d*(w.length+i+1) ≤ B := by
      rw [Nat.mul_assoc,Nat.succ_mul] at hd
      have := sp w 0
      rw [Nat.add_zero] at this
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hd
    simp only [digit,List.getElem?_ofFn,dif_pos hi,Option.getD_some]
    exact hq w i B fit hb

end Generates

/-! Substituting a writer for the source tape preserves every evaluation
of the outer program, including those under nested folds. -/
namespace Writer

private def supply (p : Writer) : Expr → Expr
  | .x => .x
  | .y => .y
  | .size => p.len
  | .lit n => .lit n
  | .read i => p.peek (supply p i)
  | .table t i => .table t (supply p i)
  | .round n => .round (supply p n)
  | .add a b => .add (supply p a) (supply p b)
  | .sub a b => .sub (supply p a) (supply p b)
  | .band a b => .band (supply p a) (supply p b)
  | .ifLt a b c d => .ifLt (supply p a) (supply p b) (supply p c) (supply p d)
  | .call a b => .call (supply p a) (supply p b)
  | .sum n body => .sum (supply p n) (supply p body)
  | .parity n body => .parity (supply p n) (supply p body)

private theorem supply_eval {p : Writer} {w xs : List Bool} {B : Nat}
    (hp : p.Makes w B xs) (hb : 1 ≤ B) (a : Expr) (u v : Nat) :
    (supply p a).eval w B u v = a.eval xs B u v := by
  induction a generalizing u v <;>
    simp only [supply,Expr.eval,hp.len,hp.peek,Nat.min_eq_right (hp.bound hb), *]

end Writer

/-- Query the intermediate bits on demand. Only the register limit
changes, by a constant factor independent of the input. -/
theorem Generates.comp {f g : List Bool → List Bool} (hf : Generates f) (hg : Generates g) :
    Generates (fun w => f (g w)) := by
  obtain ⟨p,c,hp⟩ := hf
  obtain ⟨q,d,hq⟩ := hg
  refine ⟨⟨Writer.supply q p.length,Writer.supply q p.bit⟩, d+c*(d+2),
    fun w B h hb => ?_⟩
  obtain ⟨hd,hc⟩ := splitBudget h
  have inner := hq w B hd hb
  have fit : c*((g w).length+1) ≤ B := by
    have short := (hq w (d*(w.length+1)+1) (by omega) (by omega)).bound (by omega)
    rw [Nat.mul_assoc,Nat.add_mul] at hc
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hc
  have outer := hp (g w) B fit hb
  constructor
  · exact (Writer.supply_eval inner hb _ _ _).trans outer.length
  · intro i hi
    exact (Writer.supply_eval inner hb _ _ _).trans (outer.bit _ hi)

#print axioms Generates.tabulate
#print axioms Generates.comp
#print axioms Signed.div
#print axioms Signed.mod
#print axioms Generates.peek

end Detector.Loader
