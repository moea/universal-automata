import LogspaceRegisters

/-!
Closure of bounded-register printing under the word operations needed by
the loader. The source is read-only. A request for a bit of an intermediate
word is implemented by a call, without storing that word.
-/
namespace Detector.Loader

private theorem digit_out {xs : List Bool} {i : Nat} (hi : xs.length ≤ i) :
    digit xs i = false := by simp [digit,List.getElem?_eq_none hi]

private theorem to_bit (b : Bool) : (b.toNat == 1) = b := by cases b <;> rfl

private theorem zero_eval (w : List Bool) (B u v : Nat) :
    (Expr.lit 0).eval w B u v = 0 := by simp [Expr.eval]

namespace Writer

structure Makes (p : Writer) (w : List Bool) (B : Nat) (xs : List Bool) : Prop where
  length : p.length.eval w B 0 0 = xs.length
  bit : ∀ i, i < xs.length → p.bit.eval w B i 0 = (digit xs i).toNat

variable {p : Writer} {w xs : List Bool} {B : Nat}

theorem Makes.output (h : p.Makes w B xs) : p.output w B = xs := by
  apply List.ext_getElem
  · simp [Writer.output,h.length]
  · intro i hi hx
    simp only [Writer.output,List.getElem_ofFn,h.bit i hx,to_bit]
    simp [digit,hx]

theorem Makes.bound (h : p.Makes w B xs) (hB : 1 ≤ B) : xs.length ≤ B :=
  h.length ▸ p.length.bounded w hB (Nat.zero_le _) (Nat.zero_le _)

/-- Read the length in any calling context. -/
def len (p : Writer) : Expr := .call (.lit 0) p.length

/-- Zero-extend the word. -/
def peek (p : Writer) (i : Expr) : Expr := .ifLt i p.len (.call i p.bit) (.lit 0)

theorem Makes.len (h : p.Makes w B xs) (u v : Nat) :
    p.len.eval w B u v = xs.length := by
  simp only [Writer.len,Expr.eval,Nat.min_zero,h.length]

theorem Makes.peek (h : p.Makes w B xs) (i : Expr) (u v : Nat) :
    (p.peek i).eval w B u v = (digit xs (i.eval w B u v)).toNat := by
  simp only [Writer.peek,Expr.eval,h.len,Nat.min_zero]
  split
  · exact h.bit _ ‹_›
  · rw [digit_out (by omega)]; rfl

end Writer

/-- A writer which computes all in-range output bits as the numerals 0 and 1. -/
def Generates (f : List Bool → List Bool) : Prop :=
  ∃ (p : Writer) (c : Nat), ∀ (w : List Bool) (B : Nat), c * (w.length+1) ≤ B →
    1 ≤ B → p.Makes w B (f w)

namespace Generates
variable {f g : List Bool → List Bool}

theorem printable (h : Generates f) : Printable f := by
  obtain ⟨p,c,h⟩ := h
  exact ⟨p,c,fun w B hc hB => (h w B hc hB).output⟩

theorem input : Generates (fun w => w) := by
  refine ⟨⟨.size,.read .x⟩,1,fun w B hc _ => ⟨?_,fun _ _ => rfl⟩⟩
  exact Nat.min_eq_right (by omega)

private theorem const_le {c n B : Nat} (h : c * (n+1) ≤ B) : c ≤ B := by
  rw [Nat.mul_succ] at h
  omega

theorem fixed (t : List Bool) : Generates (fun _ => t) := by
  refine ⟨⟨.lit t.length,.table t .x⟩,t.length,fun w B hc _ => ⟨?_,fun _ _ => rfl⟩⟩
  exact Nat.min_eq_right (const_le hc)

private theorem join_bound {a b n B : Nat} (h : (a+b)*n ≤ B) : a*n ≤ B ∧ b*n ≤ B := by
  rw [Nat.add_mul] at h
  omega

private theorem sized (hf : Generates f) :
    ∃ (p : Writer) (c : Nat), (∀ (w : List Bool) (B : Nat), c * (w.length+1) ≤ B →
      1 ≤ B → p.Makes w B (f w)) ∧ (∀ w, (f w).length ≤ c*(w.length+1)) := by
  obtain ⟨p,c,hp⟩ := hf
  refine ⟨p,c+1,fun w B hc hB => hp w B (join_bound hc).1 hB,fun w => ?_⟩
  have h : 1 ≤ (c+1)*(w.length+1) := by rw [Nat.succ_mul]; omega
  exact (hp w _ (by rw [Nat.succ_mul]; omega) h).bound h

theorem append (hf : Generates f) (hg : Generates g) :
    Generates (fun w => f w ++ g w) := by
  obtain ⟨p,c,hp,sp⟩ := hf.sized
  obtain ⟨q,d,hq,sq⟩ := hg.sized
  refine ⟨⟨.add p.len q.len,.ifLt .x p.len (p.peek .x) (q.peek (.sub .x p.len))⟩,
    c+d,fun w B hc hB => ?_⟩
  obtain ⟨hu,hv⟩ := join_bound hc
  have P := hp w B hu hB
  have Q := hq w B hv hB
  constructor
  · simp only [Expr.eval,P.len,Q.len,List.length_append]
    rw [Nat.add_mul] at hc
    exact Nat.min_eq_right (by have := sp w; have := sq w; omega)
  · intro i hi
    simp only [Expr.eval,P.len,P.peek,Q.peek,digit,List.getElem?_append]
    split <;> rfl

theorem reverse (hf : Generates f) : Generates (fun w => (f w).reverse) := by
  obtain ⟨p,c,hp⟩ := hf
  refine ⟨⟨p.len,p.peek (.sub (.sub p.len (.lit 1)) .x)⟩,c,fun w B hc hB => ?_⟩
  have P := hp w B hc hB
  constructor
  · rw [P.len,List.length_reverse]
  · intro i hi
    rw [List.length_reverse] at hi
    simp only [P.peek,Expr.eval,P.len,Nat.min_eq_right hB,digit,List.getElem?_reverse hi]

theorem tail (hf : Generates f) : Generates (fun w => (f w).tail) := by
  obtain ⟨p,c,hp⟩ := hf
  refine ⟨⟨.sub p.len (.lit 1),p.peek (.add .x (.lit 1))⟩,c,fun w B hc hB => ?_⟩
  have P := hp w B hc hB
  constructor
  · simp only [Expr.eval,P.len,Nat.min_eq_right hB,List.length_tail]
  · intro i hi
    rw [List.length_tail] at hi
    have h : i+1 ≤ B := by have := P.bound hB; omega
    simp only [P.peek,Expr.eval,Nat.min_eq_right hB,Nat.min_eq_right h,digit,List.getElem?_tail]

private def select (b yes no : Expr) : Expr := .ifLt (.lit 0) b yes no

private theorem select_eval {a : Expr} {w : List Bool} {B u v : Nat} {b : Bool}
    (ha : a.eval w B u v = b.toNat) (yes no : Expr) :
    (select a yes no).eval w B u v = (if b then yes.eval w B u v else no.eval w B u v) := by
  rw [select,Expr.eval,zero_eval,ha]
  cases b <;> rfl

/-- Choose one of two hard-wired blocks by the first bit (zero on empty input). -/
theorem choose (hf : Generates f) (t : Bool → List Bool) :
    Generates (fun w => t (digit (f w) 0)) := by
  obtain ⟨p,c,hp⟩ := hf
  let d := (t true).length + (t false).length
  let a := p.peek (.lit 0)
  refine ⟨⟨select a (.lit (t true).length) (.lit (t false).length),
    select a (.table (t true) .x) (.table (t false) .x)⟩,c+d,fun w B hc hB => ?_⟩
  obtain ⟨hl,hd⟩ := join_bound hc
  have P := hp w B hl hB
  have ha (u : Nat) : a.eval w B u 0 = (digit (f w) 0).toNat := by
    simp only [a,P.peek,zero_eval]
  constructor
  · have := const_le hd
    unfold d at this
    rw [select_eval (ha 0)]
    dsimp only
    cases digit (f w) 0 <;> simp only [Bool.false_eq_true,if_false,if_true,Expr.eval] <;>
      apply Nat.min_eq_right <;> omega
  · intro i _
    rw [select_eval (ha i)]
    dsimp only
    cases digit (f w) 0 <;> rfl

private theorem sum_correct (B : Nat) (f S : Nat → Nat) (n : Nat)
    (zero : S 0 = 0) (next : ∀ i, i < n → S (i+1) = S i + f i) (safe : S n ≤ B) :
    sumLoop B f n 0 = S n := by
  suffices ∀ a, a ≤ B → sumLoop B f n a = min B (a + S n) by
    simpa only [Nat.zero_add,Nat.min_eq_right safe] using this 0 (Nat.zero_le _)
  clear safe
  induction n with
  | zero =>
    intro a ha
    rw [sumLoop,zero,Nat.add_zero,Nat.min_eq_right ha]
  | succ n ih =>
    intro a ha
    rw [sumLoop,ih (fun i hi => next i (by omega)) _ (Nat.min_le_left _ _),next n (by omega)]
    omega

private theorem append_digit (xs ys : List Bool) (i : Nat) :
    (digit (xs ++ ys) i).toNat = (digit xs i).toNat +
      (if i < xs.length then 0 else (digit ys (i-xs.length)).toNat) := by
  by_cases h : i < xs.length
  · simp [digit,List.getElem?_append_left h,h]
  · rw [digit_out (Nat.le_of_not_lt h)]
    simp [digit,List.getElem?_append_right (Nat.le_of_not_lt h),h]

private def weight (t : Bool → List Bool) := (t true).length + (t false).length

private theorem expanded_bound (xs : List Bool) (t : Bool → List Bool) :
    (xs.flatMap t).length ≤ weight t * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have : (t x).length ≤ weight t := by unfold weight; cases x <;> omega
    omega

/-- Total length of the blocks strictly before the given position. -/
private def offset (p : Writer) (t : Bool → List Bool) (n : Expr) : Expr :=
  .sum n (select (p.peek .x) (.lit (t true).length) (.lit (t false).length))

private theorem take_step (xs : List Bool) (t : Bool → List Bool) (j : Nat) (hj : j < xs.length) :
    (xs.take (j+1)).flatMap t = (xs.take j).flatMap t ++ t (digit xs j) := by
  rw [List.take_succ_eq_append_getElem hj,List.flatMap_append]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,digit,
    List.getElem?_eq_getElem hj,Option.getD_some]

private theorem offset_spec {p : Writer} {w xs : List Bool} {B : Nat} (h : p.Makes w B xs)
    (t : Bool → List Bool) (hd : weight t ≤ B) (hs : weight t * xs.length ≤ B)
    (u v : Nat) (n : Expr) (hn : n.eval w B u v ≤ xs.length) :
    (offset p t n).eval w B u v = ((xs.take (n.eval w B u v)).flatMap t).length := by
  rw [offset,Expr.eval]
  apply sum_correct B _ (fun j => ((xs.take j).flatMap t).length) _
  · rfl
  · intro j hj
    have h' : j < xs.length := Nat.lt_of_lt_of_le hj hn
    rw [take_step xs t j h',List.length_append,select_eval (h.peek .x j u),Expr.eval]
    unfold weight at hd
    cases digit xs j <;> simp only [Bool.false_eq_true,if_false,if_true,Expr.eval,
      Nat.min_eq_right (show (t false).length ≤ B by omega),
      Nat.min_eq_right (show (t true).length ≤ B by omega)]
  · apply Nat.le_trans (expanded_bound _ t)
    rw [List.length_take,Nat.min_eq_left hn]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hn) hs

/-- To request bit y, consider every source position x. A position
contributes zero until its block starts, and again after its block ends. -/
private def contribution (p : Writer) (t : Bool → List Bool) : Expr :=
  let start := offset p t .x
  let i : Expr := .sub .y start
  .ifLt .y start (.lit 0)
    (select (p.peek .x) (.table (t true) i) (.table (t false) i))

private theorem block_correct {p : Writer} {w xs : List Bool} {B : Nat} (h : p.Makes w B xs)
    (t : Bool → List Bool) (hd : weight t ≤ B) (hs : weight t * xs.length ≤ B)
    (hB : 1 ≤ B) (i : Nat) :
    (Expr.sum p.len (contribution p t)).eval w B i 0 = (digit (xs.flatMap t) i).toNat := by
  rw [Expr.eval,h.len]
  have step (j : Nat) (hj : j < xs.length) :
      (digit ((xs.take (j+1)).flatMap t) i).toNat =
        (digit ((xs.take j).flatMap t) i).toNat + (contribution p t).eval w B j i := by
    rw [take_step xs t j hj,append_digit]
    have start := offset_spec h t hd hs j i .x (Nat.le_of_lt hj)
    simp only [contribution,Expr.eval,select_eval (h.peek .x j i),start]
    split
    · rw [Nat.min_zero]
    · cases digit xs j <;> rfl
  have bound := Nat.le_trans (bit_bounded (digit ((xs.take xs.length).flatMap t) i)) hB
  simpa only [List.take_length] using sum_correct B _
    (fun j => (digit ((xs.take j).flatMap t) i).toNat) xs.length rfl step bound

/-- Arbitrary two-block substitution, allowing unequal and even empty blocks. -/
theorem expand (hf : Generates f) (t : Bool → List Bool) :
    Generates (fun w => (f w).flatMap t) := by
  obtain ⟨p,c,hp,sp⟩ := hf.sized
  refine ⟨⟨offset p t p.len,.sum p.len (contribution p t)⟩,
    c + weight t + weight t * c,fun w B hc hB => ?_⟩
  obtain ⟨hl,hs⟩ := join_bound hc
  obtain ⟨hp',hd⟩ := join_bound hl
  have P := hp w B hp' hB
  have hd' := const_le hd
  rw [Nat.mul_assoc] at hs
  have bound := Nat.le_trans (Nat.mul_le_mul_left (weight t) (sp w)) hs
  constructor
  · rw [offset_spec P t hd' bound 0 0 _ (Nat.le_of_eq (P.len _ _)),P.len,List.take_length]
  · intro i _
    exact block_correct P t hd' bound hB i

private theorem segment_length (g : Nat → Bool) (n : Nat) :
    (segment g 0 n).length = n := by
  induction n <;> simp [segment, *]

private theorem segment_digit (g : Nat → Bool) (n i : Nat) (hi : i < n) :
    digit (segment g 0 n) i = g (n-1-i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [segment,Nat.zero_add]
    cases i with
    | zero => rfl
    | succ i =>
      change digit (segment g 0 n) i = _
      rw [ih i (by omega)]
      congr 1
      omega

/-- x is the Pascal index. Inside the loop x is the digit index and
y holds the Pascal index for the submask test. -/
private def parityAt (p : Writer) : Expr :=
  .parity (.add .x (.lit 1))
    (.ifLt (.band .x .y) .x (.lit 0) (p.peek .x))

private theorem parity_spec {p : Writer} {w xs : List Bool} {B : Nat} (h : p.Makes w B xs)
    (hB : 1 ≤ B) (k : Nat) (hk : k < B) :
    (parityAt p).eval w B k 0 = (pascal (digit xs) k).toNat := by
  have eq (j : Nat) :
      ((Expr.ifLt (.band .x .y) .x (.lit 0) (p.peek .x)).eval w B j k == 1) =
        (if j &&& k == j then digit xs j else false) := by
    simp only [Expr.eval,Nat.min_zero,h.peek,beq_iff_eq]
    have low : j &&& k ≤ j := Nat.and_le_left
    by_cases e : j &&& k = j
    · rw [if_neg (by omega),if_pos e,to_bit]
    · rw [if_pos (by omega),if_neg e]
      rfl
  rw [parityAt,Expr.eval,pascal_short]
  simp only [eq]
  simp only [Expr.eval,Nat.min_eq_right hB,Nat.min_eq_right hk]

/-- Produce either one of the two descending parity streams. -/
theorem stream (hf : Generates f) (inv : Bool) :
    Generates (fun w => segment (fun j => if inv then !(pascal (digit (f w)) j)
      else pascal (digit (f w)) j) 0 (roundUp (f w).length)) := by
  obtain ⟨p,c,hp,sp⟩ := hf.sized
  let len := Expr.round p.len
  let a := Expr.call (.sub (.sub len (.lit 1)) .x) (parityAt p)
  refine ⟨⟨len,if inv then .sub (.lit 1) a else a⟩,c+c+1,fun w B hc hB => ?_⟩
  have P := hp w B (join_bound (join_bound hc).1).1 hB
  have bound : roundUp (f w).length ≤ B := by
    rw [Nat.add_mul,Nat.add_mul] at hc
    have := sp w
    have := roundUp_le (f w).length
    omega
  have hlen (i : Nat) : len.eval w B i 0 = roundUp (f w).length := by
    simp only [len,Expr.eval,P.len,Nat.min_eq_right bound]
  constructor
  · rw [segment_length,hlen]
  · intro i hi
    rw [segment_length] at hi
    rw [segment_digit _ _ i hi]
    have he : a.eval w B i 0 =
        (pascal (digit (f w)) (roundUp (f w).length-1-i)).toNat := by
      unfold a
      simp only [Expr.eval,hlen,Nat.min_eq_right hB]
      exact parity_spec P hB _ (by omega)
    cases inv
    · exact he
    · change (Expr.sub (.lit 1) a).eval w B i 0 = _
      rw [Expr.eval,he,Expr.eval,Nat.min_eq_right hB]
      cases pascal (digit (f w)) (roundUp (f w).length-1-i) <;> rfl

end Generates

#print axioms Generates.expand
#print axioms Generates.stream
end Detector.Loader
