import Terminal
import InteriorClaims
import Rule54Lean.WriterGrid

/-! Evaluate single collisions on one binary number. The first cell is the
most significant bit. Nine cells of the word are enough to find it in the
two collisions of the terminal with parameter 18. -/
namespace Detector.Terminal
open Rule54 Rule54Lean Manifest
open Rule54Lean.Track (solo)
open Interior (Codes)

def code : Nat → Word → Nat
  | a, [] => a
  | a, x::w => code (Nat.add (Nat.mul a 16) x.toNat) w

private theorem code_acc (a : Nat) (w : Word) : code a w = a*16^w.length + code 0 w := by
  induction w generalizing a with
  | nil => simp [code]
  | cons x w ih =>
    change code (a*16+x.toNat) w = _ + code (0*16+x.toNat) w
    rw [ih,ih (0*16+x.toNat),List.length_cons,Nat.pow_succ',Nat.add_mul,Nat.zero_mul,Nat.zero_add,
      Nat.mul_assoc,Nat.add_assoc]

private theorem code_cons (x : Nibble) (w : Word) : code 0 (x::w) = 2^(4*w.length)*x.toNat + code 0 w := by
  change code (0*16+x.toNat) w = _
  rw [code_acc,Nat.zero_mul,Nat.zero_add,Nat.pow_mul,Nat.mul_comm]

private theorem code_lt (w : Word) : code 0 w < 2^(4*w.length) := by
  induction w with
  | nil => decide
  | cons x w ih =>
    rw [code_cons,List.length_cons,Nat.mul_add,Nat.pow_add]
    have := Nat.mul_le_mul_left (2^(4*w.length)) (Nat.succ_le_of_lt x.isLt)
    rw [Nat.mul_succ] at this
    omega

/-- The number codes the cells of the word on its digits. -/
theorem codes (w : Word) (a : Int) :
    Codes (code 0 w) (4*w.length) (ungroup (solo a w)) (4*a) := by
  intro j hj
  have hs : ungroup (solo a w) (4*a+((4*w.length : Nat):Int)-1-j) =
      (w[w.length-1-j/4]?.getD 13).getLsbD (j%4) := by
    unfold ungroup
    rw [solo,Signals.single,Signals.value,if_neg (by omega)]
    congr 1
    · congr 2; omega
    · omega
  rw [hs]
  clear hs
  induction w with
  | nil => simp at hj
  | cons x w ih =>
    rw [code_cons,Nat.testBit_two_pow_mul_add _ (code_lt w)]
    split
    · rename_i h
      rw [ih h,show (x::w).length-1-j/4 = (w.length-1-j/4)+1 by rw [List.length_cons]; omega,
        List.getElem?_cons_succ]
    · rename_i h
      rw [List.length_cons] at hj
      rw [show (x::w).length-1-j/4 = 0 by rw [List.length_cons]; omega,List.getElem?_cons_zero]
      change _ = x.toNat.testBit _
      congr 1; omega

def nine : List (Nat × Bool) :=
  [(0,true),(4,false),(5,true),(233,false),(229,true),(156,false),(284,false),(134,true),(2,false)]

/-- Positions, as bits, at which all listed cells have their values. -/
def places (n : Nat) : Nat → List (Nat × Bool) → Nat
  | m, [] => m
  | m, e::es => places n (cond e.2 (Nat.land m (Nat.shiftRight n (Nat.sub 284 e.1)))
      (Nat.xor m (Nat.land m (Nat.shiftRight n (Nat.sub 284 e.1))))) es

theorem places_spec {n : Nat} {g : Nat → Bool} (j : Nat) (es : List (Nat × Bool)) (m : Nat)
    (h : ∀ e ∈ es, n.testBit (284-e.1+j) = g e.1) :
    (places n m es).testBit j = (m.testBit j && es.all fun e => g e.1 == e.2) := by
  induction es generalizing m with
  | nil => simp [places]
  | cons e es ih =>
    rw [places,ih _ (fun e he => h e (.tail _ he)),List.all_cons]
    have b : (Nat.land m (Nat.shiftRight n (Nat.sub 284 e.1))).testBit j =
        (m.testBit j && g e.1) := by
      change (m &&& (n >>> (284-e.1))).testBit j = _
      rw [Nat.testBit_and,Nat.testBit_shiftRight,h e (.head _)]
    cases v : e.2 with
    | true =>
      simp only [cond_true]
      rw [b]; cases m.testBit j <;> cases g e.1 <;> simp
    | false =>
      simp only [cond_false]
      have x : (Nat.xor m (Nat.land m (Nat.shiftRight n (Nat.sub 284 e.1)))).testBit j =
          (m.testBit j ^^ (m.testBit j && g e.1)) := by
        rw [← b]; exact Nat.testBit_xor ..
      rw [x]; cases m.testBit j <;> cases g e.1 <;> simp

/-- State after t steps, and the test that no step before it has a place. -/
def state : Nat → Nat → Nat
  | 0, n => n
  | t+1, n => state t (Interior.next n)

def never : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | t+1, n, m => and (Nat.beq (places n m nine) 0) (never t (Interior.next n) (Nat.shiftRight m 2))

private theorem mask (c : Nat) : Nat.shiftRight (2^(c+2)-1) 2 = 2^c-1 := by
  change (2^(c+2)-1) >>> 2 = _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  congr 1; exact propext ⟨fun h => by omega,fun h => by omega⟩

private theorem read {n c : Nat} {r : Row} {lo : Int} (h : Codes n (c+284) r lo) (X : Int)
    (l : lo ≤ X) (u : X+285 ≤ lo+(c+284:Nat)) :
    (places n (2^c-1) nine).testBit ((lo+(c+284:Nat)-285-X).toNat) =
      nine.all fun e => r (X+(e.1:Int)) == e.2 := by
  have small : ∀ e ∈ nine, e.1 ≤ 284 := by decide
  rw [places_spec (g:=fun o => r (X+(o:Int))) _ nine _ (by
    intro e he
    have := small e he
    rw [h _ (by omega)]
    congr 1; omega)]
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true (by omega),Bool.true_and]

private theorem nine_of {r : Row} {X : Int} (h : Begins r X) :
    (nine.all fun e => r (X+(e.1:Int)) == e.2) = true := by
  have good : ∀ e ∈ nine, e.1 < 285 ∧ cellAt e.1 = e.2 := by decide +kernel
  rw [List.all_eq_true]
  intro e he
  rw [h e.1 (good e he).1,(good e he).2]
  exact beq_self_eq_true _

theorem never_sound (t : Nat) : ∀ (c n : Nat) (r : Row) (lo : Int), 2*t ≤ c+1 →
    Codes n (c+284) r lo → never t n (2^c-1) = true →
    ∀ s < t, ∀ X, lo+s ≤ X → X+285 ≤ lo+(c+284:Nat)-s → ¬Begins (steps s r) X := by
  induction t with
  | zero => intro _ _ _ _ _ _ _ s hs; omega
  | succ t ih =>
    intro c n r lo big h ok s hs X l u b
    have both : places n (2^c-1) nine = 0 ∧
        never t (Interior.next n) (Nat.shiftRight (2^c-1) 2) = true := by
      have e := ok
      change (Nat.beq _ 0 && never t _ _) = true at e
      rw [Bool.and_eq_true,Nat.beq_eq] at e
      exact e
    cases s with
    | zero =>
      have e := read h X (by omega) (by omega)
      rw [both.1,nine_of (show Begins r X from b),Nat.zero_testBit] at e
      contradiction
    | succ s =>
      obtain ⟨d,rfl⟩ : ∃ d, c = d+2 := ⟨c-2,by omega⟩
      refine ih d _ (step r) (lo+1) (by omega)
        (Interior.Codes.next (by rwa [show d+284+2 = d+2+284 by omega]))
        (by rw [← mask]; exact both.2) s (by omega) X (by omega) (by omega) ?_
      have e : steps (s+1) r = steps s (step r) := by rw [Nat.add_comm,steps_add]; rfl
      rwa [← e]

theorem state_codes (t : Nat) : ∀ (len n : Nat) (r : Row) (lo : Int),
    Codes n (len+2*t) r lo → Codes (state t n) len (steps t r) (lo+t) := by
  induction t with
  | zero => intro len n r lo h; simpa [state,steps] using h
  | succ t ih =>
    intro len n r lo h
    have e : steps (t+1) r = steps t (step r) := by rw [Nat.add_comm,steps_add]; rfl
    rw [e,show lo+((t+1:Nat):Int) = lo+1+t by omega]
    exact ih len _ _ _ (Interior.Codes.next (by rwa [show len+2*t+2 = len+2*(t+1) by omega]))

/-- A step with exactly one place. -/
theorem unique_place {n c b : Nat} {r : Row} {lo : Int} (h : Codes n (c+284) r lo)
    (ok : places n (2^c-1) nine = 2^b) (X : Int) (l : lo ≤ X) (u : X+285 ≤ lo+(c+284:Nat))
    (w : Begins r X) : X = lo+(c+284:Nat)-285-b := by
  have e := read h X l u
  rw [ok,nine_of w,Nat.testBit_two_pow,decide_eq_true_eq] at e
  omega

end Detector.Terminal
