import InstanceBinary
import PlanarPacket
import TuringLogspace

/-! A logspace writer for Appendix D. We implement Elias gamma coding
of a variable length using the existing bounded-register language, hence
also the repository's one-work-tape transducer. -/
namespace Detector.Loader
open CA.Weak.InstanceBinary

namespace Gamma

/-- Count powers of two via two consecutive integer logarithms. -/
private theorem increment (j : Nat) :
    j.log2 + (if j+1 < roundUp (j+1) then 0 else 1) =
      (j+1).log2 + (if j = 0 then 1 else 0) := by
  by_cases hj : j = 0
  · subst j; simp [roundUp,Nat.log2]
  let p := 2^(j.log2+1)
  have lt : j < p := (Nat.log2_lt hj).mp (Nat.lt_succ_self _)
  have lo : j.log2 ≤ (j+1).log2 :=
    (Nat.le_log2 (Nat.succ_ne_zero _)).mpr (Nat.le_succ_of_le (Nat.log2_self_le hj))
  rw [if_neg hj,show roundUp (j+1) = p by simp [roundUp,hj,p]]
  split
  · have : (j+1).log2 < j.log2+1 := (Nat.log2_lt (Nat.succ_ne_zero j)).mpr ‹j+1 < p›
    omega
  · rw [show j+1 = p by omega]
    simp [p,Nat.log2_two_pow]

private def one : Expr := .lit 1
private def next : Expr := .add .x one

/-- Branch at successive powers of two. The loop variable starts at zero. -/
private def onPower (body : Expr) : Expr := .ifLt next (.round next) (.lit 0) body

private theorem onPower_eval {B j : Nat} (w : Bits) (v : Nat) (body : Expr)
    (bound : 2*(j+1)+1 ≤ B) :
    (onPower body).eval w B j v =
      if j+1 < roundUp (j+1) then 0 else body.eval w B j v := by
  have h : roundUp (j+1) ≤ B := Nat.le_trans (roundUp_le _) bound
  simp only [onPower,next,one,Expr.eval,Nat.min_zero,Nat.min_eq_right (show 1 ≤ B by omega),
    Nat.min_eq_right (show j+1 ≤ B by omega),Nat.min_eq_right h]

/-- A telescoping sum that fits even in the unextended register bound. -/
private theorem telescope {B n : Nat} {f S : Nat → Nat} (base : S 0 = 0)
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

private def logarithm (n : Expr) : Expr := .sub (.sum n (onPower one)) one

private theorem logarithm_eval {B u v n : Nat} {w : Bits} {a : Expr}
    (ha : a.eval w B u v = n) (bound : 2*n+1 ≤ B) :
    (logarithm a).eval w B u v = n.log2 := by
  let S := fun j : Nat => j.log2 + if j = 0 then 0 else 1
  have hb : 1 ≤ B := by omega
  have step (j : Nat) (hj : j < n) :
      S j + (onPower one).eval w B j u = S (j+1) := by
    rw [onPower_eval w u one (by omega)]
    simp only [one,Expr.eval,Nat.min_eq_right hb,S,Nat.succ_ne_zero,if_false]
    have := increment j
    by_cases h : j = 0 <;> simp [h] at this ⊢ <;> omega
  have fit : S n ≤ B := by unfold S; have := Nat.log2_le_self n; split <;> omega
  rw [logarithm,Expr.eval,Expr.eval,ha,telescope (S:=S) (by simp [S]) step fit]
  simp only [one,Expr.eval,Nat.min_eq_right hb,S]
  by_cases h : n = 0
  · simp [h]
  simp [h]

/-- The unique power in a logarithm bin is its first element. -/
private theorem locate (j i : Nat) :
    (¬ j+1 < roundUp (j+1)) ∧ (j+1).log2 = i ↔ j+1 = 2^i := by
  have test : (¬ j+1 < roundUp (j+1)) ↔ j+1 = 2^((j+1).log2) := by
    by_cases h : j = 0
    · subst j; simp [roundUp,Nat.log2]
    rw [show roundUp (j+1) = 2^(j.log2+1) by simp [roundUp,h]]
    constructor
    · intro hn
      have lt : j < 2^(j.log2+1) := (Nat.log2_lt h).mp (Nat.lt_succ_self _)
      rw [show j+1 = 2^(j.log2+1) by omega,Nat.log2_two_pow]
    · intro he
      have lt : j.log2 < (j+1).log2 := (Nat.log2_lt h).mpr (by omega)
      exact Nat.not_lt.mpr (Nat.le_trans (Nat.pow_le_pow_right (by decide) lt)
        (Nat.log2_self_le (Nat.succ_ne_zero j)))
  rw [test]
  constructor
  · rintro ⟨ha,rfl⟩; exact ha
  · intro h; rw [h,Nat.log2_two_pow]; simp

private theorem mask (n i : Nat) :
    (if 0 < n &&& (2^i) then 1 else 0) = (n.testBit i).toNat := by
  have h : n &&& (2^i) = if n.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_two_pow]
    split
    · by_cases e : i = j
      · subst j; simp [*]
      simp [e]
    · by_cases e : i = j
      · subst j; simp [*]
      simp [e]
  rw [h]
  cases n.testBit i <;> simp [Nat.two_pow_pos]

/-- The caller supplies a length expression independent of either register.
Only the place value 2^i contributes to output bit i. -/
private def selected (a : Expr) : Expr :=
  let k := logarithm next
  onPower (.ifLt k .y (.lit 0) (.ifLt .y k (.lit 0)
    (.ifLt (.lit 0) (.band a next) one (.lit 0))))

private theorem selected_eval {B n i j : Nat} {w : Bits} {a : Expr}
    (ha : ∀ u v, a.eval w B u v = n) (bound : 2*n+1 ≤ B) (hj : j < n) :
    (selected a).eval w B j i = if j+1 = 2^i then (n.testBit i).toNat else 0 := by
  have h : 1 ≤ B := by omega
  have e : next.eval w B j i = j+1 := by
    simp only [next,one,Expr.eval,Nat.min_eq_right h,Nat.min_eq_right (show j+1 ≤ B by omega)]
  have k := logarithm_eval e (by omega)
  rw [selected,onPower_eval _ _ _ (by omega)]
  simp only [Expr.eval,k,e,ha,one,Nat.min_zero,Nat.min_eq_right h]
  by_cases hp : j+1 = 2^i
  · obtain ⟨notlt,hi⟩ := (locate j i).mpr hp
    rw [if_neg notlt,if_neg (by omega),if_neg (by omega),if_pos hp,hp,mask]
  · rw [if_neg hp]
    have hne := mt (locate j i).mp hp
    split
    · rfl
    split
    · rfl
    split
    · rfl
    exfalso
    exact hne ⟨‹¬ j+1 < roundUp (j+1)›,by omega⟩

private theorem bit_eval {B n i : Nat} {w : Bits} {a : Expr}
    (ha : ∀ u v, a.eval w B u v = n) (bound : 2*n+1 ≤ B) (hi : i < n.log2) :
    (Expr.sum a (selected a)).eval w B i 0 = (n.testBit i).toNat := by
  let S := fun j : Nat => if 2^i ≤ j then (n.testBit i).toNat else 0
  have step (j : Nat) (hj : j < n) :
      S j + (selected a).eval w B j i = S (j+1) := by
    rw [selected_eval ha bound hj]
    unfold S
    split <;> split <;> split <;> omega
  have fit : S n ≤ B := by unfold S; have := bit_bounded (n.testBit i); split <;> omega
  have hn : n ≠ 0 := by intro h; simp [h] at hi
  have hx : 2^i ≤ n := (Nat.le_log2 hn).mp (Nat.le_of_lt hi)
  rw [Expr.eval,ha,telescope (S:=S) (by simp [S]) step fit]
  exact if_pos hx

end Gamma

open Gamma

/-- Elias gamma code for the length of a generated word plus one.
All summations range over linearly bounded values. -/
theorem Generates.gamma_length {f : Bits → Bits} (hf : Generates f) :
    Generates (fun w => gamma ((f w).length+1)) := by
  obtain ⟨p,c,hp⟩ := hf
  let a := Expr.add p.len one
  have aux (w : Bits) (B : Nat) (h : (2*c+5)*(w.length+1) ≤ B) (hB : 1 ≤ B) :
      (∀ u v, a.eval w B u v = (f w).length+1) ∧ 2*((f w).length+1)+1 ≤ B := by
    have hc : 2*(c*(w.length+1))+5 ≤ B := by
      rw [Nat.add_mul,Nat.mul_assoc] at h
      omega
    have len : (f w).length ≤ c*(w.length+1)+1 :=
      (hp w _ (by omega) (by omega)).bound (by omega)
    have hc' : 2*((f w).length+1)+1 ≤ B := by omega
    refine ⟨fun u v => ?_,hc'⟩
    simp only [a,one,Expr.eval,(hp w B (by omega) hB).len,
      Nat.min_eq_right hB,Nat.min_eq_right (show (f w).length+1 ≤ B by omega)]
  have zeros : Generates (fun w => List.replicate ((f w).length+1).log2 false) := by
    refine ⟨⟨logarithm a,.lit 0⟩,2*c+5,fun w B hc hb => ?_⟩
    obtain ⟨e,fit⟩ := aux w B hc hb
    constructor
    · rw [List.length_replicate]; exact logarithm_eval (e 0 0) fit
    · intro i hi
      simp only [List.length_replicate] at hi
      simp [digit,Expr.eval,hi]
  have tailbits : Generates (fun w => low ((f w).length+1) ((f w).length+1).log2) := by
    refine ⟨⟨logarithm a,.sum a (selected a)⟩,2*c+5,fun w B hc hb => ?_⟩
    obtain ⟨e,fit⟩ := aux w B hc hb
    constructor
    · simp only [low,List.length_ofFn]; exact logarithm_eval (e 0 0) fit
    · intro i hi
      simp only [low,List.length_ofFn] at hi
      simp only [digit,low,List.getElem?_ofFn,dif_pos hi,Option.getD_some]
      exact bit_eval e fit hi
  exact zeros.append ((Generates.fixed [true]).append tailbits.reverse)

/-- A length-prefixed list, including every trailing zero. -/
theorem Generates.listed {f : Bits → Bits} (hf : Generates f) :
    Generates (fun w => CA.Weak.InstanceBinary.listed (f w)) :=
  hf.gamma_length.append hf

theorem Generates.field {f : Bits → Bits} (hf : Generates f) :
    Generates (fun w => Detector.Loader.field (f w)) :=
  (hf.expand (fun b => [false,b])).append (Generates.fixed [true])

end Detector.Loader

namespace CA.Weak.InstanceBinary
open Rule54Lean Detector.Loader

variable {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n)

/-- Encode a fixed machine with an arbitrary generated tape, including
independent finite left and right lists and the scanned symbol. -/
theorem generates_instance {l a r : Bits → Bits}
    (hl : Generates l) (ha : Generates a) (hr : Generates r) :
    Generates (fun w => encode ⟨n,M,i,⟨l w,digit (a w) 0,r w⟩⟩) :=
  (((Generates.fixed (header M i)).append (ha.choose (fun b => [b]))).append
    hl.listed).append hr.listed

/-- A binary input is self-delimited on the zero-extended tape by
prefixing each bit with zero and appending one. -/
def source (w : Bits) : Instance := ⟨n,M,i,inputTape (field w)⟩

theorem generates_source : Generates (fun w => encode (source M i w)) :=
  generates_instance M i (Generates.fixed []) Generates.input.field Generates.input.field.tail

theorem source_length (w : Bits) :
    (encode (source M i w)).length =
      (header M i).length + 2*w.length + 2*(2*w.length+1).log2 + 3 := by
  simp only [encode,source,inputTape,listed,List.length_append,List.length_nil,
    List.length_singleton,gamma_length,List.length_tail,field_length,Nat.add_sub_cancel,
    Nat.zero_add,show Nat.log2 1 = 0 by simp [Nat.log2]]
  omega

/-- Reduction to the binary halting problem, preserving the complete
finite instance. This uses the verified one-work-tape machine. -/
theorem printed :
    ∃ f : Bits → Bits, Detector.TM.TuringLogspace f ∧
      ∀ w : Bits, (f w).length ≤ (header M i).length + 6*w.length + 5 ∧
        decode (f w) = some (source M i w) ∧
        (haltingCode (f w) ↔ ∃ t, Tag.StopsIn (U15Universal.sourceStep M) t
          (i,inputTape (field w))) := by
  refine ⟨_, (generates_source M i).printable.to_turing,fun w =>
    ⟨?_,decode_encode _,?_⟩⟩
  · rw [source_length]
    have := Nat.log2_le_self (2*w.length + 1)
    omega
  · change haltingCode (encode (source M i w)) ↔ (source M i w).halts
    simp [haltingCode,decode_encode]

end CA.Weak.InstanceBinary
