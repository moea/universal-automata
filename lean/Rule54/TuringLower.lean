import Turing
import LogspaceLower

/-! Count configurations of a conventional single-work-tape transducer
by recording the control, both head positions and the visited work cells.
The input is fixed, and previously emitted bits cannot affect a transition. -/
namespace Detector.TM
open Transducer

private def Fits {α : Type} (P : α → Prop) (k : Nat) : Prop :=
  ∃ code : α → Nat, (∀ x, P x → code x < 2^k) ∧
    ∀ x y, P x → P y → code x = code y → x = y

namespace Fits
variable {α β : Type} {P : α → Prop} {S : β → Prop} {k l : Nat}

private theorem finite (h : Small α) : ∃ k, Fits (fun _ : α => True) k := by
  obtain ⟨xs,all⟩ := h
  have pick (x : α) : ∃ i, xs.get i = x := List.mem_iff_get.mp (all x)
  let f := fun x => Classical.choose (pick x)
  have back (x) : xs.get (f x) = x := Classical.choose_spec (pick x)
  exact ⟨xs.length.log2+1,fun x => (f x).val,fun x _ =>
    Nat.lt_trans (f x).isLt Nat.lt_log2_self,fun x y _ _ e =>
    (back x).symm.trans ((congrArg xs.get (Fin.ext e)).trans (back y))⟩

private theorem interval (n : Nat) (h : n < 2^k) : Fits (· ≤ n) k :=
  ⟨id,fun _ hx => Nat.lt_of_le_of_lt hx h,fun _ _ _ _ e => e⟩

private theorem prod (a : Fits P k) (b : Fits S l) :
    Fits (fun x : α × β => P x.1 ∧ S x.2) (k+l) := by
  obtain ⟨f,hf,if'⟩ := a
  obtain ⟨g,hg,ig⟩ := b
  let pair := fun x : α × β => f x.1 + 2^k * g x.2
  have split (x : α × β) (hx : P x.1) :
      pair x / 2^k = g x.2 ∧ pair x % 2^k = f x.1 :=
    (Nat.div_mod_unique (Nat.two_pow_pos k)).mpr ⟨rfl,hf _ hx⟩
  refine ⟨pair,?_,?_⟩
  · intro x h
    have d := Nat.mul_le_mul_left (2^k) (Nat.succ_le_of_lt (hg _ h.2))
    have := hf _ h.1
    rw [Nat.mul_succ] at d
    rw [Nat.pow_add]
    unfold pair
    omega
  · intro x y hx hy e
    obtain ⟨dx,rx⟩ := split x hx.1
    obtain ⟨dy,ry⟩ := split y hy.1
    rw [e] at dx rx
    exact Prod.ext (if' _ _ hx.1 hy.1 (rx.symm.trans ry)) (ig _ _ hx.2 hy.2 (dx.symm.trans dy))

private theorem pull (b : Fits S l) (f : α → β) (h : ∀ x, P x → S (f x))
    (inj : ∀ x y, f x = f y → x = y) : Fits P l := by
  obtain ⟨code,bound,unique⟩ := b
  exact ⟨code ∘ f,fun x hx => bound _ (h x hx),fun x y hx hy e =>
    inj _ _ (unique _ _ (h x hx) (h y hy) e)⟩

private theorem tape (a : Fits (fun _ : α => True) k) (blank : α) (s : Nat) :
    Fits (fun t : Nat → α => ∀ i, s ≤ i → t i = blank) (k*s) := by
  induction s with
  | zero =>
    refine ⟨fun _ => 0,fun _ _ => Nat.two_pow_pos _,?_⟩
    intro x y hx hy _
    exact funext fun i => (hx i (Nat.zero_le _)).trans (hy i (Nat.zero_le _)).symm
  | succ s ih =>
    rw [Nat.mul_succ, Nat.add_comm (k*s) k]
    apply (a.prod ih).pull (fun t : Nat → α => (t 0,fun i => t (i+1)))
    · exact fun t h => ⟨trivial,fun i hi => h _ (Nat.succ_le_succ hi)⟩
    · intro x y e
      funext i
      cases i with
      | zero => exact congrArg Prod.fst e
      | succ i => exact congrFun (congrArg Prod.snd e) i

private theorem bounded {tick : α → Option (α × Option Bool)} {a : α}
    (h : Fits (Reaches tick a) k) (hl : k ≤ l) : Bounded tick a (2^l) := by
  obtain ⟨f,fit,inj⟩ := h
  have e (x) (hx : Reaches tick a x) : f x % 2^l = f x :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (fit _ hx) (Nat.pow_le_pow_right (by decide) hl))
  refine ⟨fun x => ⟨f x % 2^l,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,?_⟩
  intro x y hx hy eq
  exact inj x y hx hy ((e x hx).symm.trans ((congrArg Fin.val eq).trans (e y hy)))

end Fits

variable {Q Γ : Type} {m : Table Q Γ} {w : List Bool} {q : Q} {blank : Γ} {s : Nat}

/-- Because the head never leaves [0,s), all cells beyond that interval
still hold the initial blank. The input head stays between endmarkers. -/
private theorem supported
    (space : ∀ a, Reaches (step m w) (q,empty blank) a → a.2.pos < s)
    {a} (r : Reaches (step m w) (q,empty blank) a) :
    a.2.input ≤ w.length+1 ∧ ∀ i, s ≤ i → a.2.tape i = blank := by
  induction r with
  | refl => exact ⟨Nat.zero_le _,fun _ _ => rfl⟩
  | @step b c e before move ih =>
    have hb := space b before
    rcases b with ⟨state,data⟩
    obtain ⟨⟨_,u⟩,_,eq⟩ := Option.map_eq_some_iff.mp move
    cases eq
    refine ⟨Nat.min_le_right _ _,fun i hi => ?_⟩
    exact (if_neg (show i ≠ data.pos by change data.pos < _ at hb; omega)).trans (ih.2 i hi)

/-- A configuration takes qbits for the control, at most one bit per
work cell for the work head, gbits per work cell for the tape, and
logarithmically many bits for the input head. -/
private theorem count {qbits gbits : Nat}
    (control : Fits (fun _ : Q => True) qbits)
    (symbol : Fits (fun _ : Γ => True) gbits)
    (space : ∀ a, Reaches (step m w) (q,empty blank) a → a.2.pos < s) :
    Fits (Reaches (step m w) (q,empty blank)) (qbits + ((w.length+1).log2+1 + (s+gbits*s))) := by
  have code := control.prod ((Fits.interval (w.length+1) Nat.lt_log2_self).prod
    ((Fits.interval s Nat.lt_two_pow_self).prod (symbol.tape blank s)))
  apply code.pull (fun a => (a.1,a.2.input,a.2.pos,a.2.tape))
  · intro a r
    obtain ⟨input,tape⟩ := supported space r
    exact ⟨trivial,input,Nat.le_of_lt (space a r),tape⟩
  · rintro ⟨_,⟨_,_,_⟩⟩ ⟨_,⟨_,_,_⟩⟩ e
    cases e
    rfl

/-- A uniform logarithmic work bound gives a uniform logarithmic
encoding of every reachable configuration on the given input. -/
theorem TuringLogspace.bounded {f : List Bool → List Bool} (h : TuringLogspace f) :
    ∃ (Q Γ : Type) (_ : Small Q) (_ : Small Γ) (m : Table Q Γ) (q : Q) (blank : Γ) (K : Nat),
      ∀ w : List Bool,
        Runs (step m w) (q,empty blank) (f w) ∧
        Bounded (step m w) (q,empty blank) (2^(K*((w.length+1).log2+1))) := by
  obtain ⟨Q,Γ,hQ,hΓ,m,q,blank,C,h⟩ := h
  obtain ⟨u,hu⟩ := Fits.finite hQ
  obtain ⟨v,hv⟩ := Fits.finite hΓ
  refine ⟨Q,Γ,hQ,hΓ,m,q,blank,u + 1 + C + v*C,fun w => ⟨(h w).1,?_⟩⟩
  apply (count hu hv (h w).2).bounded
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  have := Nat.mul_le_mul_left u (show 1 ≤ (w.length+1).log2+1 by omega)
  omega

theorem TuringLogspace.output_bound {f : List Bool → List Bool} (h : TuringLogspace f) :
    ∃ K : Nat, ∀ w : List Bool, (f w).length < 2^(K*((w.length+1).log2+1)) := by
  obtain ⟨_,_,_,_,_,_,_,K,h⟩ := h.bounded
  exact ⟨K,fun w => (h w).1.length_lt (h w).2⟩

end Detector.TM

namespace Detector.InputSize
open Rule54Lean Rule54 TM
open Detector.Program (bank)

/-- No deterministic logarithmic-work-tape transducer can print every
middle of the original starting rows, even allowing arbitrary choices of
cuts, tail periods and origins and permitting extra bits in the transcript. -/
theorem not_turing_logspace {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n)
    (f : List Bool → List Bool)
    (presents : ∀ w, ∃ x y p q : Int,
      LeftPeriodic (Layout.bit bank.cycle (input M (i,Loader.inputTape w))) x p ∧
      RightPeriodic (Layout.bit bank.cycle (input M (i,Loader.inputTape w))) y q ∧
      (y-x-1).toNat ≤ (f w).length) : ¬TuringLogspace f := by
  intro h
  obtain ⟨K,short⟩ := h.output_bound
  obtain ⟨w,long⟩ := obstruction M i K
  obtain ⟨x,y,p,q,l,r,enough⟩ := presents w
  exact Nat.not_lt_of_ge enough (Nat.lt_trans (short w) (long x y p q l r))

end Detector.InputSize
