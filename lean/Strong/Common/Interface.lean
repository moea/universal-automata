import Ports
import Ports453
import PairEcho

/-! Raising the finite physical read/write identities to *all* finite
lists of previous injections, at arbitrarily large slot numbers. -/
namespace CA.Echo
open Sparse461
open Diagonal.Pair.Echo

abbrev C := Config Bool
def mix (p q : C) : C := fun x y => p x y ^^ q x y
abbrev live (s : Nat) := pic false s
abbrev run (r t : Nat) := iter (Rule.ofNat r).ca.step t

theorem cone (r t : Nat) (p q : C) (x y : Int)
    (h : ∀ i j : Int, x+y-t ≤ i+j → i+j ≤ x+y+t → p i j = q i j) :
    run r t p x y = run r t q x y := by
  induction t generalizing x y with
  | zero => exact h x y (by omega) (by omega)
  | succ t ih =>
    unfold run
    rw [iter_add,iter_add]
    change (Rule.ofNat r).ca.step _ _ _ = (Rule.ofNat r).ca.step _ _ _
    rw [Rule.step_eq,Rule.step_eq]
    congr 1 <;> apply ih <;> intros <;> apply h <;> omega

/-- If the surroundings of a local intervention agree in a wide enough
slab, its *effect*, including the absence of any debris, is the same. -/
theorem embed (r t : Nat) (p q d out : C) (a b : Int)
    (support : ∀ x y, d x y = true → a ≤ x+y ∧ x+y ≤ b)
    (region : ∀ i j, a-2*t ≤ i+j → i+j ≤ b+2*t → p i j = q i j)
    (film : run r t (mix q d) = mix (run r t q) out) :
    run r t (mix p d) = mix (run r t p) out := by
  funext x y
  by_cases close : a-t ≤ x+y ∧ x+y ≤ b+t
  · have near : ∀ i j : Int, x+y-t ≤ i+j → i+j ≤ x+y+t → p i j = q i j :=
      fun i j l u => region i j (by omega) (by omega)
    rw [cone r t (mix p d) (mix q d) x y (by
          intro i j l u; simp only [mix,near i j l u]),film]
    simp only [mix,cone r t p q x y near]
  · have away (z : C) : run r t (mix z d) x y = run r t z x y := by
      apply cone
      intro i j l u
      have f : d i j = false := by
        cases e : d i j
        · rfl
        · have := support i j e; omega
      simp [mix,f]
    have e := away q
    rw [film] at e
    rw [away p]
    unfold mix at e ⊢
    cases h : out x y <;> cases k : run r t q x y <;> simp_all

theorem mix_packed (s u : Nat) : mix (live s) (live u) = live (s ^^^ u) := by
  funext x y
  simp only [mix,live,pic,Sparse461.fill,Bool.false_eq_true,ite_false,Nat.xor_zero,cellAt]
  split <;> simp [Nat.testBit_xor]

theorem bounded (s : Nat) (a b : Int)
    (check : ∀ x y : Fin 40, s.testBit (y.val*40+x.val) = true →
      a ≤ (x.val:Int)+y.val ∧ (x.val:Int)+y.val ≤ b) :
    ∀ x y, live s x y = true → a ≤ x+y ∧ x+y ≤ b := by
  intro x y h
  simp only [live,pic,Sparse461.fill,Bool.false_eq_true,ite_false,Nat.xor_zero,cellAt] at h
  split at h
  · have g := check ⟨x.toNat,by omega⟩ ⟨y.toNat,by omega⟩ h
    simp only at g
    omega
  · contradiction

set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem probeSupport : ∀ x y, live probe x y = true → 42 ≤ x+y ∧ x+y ≤ 44 :=
  bounded _ _ _ (by decide +kernel)
theorem writeSupport : ∀ x y, live (top ||| bottom) x y = true → 40 ≤ x+y ∧ x+y ≤ 42 :=
  bounded _ _ _ (by decide +kernel)

theorem flashSpec (x y : Int) (lo : 26 ≤ x+y) (hi : x+y ≤ 60) :
    live flash x y = (decide (x=y) && decide (x%4=2 ∨ x%4=3)) := by
  have c : ∀ i j : Fin 40, 26 ≤ i.val+j.val → i.val+j.val ≤ 60 →
      flash.testBit (j.val*40+i.val) =
      (decide (i.val=j.val) && decide (i.val%4=2 ∨ i.val%4=3)) := by decide +kernel
  simp only [live,pic,Sparse461.fill,Bool.false_eq_true,ite_false,Nat.xor_zero,cellAt]
  split
  · rw [c ⟨x.toNat,by omega⟩ ⟨y.toNat,by omega⟩ (by simp; omega) (by simp; omega)]
    simp only
    congr 1 <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
  · rw [decide_eq_false (show ¬x=y by omega)]; rfl

def dark : C := fun _ _ => false

theorem pass (r : Nat) (hr : r ∈ [453,461]) :
    run r 14 (live probe) = live through := by
  simp at hr
  rcases hr with rfl|rfl
  · exact Echo453.readZero
  · exact readZero

theorem incident (r : Nat) (hr : r ∈ [453,461]) :
    run r 8 (mix (live flash) (live probe)) = run r 8 (live flash) := by
  rw [mix_packed,show flash ^^^ probe = probe ||| flash by decide +kernel]
  simp at hr
  rcases hr with rfl|rfl
  · exact Echo453.readOne
  · exact readOne

theorem inject (r : Nat) (hr : r ∈ [453,461]) :
    run r 8 (live (top ||| bottom)) = live mark := by
  simp at hr
  rcases hr with rfl|rfl
  · exact Echo453.write
  · exact write

theorem empty (r : Nat) (hr : r ∈ [453,461]) (t : Nat) :
    run r (2*t) dark = dark := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold run at *
    rw [Nat.mul_succ,iter_add,ih]
    simp at hr
    have one (v : Bool) : (Rule.ofNat r).ca.step (fun _ _ => v) = (fun _ _ => !v) := by
      funext x y
      rw [Rule.step_eq]
      rcases hr with rfl|rfl <;> cases v <;> rfl
    unfold dark
    rw [iter,one,iter,one]; rfl

theorem mix_zero (p : C) : mix p dark = p := by funext x y; simp [mix,dark]
theorem zero_mix (p : C) : mix dark p = p := by funext x y; simp [mix,dark]

/-- The local origin in the packed checker is translated to storage
position s. The lead of the probe has lateral coordinate s+1. -/
def slice (k : Nat) (L : List Nat) (t : Nat) (s : Int) : C :=
  fun x y => field k L t (x-20+s) (y-20+s)

theorem slice_off (k : Nat) (L : List Nat) (t : Nat) (s x y : Int) (ne : x≠y) :
    slice k L t s x y = false := by
  unfold slice field Diagonal.Pair.paint
  rw [decide_eq_false (by omega)]; rfl

theorem physicalRead (r : Nat) (hr : r ∈ [453,461])
    (k : Nat) (hk : 2 ≤ k) (L : List Nat) (h : Nat) (hh : 0<h)
    (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int)) :
    let p := slice k L (h*2^k-2) s
    run r 14 (mix p (live probe)) =
      mix (run r 14 p) (if echo L h then dark else live through) := by
  intro p
  have main (i : Int) (lo : 14 ≤ i+i) (hi : i+i ≤ 72) :
      p i i = (echo L h && decide (i%4=2 ∨ i%4=3)) := by
    unfold p slice
    rw [(Diagonal.Pair.Echo.probe k hk L h hh _ (by omega) (by omega)).2]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]; omega
  cases bit : echo L h
  · simp only [Bool.false_eq_true,ite_false]
    apply embed r 14 p dark _ _ _ _ probeSupport
    · intro i j l u
      by_cases e : i=j
      · subst j
        rw [main i (by omega) (by omega),bit]; rfl
      · exact slice_off _ _ _ _ _ _ e
    · rw [zero_mix,show run r 14 dark = dark from empty r hr 7,zero_mix,pass r hr]
  · have e : run r 8 (mix p (live probe)) = run r 8 p := by
      have region : ∀ i j : Int, 42-2*8 ≤ i+j → i+j ≤ 44+2*8 →
          p i j = live flash i j := by
        intro i j l u
        rw [flashSpec _ _ (by omega) (by omega)]
        by_cases e : i=j
        · subst j
          rw [main i (by omega) (by omega),bit,decide_eq_true rfl]
        · rw [decide_eq_false e]
          exact slice_off _ _ _ _ _ _ e
      have f := embed r 8 p (live flash) _ dark _ _ probeSupport region (by
        rw [mix_zero,incident r hr])
      rwa [mix_zero] at f
    rw [if_pos rfl,mix_zero]
    unfold run at e ⊢
    rw [show 14=8+6 from rfl,iter_add,iter_add,e]

theorem physicalWriteGap (r : Nat) (hr : r ∈ [453,461])
    (k : Nat) (hk : 1 ≤ k) (big : 32 ≤ 2^k)
    (L : List Nat) (h : Nat) (hh : 0<h)
    (phase : ∀ m ∈ L, m<h → ¬Diagonal.Pair.Power (h-m)) :
    let p := slice k L (h*2^k-4) 0
    run r 8 (mix p (live (top ||| bottom))) = mix (run r 8 p) (live mark) := by
  intro p
  apply embed r 8 p dark _ _ _ _ writeSupport
  · intro i j l u
    by_cases e : i=j
    · subst j
      exact quiet_before k hk L h 4 hh (by decide) (by omega) phase (i-20+0) (by omega) (by omega)
    · exact slice_off _ _ _ _ _ _ e
  · rw [zero_mix,show run r 8 dark = dark from empty r hr 4,zero_mix,inject r hr]

theorem physicalWrite (r : Nat) (hr : r ∈ [453,461])
    (k : Nat) (hk : 1 ≤ k) (big : 32 ≤ 2^k)
    (L : List Nat) (h : Nat) (hh : 0<h)
    (phase : ∀ m ∈ L, m<h → m%3=h%3) :
    let p := slice k L (h*2^k-4) 0
    run r 8 (mix p (live (top ||| bottom))) = mix (run r 8 p) (live mark) := by
  apply physicalWriteGap r hr k hk big L h hh
  intro m hm lt hit
  have := phase m hm lt
  exact power_mod _ hit (by omega)

#print axioms physicalRead
#print axioms physicalWrite
end CA.Echo
