import Box
import BandCount

/-! Two ticks restore a dark diagonal half-plane in twenty more classes.
A diamond of radius R then needs at most one extra layer at any tick.
The square estimate in Box is sharper for nine classes when R > 1. -/
namespace Detector.Counts.Diamond
open CA

def reps : List Nat := [1, 9, 33, 41, 65, 73, 129, 137, 193, 201, 513, 521,
   545, 553, 577, 585, 641, 649, 705, 713]

/-- B0 is on. B1, B2a, B3, S2a, S3 and S4 are off.
If B4 is on, then S0 and S1 are off as well. -/
def criterion (r : Nat) : Bool :=
  let t := r.testBit
  t 0 && !(t 1 || t 2 || t 4 || t 8 || t 10 || t 11) &&
    (!(t 5) || !(t 6 || t 7))

def extras := reps ++ reps.map Weak.exchange
def extended (n : Nat) := bounded n || extras.contains n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem total :
    Weak.catalogue.filter criterion = reps ∧
    (∀ k ∈ TwoStep.additions, k ∈ reps) ∧
    extras.length = 40 ∧ extras.Nodup ∧
    (∀ n ∈ extras, n < 4096 ∧ bounded n = false ∧ Weak.exchange n ∈ extras) ∧
    (Weak.catalogue.filter extended).length = 1576 ∧
    (Weak.classes.filter extended).length = 804 ∧
    (Weak.allRules.filter extras.contains).length = 0 ∧
    (bandStarts.filter extras.contains).length = 0 ∧
    (Weak.allRules.filter extended).length = 49 ∧
    ((Weak.withExchanges Weak.allRules).filter extended).length = 90 ∧
    (bandStarts.filter extended).length = 42 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem dual : ∀ n ∈ reps, Rule.ofNat (Weak.exchange n) = (Rule.ofNat n).exch := by
  suffices ∀ n ∈ reps, ∀ i : Fin 6,
      (Rule.ofNat (Weak.exchange n)).born i = (Rule.ofNat n).exch.born i ∧
      (Rule.ofNat (Weak.exchange n)).surv i = (Rule.ofNat n).exch.surv i by
    intro n hn
    exact congr (congrArg Rule.mk (funext fun i => (this n hn i).1))
      (funext fun i => (this n hn i).2)
  decide +kernel

def beyond (R x y : Int) :=
  R < x+y ∨ R < x-y ∨ R < -x+y ∨ R < -x-y

def within (R : Int) (b : Bool) (c : Config Bool) := ∀ x y, beyond R x y → c x y = b

/- All four normal directions of the boundary. The five variables describe
    two nearest sites, two axial sites and one shared diagonal site. -/
set_option maxHeartbeats 0 in
theorem edge : ∀ n ∈ reps, bg n false = true ∧ bg n true = false ∧
    ∀ a b u v w : Bool,
    let f := (Rule.ofNat n).next
    f (f false a false false b) (f a u false false v) true true (f b v false false w) = false ∧
    f (f false false false a b) true true (f a false false u v) (f b false false v w) = false ∧
    f (f false a b false false) (f a u v false false) (f b v w false false) true true = false ∧
    f (f false false b a false) true (f b false w v false) (f a false v u false) true = false := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem liveEdge : ∀ n ∈ reps, ∀ a b : Bool,
    let f := (Rule.ofNat n).next
    f true a true true b = false ∧ f true true true a b = false ∧
    f true a b true true = false ∧ f true true b a true = false := by
  decide +kernel

variable {n : Nat} {R : Int} {c : Config Bool}

theorem restore (ok : n ∈ reps) (h : within R false c) :
    within R false ((Rule.ofNat n).ca.step ((Rule.ofNat n).ca.step c)) := by
  intro x y out
  have facts := (edge n ok).2.2
  have white : (Rule.ofNat n).next false false false false false = true := (edge n ok).1
  unfold within beyond at h
  rcases out with o | o | o | o <;>
    simp (disch := omega) only [Rule.step_eq, Int.sub_add_cancel, Int.add_sub_cancel, h, white]
  · exact (facts _ _ _ _ _).1
  · exact (facts _ _ _ _ _).2.1
  · exact (facts _ _ _ _ _).2.2.1
  · exact (facts _ _ _ _ _).2.2.2

theorem first (ok : n ∈ reps) (h : within R true c) :
    within R false ((Rule.ofNat n).ca.step c) := by
  intro x y out
  have facts := liveEdge n ok
  unfold within beyond at h
  rcases out with o | o | o | o <;>
    simp (disch := omega) only [Rule.step_eq, h]
  · exact (facts _ _).1
  · exact (facts _ _).2.1
  · exact (facts _ _).2.2.1
  · exact (facts _ _).2.2.2

theorem dark {c : Config Bool} (ok : n ∈ reps) (h : within R false c) (t : Nat) :
    within (R+1) (iter (bg n) t false) (iter (Rule.ofNat n).ca.step t c) := by
  match t with
  | 0 => exact fun x y o => h x y (by unfold beyond at *; omega)
  | 1 =>
    intro x y o
    change (Rule.ofNat n).ca.step c x y = bg n false
    unfold within beyond at h
    unfold beyond at o
    simp (disch := omega) only [Rule.step_eq, h]
    rfl
  | t+2 =>
    rw [iter,iter,(edge n ok).1,(edge n ok).2.1,iter,iter]
    exact dark ok (restore ok h) t

theorem forRep (ok : n ∈ reps) {b : Bool} (h : within R b c) (t : Nat) :
    within (R+1) (iter (bg n) t b) (iter (Rule.ofNat n).ca.step t c) := by
  cases b with
  | false => exact dark ok h t
  | true =>
    cases t with
    | zero => exact fun x y o => h x y (by unfold beyond at *; omega)
    | succ t =>
      rw [iter,iter,(edge n ok).2.1]
      exact dark ok (first ok h) t

theorem dual_bg (ok : n ∈ reps) (t : Nat) (b : Bool) :
    iter (bg (Weak.exchange n)) t b = !(iter (bg n) t (!b)) := by
  have step : ∀ k ∈ reps, ∀ a : Bool, (!bg (Weak.exchange k) a) = bg k (!a) := by
    decide +kernel
  induction t generalizing b with
  | zero => simp [iter]
  | succ t ih => rw [iter,iter,ih,step n ok]

theorem confined (ok : n ∈ extras) {b : Bool} (h : within R b c) (t : Nat) :
    within (R+1) (iter (bg n) t b) (iter (Rule.ofNat n).ca.step t c) := by
  rcases List.mem_append.mp ok with prev | ex
  · exact forRep prev h t
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ex
  have hh : within R (!b) (neg c) := fun x y o => congrArg (!·) (h x y o)
  have nn : neg (neg c) = c := by funext x y; simp [neg]
  rw [dual k hk, dual_bg hk, ←nn, Rule.iter_exch]
  exact fun x y o => congrArg (!·) (forRep hk hh t x y o)

theorem square (ok : n ∈ extras) {b : Bool} (h : inBox R b c) (t : Nat) :
    inBox (2*R+1) (iter (bg n) t b) (iter (Rule.ofNat n).ca.step t c) := by
  have hd : within (2*R) b c := fun x y o => h x y (by unfold beyond at o; unfold outside; omega)
  exact fun x y o => confined ok hd t x y (by unfold outside at o; unfold beyond; omega)

/-- A common bound for every rule counted by the combined test. -/
theorem covered (ok : extended n) (hR : 0 ≤ R) {b : Bool} (h : inBox R b c) (t : Nat) :
    inBox (2*R+1) (iter (bg n) t b) (iter (Rule.ofNat n).ca.step t c) := by
  simp only [extended, Bool.or_eq_true, List.contains_iff_mem] at ok
  rcases ok with base | extra
  · exact fun x y o => Counts.confined base h t x y (by unfold outside at *; omega)
  · exact square extra h t

#print axioms total
#print axioms covered
end Detector.Counts.Diamond
