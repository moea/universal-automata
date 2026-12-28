import Counts

/-! A two-step supplement to the sufficient test in Detector.Counts.
The next two steps restore any dark exterior half-plane in these rules.
The first outside site depends on only four free initial values. -/

namespace Detector.Counts.TwoStep
open CA Detector.Counts

def additions : List Nat := [1, 9, 33, 41, 65, 73, 513, 545, 577]

set_option maxHeartbeats 0 in
theorem edge : ∀ n ∈ additions, bg n false = true ∧ bg n true = false ∧
    ∀ m a b w : Bool,
    let f := (Rule.ofNat n).next
    let east := fun z => f false false z false false
    let west := fun z => f false false false false z
    let south := fun z => f false false false z false
    let north := fun z => f false z false false false
    f (east m) (east a) (f m a w b false) (east b) true = false ∧
    f (west m) (west a) true (west b) (f m a false b w) = false ∧
    f (south m) true (south a) (f m false a w b) (south b) = false ∧
    f (north m) (f m w a false b) (north a) true (north b) = false := by
  decide +kernel

theorem restore {n : Nat} (ok : n ∈ additions) {R : Int} {c : Config Bool}
    (h : inBox R false c) : inBox R false ((Rule.ofNat n).ca.step ((Rule.ofNat n).ca.step c)) := by
  intro x y out
  have facts := (edge n ok).2.2
  have white : (Rule.ofNat n).next false false false false false = true := (edge n ok).1
  unfold inBox outside at h
  rcases out with l | r | u | d <;>
    simp (disch := omega) only [Rule.step_eq, Int.sub_add_cancel, Int.add_sub_cancel, h, white]
  · exact (facts _ _ _ _).1
  · exact (facts _ _ _ _).2.1
  · exact (facts _ _ _ _).2.2.1
  · exact (facts _ _ _ _).2.2.2

theorem dark {n : Nat} (ok : n ∈ additions) {R : Int} {c : Config Bool}
    (h : inBox R false c) (t : Nat) :
    inBox (R+1) (iter (bg n) t false) (iter (Rule.ofNat n).ca.step t c) := by
  match t with
  | 0 => exact fun x y o => h x y (by unfold outside at *; omega)
  | 1 => exact expand n h
  | t+2 =>
    rw [iter,iter,(edge n ok).1,(edge n ok).2.1,iter,iter]
    exact dark ok (restore ok h) t

theorem confined {n : Nat} (ok : n ∈ additions) {R : Int} {b : Bool} {c : Config Bool}
    (h : inBox R b c) (t : Nat) :
    inBox (R+2) (iter (bg n) t b) (iter (Rule.ofNat n).ca.step t c) := by
  rw [show R+2=R+1+1 by omega]
  cases b with
  | false =>
    have h' : inBox (R+1) false c := fun x y o => h x y (by unfold outside at *; omega)
    exact dark ok h' _
  | true =>
    cases t with
    | zero => exact fun x y o => h x y (by unfold outside at *; omega)
    | succ t =>
      have h' := expand n h
      rw [(edge n ok).2.1] at h'
      rw [iter,iter,(edge n ok).2.1]
      exact dark ok h' t

def extras := additions ++ additions.map Weak.exchange

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem distinct :
    extras.length = 18 ∧ extras.Nodup ∧
    (∀ n ∈ extras, n < 4096 ∧ bounded n = false) ∧
    (∀ n ∈ additions, Rule.ofNat (Weak.exchange n) = (Rule.ofNat n).exch) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  suffices ∀ n ∈ additions, ∀ i : Fin 6,
      (Rule.ofNat (Weak.exchange n)).born i = (Rule.ofNat n).exch.born i ∧
      (Rule.ofNat (Weak.exchange n)).surv i = (Rule.ofNat n).exch.surv i by
    intro n hn
    exact congr (congrArg Rule.mk (funext fun i => (this n hn i).1))
      (funext fun i => (this n hn i).2)
  decide +kernel


theorem more {n : Nat} (ok : n ∈ extras) {R : Int} {b : Bool} {c : Config Bool}
    (h : inBox R b c) (t : Nat) :
    ∃ a : Bool, inBox (R+2) a (iter (Rule.ofNat n).ca.step t c) := by
  rcases List.mem_append.mp ok with prev | ex
  · exact ⟨_,confined prev h t⟩
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ex
  rw [distinct.2.2.2 k hk]
  have hh : inBox R (!b) (neg c) := fun x y o => congrArg (!·) (h x y o)
  have nn : neg (neg c) = c := by funext x y; simp [neg]
  rw [←nn, Rule.iter_exch]
  exact ⟨!(iter (bg k) t (!b)), fun x y o => congrArg (!·) (confined hk hh t x y o)⟩

def extended (n : Nat) := bounded n || extras.contains n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem total :
    (Weak.catalogue.filter extended).length = 1554 ∧
    (Weak.classes.filter extended).length = 793 ∧
    (Weak.allRules.filter fun n => extras.contains n).length = 0 := by decide +kernel

#print axioms more
#print axioms total
#print axioms confined
#print axioms distinct
end Detector.Counts.TwoStep
