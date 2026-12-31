import WalkRules

/-! In Wolfram 3888, a site flips until it has a neighbour of its own
colour. Wolfram 207 complements every output. In either rule the set of
sites with an equal neighbour grows by closed taxicab neighbourhoods.
The first arrival, capped by the query time, counts the local flips. -/
namespace CA.Frozen

def rules : List Nat := [4000,95]

private def equal (a u r d l : Bool) :=
  a == u || a == r || a == d || a == l

def seeds (c : Config Bool) : Config Bool := fun x y =>
  equal (c x y) (c x (y-1)) (c (x+1) y) (c x (y+1)) (c (x-1) y)

private def change (b a s : Bool) := (a ^^ !s) ^^ b

private theorem local_rule : ∀ n ∈ rules, ∀ a u r d l : Bool,
    (Rule.ofNat n).next a u r d l = change (n == 95) a (equal a u r d l) := by
  decide +kernel

private theorem pairs : ∀ b a u r d l U R D L : Bool,
    (a = u → U = true) → (a = r → R = true) → (a = d → D = true) → (a = l → L = true) →
    equal (change b a (equal a u r d l)) (change b u U) (change b r R)
      (change b d D) (change b l L) = (Rule.ofNat 4094).next (equal a u r d l) U R D L := by
  decide +kernel

private theorem grow {n : Nat} (hn : n ∈ rules) (c : Config Bool) :
    seeds ((Rule.ofNat n).ca.step c) = (Rule.ofNat 4094).ca.step (seeds c) := by
  funext x y
  rw [seeds]
  simp only [Rule.step_eq,local_rule n hn]
  apply pairs
  all_goals intro e; simp [equal,e]

def reached (c : Config Bool) (x y : Int) (t : Nat) :=
  iter (Rule.ofNat 4094).ca.step t (seeds c) x y

theorem reached_iff (c : Config Bool) (x y : Int) (t : Nat) :
    reached c x y t = true ↔
      ∃ u v, seeds c u v = true ∧ (u-x).natAbs + (v-y).natAbs ≤ t := by
  simpa [Walk.kind,Walk.active,reached] using
    Walk.spreading_iff (n := 4094) (by decide) (seeds c) x y t

private theorem persists {c : Config Bool} {x y : Int} {d t : Nat} (le : d ≤ t)
    (h : reached c x y d = true) : reached c x y t = true := by
  obtain ⟨u,v,hv,m⟩ := (reached_iff ..).mp h
  exact (reached_iff ..).mpr ⟨u,v,hv,Nat.le_trans m le⟩

theorem propagation {n : Nat} (hn : n ∈ rules) (c : Config Bool) (x y : Int) (t : Nat) :
    seeds (iter (Rule.ofNat n).ca.step t c) x y = reached c x y t := by
  suffices h : seeds (iter (Rule.ofNat n).ca.step t c) =
      iter (Rule.ofNat 4094).ca.step t (seeds c) from congrFun (congrFun h x) y
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iter_add _ t 1,iter_add (Rule.ofNat 4094).ca.step t 1]
    simp only [iter,grow hn,ih]

/-- This definition also covers a checkerboard, where there is no arrival. -/
def Capped (c : Config Bool) (x y : Int) (t d : Nat) : Prop :=
  d ≤ t ∧ (d = t ∨ reached c x y d = true) ∧
    (d = 0 ∨ reached c x y (d-1) = false)

private def count (c : Config Bool) (x y : Int) : Nat → Nat
  | 0 => 0
  | t+1 => count c x y t + if reached c x y t then 0 else 1

private theorem capped_iff (c : Config Bool) (x y : Int) (t d : Nat) :
    Capped c x y t d ↔ d = count c x y t := by
  induction t generalizing d with
  | zero => simp [Capped,count]; omega
  | succ t ih =>
    rw [count]
    by_cases h : reached c x y t = true
    · rw [if_pos h]
      change _ ↔ d = count c x y t
      rw [←ih]
      constructor
      · rintro ⟨le,a,b⟩
        have ne : d ≠ t+1 := by
          rintro rfl
          simp [h] at b
        exact ⟨by omega,.inr (a.resolve_left ne),b⟩
      · rintro ⟨le,a,b⟩
        exact ⟨by omega,.inr (a.elim (fun e => e.symm ▸ h) id),b⟩
    · rw [if_neg h]
      have hd := (ih t).mp ⟨Nat.le_refl _,.inl rfl,by
        by_cases z : t = 0
        · exact .inl z
        exact .inr (Bool.eq_false_iff.mpr (fun hit => h (persists (by omega) hit)))⟩
      rw [←hd]
      constructor
      · rintro ⟨le,a,_⟩
        rcases a with e|hit
        · exact e
        by_cases e : d ≤ t
        · exact False.elim (h (persists e hit))
        omega
      · rintro rfl
        exact ⟨Nat.le_refl _,.inl rfl,.inr (Bool.eq_false_iff.mpr h)⟩

def extra (n t : Nat) := if n = 95 then t else 0

private theorem toggle (c : Config Bool) (x y : Int) (s b : Bool) :
    change b (c x y) s =
      iter (Rule.ofNat 63).ca.step ((if s then 0 else 1) + if b then 1 else 0) c x y := by
  have h : ∀ a u r d l, (Rule.ofNat 63).next a u r d l = !a := by decide +kernel
  cases s <;> cases b <;> simp [iter, Rule.step_eq, h, change]

private theorem flips {n : Nat} (hn : n ∈ rules) (c : Config Bool) (x y : Int) (t : Nat) :
    iter (Rule.ofNat n).ca.step t c x y =
      iter (Rule.ofNat 63).ca.step (count c x y t + extra n t) c x y := by
  induction t with
  | zero => simp [count,extra,iter]
  | succ t ih =>
    rw [iter_add _ t 1,iter,iter,Rule.step_eq,local_rule n hn]
    change change _ _ (seeds _ x y) = _
    rw [propagation hn,ih,toggle,count]
    have eq : count c x y t + (if reached c x y t then 0 else 1) + extra n (t+1) =
        (count c x y t + extra n t) +
        ((if reached c x y t then 0 else 1) + if n == 95 then 1 else 0) := by
      by_cases e : n = 95 <;> simp [extra,e] <;> omega
    rw [eq,iter_add _ (count c x y t + extra n t)]

theorem colour {n : Nat} (hn : n ∈ rules) (c : Config Bool) (x y : Int) (t : Nat) (b : Bool) :
    iter (Rule.ofNat n).ca.step t c x y = b ↔
    ∃ d, Capped c x y t d ∧ iter (Rule.ofNat 63).ca.step (d + extra n t) c x y = b := by
  simp only [capped_iff,exists_eq_left,flips hn]

end CA.Frozen
