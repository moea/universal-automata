import Reduction
import Universal.Radius

/-! A row computation with a one-time stopping signal. An alarm overrides the
ordinary update on the whole closed cross and changes colour at every tick.
Its growing diamond supplies arbitrarily large squares in a specified phase. -/
namespace CA.Weak.Alarm

variable {α : Type}

/-- A one-dimensional nearest-neighbour map, in centre, west, east order. -/
def row (f : α → α → α → α) (a : Int → α) (x : Int) := f (a x) (a (x-1)) (a (x+1))

/-- Put the input on one row of the blank plane. -/
def seed (blank : α) (a : Int → α) : Config α :=
  fun x y => if y = 0 then a x else blank

namespace Target

abbrev Cell (α : Type) := α ⊕ Bool

def alphabet (c : Coded α) : Coded (Cell α) :=
  c.sum ⟨2, fun b => ⟨b.toNat, by cases b <;> decide⟩, fun i => i.val == 1,
    by intro b; cases b <;> rfl⟩

def localRule (f : α → α → α → α) (trigger : α → Bool) :
    Cell α → Cell α → Cell α → Cell α → Cell α → Cell α
  | .inr b, _, _, _, _ | _, .inr b, _, _, _ | _, _, .inr b, _, _
  | _, _, _, .inr b, _ | _, _, _, _, .inr b => .inr (!b)
  | .inl a, .inl w, .inl e, .inl _, .inl _ =>
    if trigger a then .inr false else .inl (f a w e)

abbrev machine (f : α → α → α → α) (trigger : α → Bool) := VN (localRule f trigger)

def lift (a : Config α) : Config (Cell α) := fun x y => .inl (a x y)

def light (b : Bool) : Config (Cell α) := fun _ _ => .inr b

variable {f : α → α → α → α} {trigger : α → Bool} {blank : α}

theorem flip (b : Bool) : (machine f trigger).step (light b) = light (!b) := by
  funext x y
  rw [machine, VN_step]
  rfl

theorem quiescent (quiet : f blank blank blank = blank) (safe : trigger blank = false) :
    (machine f trigger).step (lift (fun _ _ => blank)) = lift (fun _ _ => blank) := by
  funext x y
  simp [machine, VN_step, lift, localRule, quiet, safe]

private theorem next (quiet : f blank blank blank = blank) (a : Int → α) (x y : Int) :
    f (seed blank a x y) (seed blank a (x-1) y) (seed blank a (x+1) y) =
      seed blank (row f a) x y := by
  by_cases h : y = 0 <;> simp [seed, row, h, quiet]

private theorem ordinary (quiet : f blank blank blank = blank) (safe : trigger blank = false)
    (a : Int → α) (t : Nat) (none : ∀ s, s < t → ∀ i, trigger (iter (row f) s a i) ≠ true) :
    iter (machine f trigger).step t (lift (seed blank a)) =
      lift (seed blank (iter (row f) t a)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iter_add, iter_add (row f), ih (fun s hs => none s (by omega))]
    funext x y
    have h : trigger (seed blank (iter (row f) t a) x y) = false := by
      by_cases hy : y = 0
      · simpa [seed, hy] using none t (by omega) x
      · simp [seed, hy, safe]
    simp [iter, machine, VN_step, lift, localRule, h, next quiet]

theorem confined (quiet : f blank blank blank = blank) (safe : trigger blank = false)
    (a : Int → α) (none : ∀ t x, trigger (iter (row f) t a x) ≠ true)
    (t : Nat) (x y : Int) (hy : y ≠ 0) :
    iter (machine f trigger).step t (lift (seed blank a)) x y = .inl blank := by
  rw [ordinary quiet safe a t (fun s _ => none s)]
  simp [lift, seed, hy]

/-- Once the whole cross is synchronised, the priority among alarm
neighbours is immaterial. An ordinary output requires five ordinary inputs. -/
private theorem propagate {b : Bool} {o w e u d : Cell α} {o' w' e' u' d' : α}
    (ho : o = .inl o' ∨ o = .inr b) (hw : w = .inl w' ∨ w = .inr b)
    (he : e = .inl e' ∨ e = .inr b) (hu : u = .inl u' ∨ u = .inr b)
    (hd : d = .inl d' ∨ d = .inr b) (absent : trigger o' = false) :
    localRule f trigger o w e u d = .inr (!b) ∨
      (localRule f trigger o w e u d = .inl (f o' w' e') ∧
       o = .inl o' ∧ w = .inl w' ∧ e = .inl e' ∧ u = .inl u' ∧ d = .inl d') := by
  rcases ho with rfl | rfl
  · rcases hw with rfl | rfl
    · rcases he with rfl | rfl
      · rcases hu with rfl | rfl
        · rcases hd with rfl | rfl
          · simp [localRule, absent]
          · simp [localRule]
        · simp [localRule]
      · simp [localRule]
    · simp [localRule]
  · simp [localRule]

private def colour : Nat → Bool
  | 0 => false
  | n+1 => !colour n

private theorem even (n : Nat) : colour (2*n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.mul_succ, colour, ih]

private def near (x₀ : Int) (n : Nat) (x y : Int) : Prop :=
  (x-x₀).natAbs + y.natAbs ≤ n

private theorem inward {x₀ x y : Int} {n : Nat} (h : near x₀ (n+1) x y) :
    near x₀ n x y ∨ near x₀ n (x-1) y ∨ near x₀ n (x+1) y ∨
    near x₀ n x (y-1) ∨ near x₀ n x (y+1) := by
  unfold near at *
  omega

private theorem diamond (quiet : f blank blank blank = blank) (safe : trigger blank = false)
    (a : Int → α) (t : Nat) (x₀ : Int)
    (hit : trigger (iter (row f) t a x₀) = true)
    (before : ∀ s, s < t → ∀ i, trigger (iter (row f) s a i) ≠ true)
    (after : ∀ k i, trigger (iter (row f) (t+k+1) a i) = false) (n : Nat) :
    ∀ x y,
      let actual := iter (machine f trigger).step (t+n+1) (lift (seed blank a)) x y
      let raw := seed blank (iter (row f) (t+n+1) a) x y
      (actual = .inl raw ∨ actual = .inr (colour n)) ∧
        (near x₀ n x y → actual = .inr (colour n)) := by
  induction n with
  | zero =>
    intro x y
    dsimp only
    rw [Nat.add_zero, iter_add, iter_add (row f), ordinary quiet safe a t before]
    simp only [iter, machine, VN_step, lift, localRule, next quiet, colour]
    constructor
    · split <;> simp
    · intro h
      unfold near at h
      have hx : x = x₀ := by omega
      have hy : y = 0 := by omega
      simp [seed, hx, hy, hit]
  | succ n ih =>
    intro x y
    dsimp only
    have absent : trigger (seed blank (iter (row f) (t+n+1) a) x y) = false := by
      by_cases hy : y = 0 <;> simp [seed, hy, safe, after]
    have p := propagate (f := f) (ih x y).1 (ih (x-1) y).1 (ih (x+1) y).1
      (ih x (y-1)).1 (ih x (y+1)).1 absent
    rw [Nat.add_succ t n, iter_add _ _ 1, iter_add (row f) _ 1]
    simp only [iter, machine, VN_step, colour]
    rw [next quiet] at p
    rcases p with alarm | ⟨ordinary, ho, hw, he, hu, hd⟩
    · exact ⟨.inr alarm, fun _ => alarm⟩
    · refine ⟨.inl ordinary, fun h => False.elim ?_⟩
      rcases inward h with h | h | h | h | h
      · exact Sum.noConfusion (ho.symm.trans ((ih _ _).2 h))
      · exact Sum.noConfusion (hw.symm.trans ((ih _ _).2 h))
      · exact Sum.noConfusion (he.symm.trans ((ih _ _).2 h))
      · exact Sum.noConfusion (hu.symm.trans ((ih _ _).2 h))
      · exact Sum.noConfusion (hd.symm.trans ((ih _ _).2 h))

/-- A one-time signal suffices. Simultaneous signals also work, since the
resulting diamonds agree in phase on their intersections. -/
theorem square (quiet : f blank blank blank = blank) (safe : trigger blank = false)
    (a : Int → α) (hit : ∃ t x, trigger (iter (row f) t a x) = true)
    (once : ∀ t x, trigger (iter (row f) t a x) = true →
      ∀ k y, trigger (iter (row f) (t+k+1) a y) = false)
    (N : Nat) :
    ∃ (t : Nat) (X : Int), ∀ i j : Int, 0 ≤ i → i < N → 0 ≤ j → j < N →
      iter (machine f trigger).step t (lift (seed blank a)) (X+i) j = .inr false := by
  obtain ⟨s, x, hx⟩ := hit
  have before : ∀ u, u < s → ∀ y, trigger (iter (row f) u a y) ≠ true := by
    intro u hu y h
    have e := once u y h (s-u-1) x
    rw [show u+(s-u-1)+1 = s by omega, hx] at e
    contradiction
  refine ⟨s+2*N+1, x, ?_⟩
  intro i j hi hi' hj hj'
  have p := (diamond quiet safe a s x hx before
    (once s x hx) (2*N) (x+i) j).2 (by unfold near; omega)
  simpa only [even] using p

end Target
end CA.Weak.Alarm
