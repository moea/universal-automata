import Patch

/-! Through the first nominal entry the patched evolution differs only
inside the replacement terminal. The idle orbit controls both parities.
One short light cone at entry certifies the hit. -/
namespace CA.AnyTick
open Gate Gate.Node Gate.Node.System Fabric
open Echo.Port.Cross.Layout (Traffic)
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

theorem cone (t : Nat) (p q : Scene) (x y : Int)
    (h : ∀ i j, Close t (x,y) (i,j) → p i j = q i j) :
    run hostRule t p x y = run hostRule t q x y := by
  induction t generalizing x y with
  | zero => exact h x y (by simp [Close])
  | succ t ih =>
    unfold run
    rw [iter_add,iter_add]
    apply light1
    intro i j hij
    apply ih
    intro u v huv
    apply h
    simp only [Close,Int.natCast_add,Int.natCast_one] at *
    omega

theorem bigger (r : Int) (x y i j : Int) (inZone : window r x y) (h : Close 2 (x,y) (i,j)) :
    window (r+2) i j := by
  unfold window Close at *
  split at inZone <;> split <;> omega

variable (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train)
def start := patch 0 (old a d w 0)
def follows := ∀ t, run hostRule (2*t) (old a d w 0) = old a d w t

theorem through (steps : follows a d w) (t : Nat) (init : before (station a) t) :
    run hostRule (2*t) (start a d w) = patch t (old a d w t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have earlier : before (station a) t := fun q h => Nat.le_of_succ_le (init q h)
    have h : run hostRule 2 (old a d w t) = old a d w (t+1) := by
      rw [←steps (t+1),←steps t,Nat.mul_succ]
      exact (iter_add _ _ _ _).symm
    rw [Nat.mul_succ,show run hostRule (2*t+2) (start a d w) =
        run hostRule 2 (run hostRule (2*t) (start a d w)) from iter_add _ _ _ _,ih earlier]
    funext x y
    by_cases localCell : window 2 x y
    · rw [clear a d w 2 (t+1) init (.inl rfl) x y localCell,←step_idle]
      apply light2
      exact fun i j near => clear a d w 4 t earlier (.inr ⟨rfl,init⟩) i j
        (bigger 2 _ _ _ _ localCell near)
    · have far (i j : Int) (hij : Close 2 (x,y) (i,j)) : ¬window 0 i j :=
        fun e => localCell (bigger 0 i j x y e (by simp only [Close] at *; omega))
      conv => rhs; rw [patch,if_neg (far x y (by simp only [Close]; omega)),←h]
      apply light2
      intro i j dist
      rw [patch,if_neg (far i j dist)]

/-- The observed site remains dark through the first nominal entry and
one tick beyond, and indefinitely if no packet comes. -/
theorem dark_until (steps : follows a d w) (t : Nat) (pre : before (station a) (t/2)) :
    run hostRule t (start a d w) aim.1 aim.2 = false := by
  let u := t/2
  let v := t%2
  have splitT : t = 2*u+v := by unfold u v; omega
  have hv : v=0 ∨ v=1 := by unfold v; omega
  have dark : run hostRule v (idle u) aim.1 aim.2 = false := by
    rcases hv with e|e
    · rw [e]; exact (quiet u).1
    · rw [e]; exact (quiet u).2
  rw [splitT,show run hostRule (2*u+v) (start a d w) =
      run hostRule v (run hostRule (2*u) (start a d w)) from iter_add _ _ _ _,
      through a d w steps u pre,←dark]
  apply cone
  intro x y here
  apply clear a d w 2 u pre (.inl rfl)
  simp only [Close,aim,window] at here ⊢
  split at here <;> split <;> omega

/-- The first hit is exactly ten ticks after the first nominal entry. -/
theorem first_hit (steps : follows a d w) (q : Nat) (yes : (station a).a q = true)
    (first : before (station a) (atSlot (station a) q)) :
    let t := 2*atSlot (station a) q+10
    run hostRule t (start a d w) aim.1 aim.2 = true ∧
    ∀ k, k < t → run hostRule k (start a d w) aim.1 aim.2 = false := by
  let u := atSlot (station a) q
  have after (j : Nat) (le : j ≤ 10) :
      run hostRule (2*u+j) (start a d w) aim.1 aim.2 = decide (j=10) := by
    rw [show run hostRule (2*u+j) (start a d w) =
        run hostRule j (run hostRule (2*u) (start a d w)) from iter_add _ _ _ _,
        through a d w steps u first,←impact_trace j le]
    apply cone
    intro x y close
    exact patch_at a d w q yes x y (by simp only [Close,aim] at close ⊢; split at close <;> omega)
  refine ⟨after 10 (by decide), ?_⟩
  intro k lt
  change k < 2*u+10 at lt
  by_cases early : k < 2*u
  · exact dark_until a d w steps k (fun i on => Nat.le_trans (show k/2 ≤ u by omega) (first i on))
  · have h := after (k-2*u) (by omega)
    rwa [show 2*u+(k-2*u)=k by omega,decide_eq_false (by omega)] at h

theorem detects (steps : follows a d w) :
    (∃ q, (station a).a q = true) ↔
    (∃ t, run hostRule t (start a d w) aim.1 aim.2 = true) := by
  constructor
  · rintro ⟨q,hq⟩
    apply Classical.byContradiction
    intro silent
    have h (t : Nat) : before (station a) t := by
      induction t with
      | zero => exact fun _ _ => Nat.zero_le _
      | succ t ih =>
        intro j on
        rcases Nat.eq_or_lt_of_le (ih j on) with eq|lt
        · subst t
          exact (silent ⟨_,(first_hit a d w steps j on ih).1⟩).elim
        · exact lt
    exact Nat.not_succ_le_self _ (h (atSlot (station a) q + 1) q hq)
  · rintro ⟨t,h⟩
    apply Classical.byContradiction
    intro absent
    rw [dark_until a d w steps t (fun q on => (absent ⟨q,on⟩).elim)] at h
    contradiction

#print axioms detects
end CA.AnyTick
