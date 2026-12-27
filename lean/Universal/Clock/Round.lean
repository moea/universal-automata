/- At a return to the register joins even the physical spare bits have disappeared. -/
import Universal.Clock.Flow
namespace CA.Clock
open FourStreets
set_option maxHeartbeats 1500000
variable {n : Int} {N : Net n} {g : Plan} {A : Active} {c : Config (Tile Part)}
def plain (c : Config (Tile Part)) : Config Bits := fun x y => ((c x y).h,(c x y).v)
def Final (N : Net n) (A : Active) (g : Plan) :=
  ∀ x y b, received N A (x,y) b → g x y = .join

theorem incoming (hn : 0 < n) (hh : erase (program N g) c = launch N A) (x y : Int) :
    let u := erase (program N g) (iter (streetStep out) ((delay n).toNat-1) c)
    Valid (program N g) c →
    ((u (prev x y) y).1,(u x (prev y x)).2) = bits (received N A (x,y)) := by
  dsimp only
  intro hv
  have pos : 0 < delay n := by unfold delay side; omega
  have run (k : Nat) (hk : (k : Int) < delay n) :
      iter (advance (program N g)) k (launch N A) = flying N A k := by
    induction k with
    | zero => exact start_eq _ _
    | succ k ih =>
      rw [iter_last,ih (by omega),Int.natCast_succ]
      exact transit _ _ _ (by omega) (by omega)
  rw [(propagation (sparse N g) hv _).2,hh,run _ (by omega),← end_eq]
  let t : Int := ((delay n).toNat-1 : Nat)
  change bits (fun b => Lit N A t Outlet (back (x,y) b) b) = _
  apply bits_eq
  intro b
  have d : t+1 = delay n := by unfold t; omega
  simpa only [d] using (arrives (q := (x,y)) (N := N) (A := A) (b := b)
    (by omega : 0 ≤ t) (by omega))

theorem finish_point (hc : Valid (program N g) c) (f : Final N A g) (x y : Int)
    (i : let u := erase (program N g) c
         ((u (prev x y) y).1,(u x (prev y x)).2) = bits (received N A (x,y))) :
    plain (streetStep out c) x y = erase (program N g) (streetStep out c) x y := by
  let P := program N g
  have clean_regular (k : Gate) (a h v : Bool) (h1 : k ≠ .test) (h2 : k ≠ .bend) :
      (h,v) = clean k a h v := by cases k <;> cases a <;> first | contradiction | rfl
  by_cases k : P x y = .test ∨ P x y = .bend
  · have none : ∀ b, ¬ received N A (x,y) b := by
      intro b r
      have j : P x y = .join := by simp [P,program,receive_node r,f x y b r]
      grind
    have a : trashH P x y = false := by
      cases e : trashH P x y
      · rfl
      have := (isoH (sparse N g) e).2.2
      change P x y = _ at this; grind
    have b : trashV P x y = false := by
      cases e : trashV P x y
      · rfl
      have := (isoV (sparse N g) e).2.2
      change P x y = _ at this; grind
    change ((!trashH P x y && (c (prev x y) y).h),(!trashV P x y && (c x (prev y x)).v)) = _ at i
    rw [blank none,a,b] at i
    simp at i
    have st : streetStep out c x y =
        tileOut out (even x y) (hardware P x y) (c (prev x y) y).h (c x (prev y x)).v := by
      unfold streetStep even prev; rw [(hc x y).1]; split <;> split <;> rfl
    change plain _ x y = erase P _ x y
    unfold plain erase; rw [st,i.1,i.2]
    simp only [hardware,a,b,Bool.false_eq_true,ite_false]
    rcases k with k|k <;> rw [k] <;> cases even x y <;> rfl
  · exact clean_regular _ _ _ _ (fun e => k (.inl e)) (fun e => k (.inr e))

theorem finish (hn : 0 < n) (hc : Valid (program N g) c)
    (hh : erase (program N g) c = launch N A) (f : Final N A g) :
    plain (iter (streetStep out) (delay n).toNat c) = collect N A g := by
  have eq := (propagation (sparse N g) hc (delay n).toNat).2
  rw [hh,delivery hn] at eq
  rw [← eq]
  have pos : 0 < delay n := by unfold delay side; omega
  have st : iter (streetStep out) (delay n).toNat c =
      streetStep out (iter (streetStep out) ((delay n).toNat-1) c) := by
    rw [← iter_last (streetStep out),Nat.sub_add_cancel (by omega)]
  rw [st]; funext x y
  exact finish_point (propagation (sparse N g) hc _).1 f x y (incoming hn hh x y hc)

-- h is the number of intermediate layers. The return to the registers adds one.
structure Cycle (N : Net n) (g : Plan) (h : Nat) (source target : Config Bits) : Prop where
  exists_run : ∃ a : Nat → Active, launch N (a 0) = source ∧
    (∀ i, i < h → collect N (a i) g = launch N (a (i+1))) ∧
    collect N (a h) g = target ∧ Final N (a h) g

theorem cycle_run {h : Nat} {v : Config Bits}
    (hn : 0 < n) (hc : Valid (program N g) c)
    (r : Cycle N g h (erase (program N g) c) v) :
    plain (iter (streetStep out) ((delay n).toNat * (h+1)) c) = v := by
  obtain ⟨a,init,next,last,fin⟩ := r.exists_run
  have run (i : Nat) (hi : i ≤ h) :
      iter (advance (program N g)) ((delay n).toNat * i) (erase (program N g) c) = launch N (a i) := by
    induction i with
    | zero => exact init.symm
    | succ i ih =>
      rw [Nat.mul_succ, iter_add, ih (by omega), delivery hn,next i (by omega)]
  rw [Nat.mul_succ,iter_add,← last]
  have w := propagation (sparse N g) hc ((delay n).toNat * h)
  exact finish hn w.1 (w.2.trans (run h (by omega))) fin

#print axioms cycle_run
end CA.Clock
