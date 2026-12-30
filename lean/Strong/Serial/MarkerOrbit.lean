import MarkerGeometry
import MarkerImpact
import MarkerSupport

/-! Add one distant terminal to the patched single-diagonal installation.
We track the two separate orbits only through the first possible hit.
No global property of the computer after that time is required. -/
namespace CA.SerialLine.Planar.Marked
open Gate Gate.Node Gate.Node.System AnyTick MarkerGeometry
open Rule54Lean Tag SourceMachine
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-- A reference bound independent of both machine and tape. -/
structure Clearance (B L : Int) : Prop where
  big : 100 ≤ B
  gap : 10*(B+20) < L
  odd : L%2 = 1
  bound : ∀ a d w t x y, old a d w t x y = true → Outer B 1 x y

theorem available : ∃ D : Int, ∀ L : Int, D < L → L%2=1 → ∃ B, Clearance B L := by
  obtain ⟨B,hb,b⟩ := reference_support
  exact ⟨10*(B+20),fun _ gap odd => ⟨B,hb,gap,odd,b⟩⟩

def localMark (k : Nat) := shift (-aim.1) (-aim.2) (draw (Marker.mark k))

def markerSites (L : Int) : Sites :=
  pose (3*L,0) .eye (pose (-aim.1,-aim.2) .eye (Marker.mark 0))

theorem marker_size (L : Int) : (markerSites L).length = 13 := by
  simp only [markerSites,pose,List.length_map]
  decide +kernel

theorem mark_small (k : Nat) (x y : Int) (h : localMark k x y = true) : Small x y := by
  simp only [localMark,shift,Int.sub_neg,draw,decide_eq_true_eq] at h
  have b := Marker.tiny_mark k _ h
  simp only [Small] at *
  omega

theorem mark_step (k : Nat) : run hostRule 2 (localMark k) = localMark (k+1) := by
  rw [localMark,run_shift,Marker.marker_step]; rfl

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)
def computer (k : Nat) := run hostRule (2*k) (draw (anySites M z))
def seedWith (L : Int) := draw (markerSites L ++ anySites M z)
def safeThrough (k : Nat) := before (station (row M z)) (k-5)

theorem computer_eq (k : Nat) (x y : Int) :
    computer M z k x y = run hostRule (2*k)
      (AnyTick.start (row M z) (memory M z) (word M z).train) (x+aim.1) (y+aim.2) := by
  simp only [computer,translated,run_shift,shift,Int.sub_neg]

theorem initial (L : Int) : seedWith M z L = Overlay L (computer M z 0) (localMark 0) := by
  have add (u v : Sites) : draw (u++v) = Assembly.join (draw v) (draw u) := by
    funext x y
    simp [Assembly.join,draw,Bool.or_comm]
  rw [seedWith,add,markerSites,draw_pose,draw_pose]
  rfl

/-- Use the patch invariant five memory steps earlier. During the
remaining ten ticks only the radius-46 diamond can change. -/
theorem outside (k : Nat) (ok : safeThrough M z k) (u v : Int)
    (far : ¬ Close 46 (0,0) (u,v)) :
    run hostRule (2*k) (AnyTick.start (row M z) (memory M z) (word M z).train) u v =
      old (row M z) (memory M z) (word M z).train k u v := by
  have ref := unpatched M z (pins M z)
  have eq := through _ _ _ ref (k-5) ok
  conv => rhs; rw [← ref k]
  have t : 2*k = 2*(k-5) + 2*(k-(k-5)) := by omega
  have step := ref (k-5)
  unfold run at eq step ⊢
  rw [t,iter_add,iter_add,eq,step]
  apply cone
  intro i j near
  rw [patch,if_neg]
  intro win
  have := win.1
  simp only [Close] at far near this
  omega

variable {B L : Int} (cfg : Clearance B L)
include cfg

theorem support (k : Nat) (ok : safeThrough M z k) (x y : Int)
    (hit : computer M z k x y = true) : Outer (B+20) 0 x y := by
  have hb := cfg.big
  rw [computer_eq] at hit
  by_cases close : Close 46 (0,0) (x+aim.1,y+aim.2)
  · simp only [Close,aim] at close
    unfold Outer Strip
    split at close <;> omega
  rw [outside M z k ok _ _ close] at hit
  have b := cfg.bound _ _ _ _ _ _ hit
  simp only [Outer,Strip,aim] at b ⊢
  split at b <;> omega

theorem layered (k : Nat) (ok : safeThrough M z k) :
    run hostRule (2*k) (seedWith M z L) = Overlay L (computer M z k) (localMark k) := by
  induction k with
  | zero => exact initial M z L
  | succ k ih =>
    have early : safeThrough M z k :=
      fun q on => Nat.le_trans (by omega : k-5 ≤ k+1-5) (ok q on)
    rw [Nat.mul_succ, show run hostRule (2*k+2) (seedWith M z L) =
      run hostRule 2 (run hostRule (2*k) (seedWith M z L)) from iter_add _ _ _ _, ih early,
      MarkerGeometry.two (by decide : hostRule ∈ [453,461]) (by have := cfg.big; omega)
        cfg.gap cfg.odd _ _ (support M z cfg k early) (mark_small k), mark_step]
    unfold computer run
    rw [Nat.mul_succ,iter_add]

theorem aligned (k : Nat) (ok : safeThrough M z k) (x y : Int) :
    Match L (run hostRule (2*k) (seedWith M z L)) x y ↔
      computer M z k x y = true ∧ localMark k x y = true := by
  rw [layered M z cfg k ok]
  exact MarkerGeometry.even (by decide : hostRule ∈ [453,461]) (by have := cfg.big; omega)
    cfg.gap cfg.odd _ _ (support M z cfg k ok) (mark_small k) x y

theorem no_odd (k : Nat) (ok : safeThrough M z k) (x y : Int) :
    ¬ Match L (run hostRule (2*k+1) (seedWith M z L)) x y := by
  rw [show run hostRule (2*k+1) (seedWith M z L) =
    run hostRule 1 (run hostRule (2*k) (seedWith M z L)) from iter_add _ _ _ _, layered M z cfg k ok]
  exact MarkerGeometry.odd (by decide : hostRule ∈ [453,461]) (by have := cfg.big; omega)
    cfg.gap cfg.odd _ _ (support M z cfg k ok) (mark_small k) x y

end CA.SerialLine.Planar.Marked
