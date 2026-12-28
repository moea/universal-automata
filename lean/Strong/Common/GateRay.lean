import GatePadded
import HCross
/-! Exact superposition spacing on the unbounded incident rays. -/
namespace CA.Gate

inductive RayDir where
  | se | nw | ne | sw | parked
  deriving DecidableEq

def RayDir.proj : RayDir → Point → Int
  | .se, p => p.1+p.2
  | .nw, p => -p.1-p.2
  | .ne, p => p.1-p.2
  | .sw, p => -p.1+p.2
  | .parked, _ => 0

def RayDir.step : RayDir → Point → Nat → Point
  | .se, p, n => (p.1+n,p.2+n)
  | .nw, p, n => (p.1-n,p.2-n)
  | .ne, p, n => (p.1+n,p.2-n)
  | .sw, p, n => (p.1-n,p.2+n)
  | .parked,p,_ => p

structure Arm where
  dir : RayDir
  sites : Sites

def Arm.atStep (a : Arm) (n : Nat) : Sites :=
  a.sites.map fun p => a.dir.step p n

def parked (z : Sites) : Arm := ⟨.parked,z⟩

theorem at_parked (z : Sites) (n : Nat) : (parked z).atStep n = z := by
  simp [parked,Arm.atStep,RayDir.step]

def clears (a b : Arm) : Bool :=
  decide (a.dir ≠ b.dir) && a.sites.all (fun p => b.sites.all (fun q =>
    decide (a.dir.proj q + 4 < a.dir.proj p)))

theorem clear_ray (a b : Arm) (h : clears a b = true) (k l : Nat) :
    Separate (a.atStep k) (b.atStep l) := by
  intro p hp q hq
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
  simp only [clears,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have g := h.2 u hu v hv
  have e := h.1
  cases d : a.dir <;> cases f : b.dir <;>
    simp [d,f,RayDir.step,RayDir.proj,Close] at e g ⊢ <;> omega

def ready (rest : Sites) (a b : Arm) :=
  clears a (parked rest) && clears b (parked rest) && clears a b

def Isolated (rest : Sites) (a b : Arm) : Prop :=
  ∀ k l, Separate (a.atStep k) rest ∧ Separate (b.atStep l) rest ∧
         Separate (a.atStep k) (b.atStep l)

theorem safe_rays (rest : Sites) (a b : Arm) (h : ready rest a b = true) :
    Isolated rest a b := by
  intro k l
  simp only [ready,Bool.and_eq_true] at h
  refine ⟨?_,?_,clear_ray a b h.2 k l⟩
  · simpa only [at_parked] using clear_ray _ _ h.1.1 k 0
  · simpa only [at_parked] using clear_ray _ _ h.1.2 l 0

theorem ray_union (r : Nat) (hr : r ∈ [453,461]) (s : Sites) (a b : Arm)
    (h : Isolated s a b) (k l : Nat) (x y : Int) :
    run r 2 (draw (a.atStep k ++ b.atStep l ++ s)) x y =
      (run r 2 (draw (a.atStep k)) x y || run r 2 (draw (b.atStep l)) x y ||
       run r 2 (draw s) x y) := by
  obtain ⟨ha,hb,hab⟩ := h k l
  have both : Separate (a.atStep k ++ b.atStep l) s := by
    intro u hu
    exact (List.mem_append.mp hu).elim (ha u) (hb u)
  rw [superpose2 r hr _ _ both,superpose2 r hr _ _ hab]

#print axioms safe_rays
#print axioms ray_union
end CA.Gate
