import GateGuard
import PortMove

/-! Clearances to loader columns and memory banks. The launch line of
a loader can overlap its first trip only geometrically. The following
pulse is absent from the handoff neighborhood whenever that trip moves. -/
namespace CA.Gate.Node.Guard
open Assembly Fabric Fabric.Path Echo.Port.Cross.Layout
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

theorem outside (p : Part 453)
    (h : ∀ t x y, front p t x y = true → x-y < -600 ∨ x-y > 600) : Protects p := by
  constructor
  · intro a i t x y gate u v other overlap
    rw [Row.scene] at gate
    have sc := ((Row.cell i).station a.s).bound _ _ _ gate
    have site := center a i
    have far := h t u v other
    simp only [Close] at sc overlap
    omega
  · intro t
    cases e : front p t 0 0 with
    | false => rfl
    | true =>
      have := h _ _ _ e
      omega

def delta : Int := (translate 1).1 - (translate 1).2
theorem translation : delta = 200*2^132+206 := by decide +kernel

def firstY : Int := delta + 2*Loader.row

theorem memory_guard (d : Traffic) (i : Index) :
    Protects (moved (translate 1) d i 453 (by decide)) := by
  apply outside
  intro t x y hit
  have e := translated_bound _ _ _ _ _ _ _ _ hit
  change delta+2*height i-268 ≤ x-y ∧ x-y ≤ delta+2*height i+268 at e
  rw [translation] at e
  unfold height at e
  omega

def load (j : Loader.Index) (b : Loader.Train) :=
  Loader.source 453 (by decide) (Loader.anchor (translate 1) j) b

theorem upper (j : Loader.Index) (b : Loader.Train) (t : Nat) (x y : Int)
    (h : front (load j b) t x y = true) : x-y ≤ firstY+6 :=
  (Loader.extent _ _ _ _ _ _ _ _ h).2.2

theorem loader_guard (j : Loader.Index) (b : Loader.Train) : Protects (load j b) := by
  apply outside
  intro t x y e
  have h := upper _ _ _ _ _ e
  unfold firstY Loader.row at h
  rw [translation] at h
  omega

theorem previous (j : Loader.Index) (b : Loader.Train) (t : Nat) (x y : Int)
    (h : front (load j b) t x y = true)
    (early : age 16 t + 32 ≤ Fabric.Q) : x-y ≤ firstY-32 := by
  unfold load at h
  rw [Loader.front,Loader.body,components] at h
  obtain ⟨q,_,lit⟩ := h
  have a := Loader.flight_bounds _ _ _ _ _ _ lit
  have before := a.1
  have far : t+32 ≤ Loader.due q := by
    unfold Loader.due at *
    unfold age elapsed Fabric.Q at *
    omega
  have bound := a.2.2.2.2
  simp only [Loader.anchor] at bound
  unfold firstY delta
  omega

def above (a : Anchor) (c : Code) : Bool :=
  let b := (region a c).b
  if b > firstY + 10 then true
  else match c with
    | .line n => decide (a.g=16 ∧ n+32 ≤ Fabric.Q ∧ firstY-12 ≤ b)
    | _ => false

theorem lower (a : Anchor) (bits : Nat → Bool) (c : Code)
    (h : c.ok=true) (ok : above a c = true) (t : Nat) (u v : Int)
    (hit : front (make a bits c h).part t u v = true) :
    firstY+10 < u-v ∨ (age 16 t + 32 ≤ Fabric.Q ∧ firstY-12 ≤ u-v) := by
  have bound : (region a c).b ≤ u-v := (within a bits c h t (u,v) hit).2.2.1
  by_cases cond : (region a c).b > firstY+10
  · left; omega
  · simp only [above,cond,ite_false] at ok
    right
    cases c with
    | pack d => exact False.elim (Bool.false_ne_true ok)
    | turn s z => exact False.elim (Bool.false_ne_true ok)
    | line n =>
      have pass : a.g=16 ∧ n+32 ≤ Fabric.Q ∧ firstY-12 ≤ (region a (.line n)).b :=
        of_decide_eq_true ok
      have moved := (straight a bits n h t (u,v) hit).1
      rw [pass.1] at moved
      omega

theorem launch (a : Anchor) (bits : Nat → Bool) (c : Code)
    (h : c.ok=true) (ok : above a c = true) (j : Loader.Index) (b : Loader.Train) :
    Apart (load j b) (make a bits c h).part := by
  intro t x y packet u v trip overlap
  simp only [Close] at overlap
  rcases lower a bits c h ok t u v trip with far|⟨early,lo⟩
  · have := upper _ _ _ _ _ packet
    omega
  · have := previous _ _ _ _ _ packet early
    omega

def trace : Anchor → List Code → Bool
  | _, [] => true
  | a, c::cs => above a c && trace (advance a c) cs

def clear (s : Span) := trace s.start s.code

theorem launched (a : Anchor) (bits : Nat → Bool) (r : Nat)
    (cs : List Code) (h : admissible r cs = true) (ok : trace a cs = true)
    (v : Trip) (hv : v ∈ compile a bits r cs h) (j : Loader.Index) (b : Loader.Train) :
    Apart (load j b) v.part := by
  induction cs generalizing a r with
  | nil => simp [compile] at hv
  | cons c cs ih =>
    simp only [trace,Bool.and_eq_true] at ok
    rw [compile,List.mem_cons] at hv
    rcases hv with rfl|tail
    · exact launch _ _ _ _ ok.1 _ _
    · exact ih _ _ _ ok.2 tail

theorem ready (s : Span) (h : s.check=true) (ok : clear s = true)
    (bits : Nat → Bool) (v : Trip) (hv : v ∈ s.trips h bits)
    (j : Loader.Index) (b : Loader.Train) : Apart (load j b) v.part :=
  launched _ _ _ _ _ ok _ hv _ _

#print axioms memory_guard
#print axioms loader_guard
#print axioms ready
end CA.Gate.Node.Guard
