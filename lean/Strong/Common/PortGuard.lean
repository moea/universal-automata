import Host
import PortMove
import GateGuard

/-! Verify short physical trips against every bank for every epoch.
Any trip near a memory must stay outside the storage diagonal, and
can approach the memory strip only between its active crossing windows. -/
namespace CA.Echo.Port.Cross.Layout.Guard
open CA.Fabric CA.Fabric.Path
open CA.Gate (Point)
open CA.Gate.Node (translate)
open CA.Gate.Node.Guard (Box region within straight)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

def center (i : Index) : Int := (translate 1).1-(translate 1).2+2*height i

def disjoint (g n : Nat) (w : Cross.Wire) :=
  decide (g+n≤w.t ∨ w.t+256≤g)

def between (i : Index) (g : Nat) : Code → Bool
  | .line n =>
    let u := (g+112)%period
    decide (256≤u ∧ u+n≤period) && (routes i).all (disjoint u n)
  | _ => false

def avoids (i : Index) (b : Box) (g : Nat) (c : Code) : Bool :=
  if b.t < center i-272 ∨ center i+272 < b.b then true
  else decide (b.t < center i-4 ∨ center i+4 < b.b) && between i g c

def inspect (a : Anchor) (c : Code) : Bool :=
  let b := region a c
  if b.t < center 0 - 272 then true
  else (List.finRange 9).all fun i => avoids i b a.g c

def loop : Anchor → List Code → Bool
  | _, [] => true
  | a, c::cs => inspect a c && loop (Path.advance a c) cs

def pass (s : Span) := loop s.start s.code

theorem lower : ∀ i : Index, center 0 ≤ center i := by decide +kernel

theorem looked (a : Anchor) (c : Code) (i : Index) (ok : inspect a c = true) :
    avoids i (region a c) a.g c = true := by
  simp only [inspect] at ok
  split at ok
  · rename_i early
    have le := lower i
    unfold avoids
    split
    · rfl
    omega
  exact List.all_eq_true.mp ok i ((by decide +kernel : ∀ i : Index, i ∈ List.finRange 9) i)

theorem unoccupied (i : Index) (a : Anchor) (bits : Nat → Bool) (c : Code)
    (h : c.ok=true) (t : Nat) (z : Point)
    (hit : Fabric.front (make a bits c h).part t z.1 z.2=true)
    (ok : between i a.g c = true) :
    256 ≤ phase t ∧ ∀ w ∈ routes i, liveAt (phase t-128) w = false := by
  cases c with
  | pack d => exact False.elim (Bool.false_ne_true ok)
  | turn s u => exact False.elim (Bool.false_ne_true ok)
  | line n =>
    simp only [between,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    have frame := (straight a bits n h t z hit).1
    let u := (a.g+112)%period
    have mid : 256≤u ∧ u+n≤period := ok.1
    have bounds : u ≤ phase t ∧ phase t < u+n := by
      unfold u phase period Fabric.age Fabric.elapsed Fabric.Q at *
      omega
    refine ⟨by omega,?_⟩
    intro w hw
    have far : u+n≤w.t ∨ w.t+256≤u := of_decide_eq_true (ok.2 w hw)
    exact decide_eq_false (by omega)

def Protects (v : Trip) :=
  ∀ d : Traffic, ∀ i : Index, Fabric.Apart (moved (translate 1) d i hostRule (by decide)) v.part

theorem valid (a : Anchor) (bits : Nat → Bool) (c : Code) (h : c.ok=true)
    (ok : inspect a c = true) : Protects (make a bits c h) := by
  intro d i
  apply translated_clear
  intro t x y hit
  have g := Gate.Node.Guard.within a bits c h t (x,y) hit
  have b := looked a c i ok
  simp only [Box.has] at g
  unfold avoids at b
  split at b
  · rename_i far
    unfold center at far
    unfold Free
    omega
  simp only [Bool.and_eq_true,decide_eq_true_eq] at b
  obtain ⟨mid,off⟩ := unoccupied i a bits c h t (x,y) hit b.2
  have sep := b.1
  unfold center at sep
  refine .inr (.inr ⟨by omega,?_⟩)
  simp only [show ¬phase t < 256 by omega,ite_false]
  intro w hw hw'
  rw [off w hw] at hw'
  contradiction

theorem compile_protected (a : Anchor) (bits : Nat → Bool) (r : Nat)
    (cs : List Code) (h : admissible r cs = true) (ok : loop a cs = true)
    (v : Trip) (hv : v ∈ compile a bits r cs h) : Protects v := by
  induction cs generalizing a r with
  | nil => simp [compile] at hv
  | cons c cs ih =>
    simp only [loop,Bool.and_eq_true] at ok
    rw [compile,List.mem_cons] at hv
    rcases hv with rfl|tail
    · exact valid _ _ _ _ ok.1
    · exact ih _ _ _ ok.2 tail

theorem safe (s : Span) (h : s.check=true) (ok : pass s = true)
    (bits : Nat → Bool) (v : Trip) (hv : v ∈ s.trips h bits) : Protects v :=
  compile_protected _ _ _ _ _ ok _ hv

#print axioms unoccupied
#print axioms safe
end CA.Echo.Port.Cross.Layout.Guard
