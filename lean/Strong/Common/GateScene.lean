import GatePlane
/-! Packing finite physical coordinates is an internal proof device.
The public equations use whole-plane Boolean configurations. -/
namespace CA.Gate
open GatePlane
abbrev Point := Int × Int
abbrev Sites := List Point
abbrev Scene := Config Bool
abbrev run (r t : Nat) := iter (Rule.ofNat r).ca.step t
def draw (s : Sites) : Scene := fun x y => decide ((x,y) ∈ s)
def shift (a b : Int) (q : Scene) : Scene := fun x y => q (x-a) (y-b)

theorem run_shift (r t : Nat) (a b : Int) (q : Scene) :
    run r t (shift a b q) = shift a b (run r t q) := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    have h : (host r).ca.step (shift a b q) = shift a b ((host r).ca.step q) := by
      funext x y
      simp only [shift,Rule.step_eq]
      rw [show y-1-b=y-b-1 by omega,show y+1-b=y-b+1 by omega,
          show x-1-a=x-a-1 by omega,show x+1-a=x-a+1 by omega]
    unfold run
    rw [iter,iter,h]
    exact ih _

def fits (p z : Point) : Prop :=
  0 ≤ z.1-p.1+32 ∧ z.1-p.1+32 < 64 ∧ 0 ≤ z.2-p.2+32 ∧ z.2-p.2+32 < 64
instance (p z : Point) : Decidable (fits p z) := by unfold fits; infer_instance
def inside (p : Point) (z : Sites) := z.all (fun q => decide (fits p q))
def index (p z : Point) :=
  (z.2-p.2+32).toNat * 64 + (z.1-p.1+32).toNat

def pack (p : Point) : Sites → Nat
  | [] => 0
  | z::s => (2 ^ index p z) ||| pack p s

theorem membership (p z : Point) (s : Sites) (hs : inside p s = true) (hz : fits p z) :
    (pack p s).testBit (index p z) = true ↔ z ∈ s := by
  induction s with
  | nil => simp [pack]
  | cons a s ih =>
    simp only [inside,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hs
    have eq : index p a = index p z ↔ z = a := by
      refine ⟨fun h => ?_,fun e => by rw [e]⟩
      unfold fits at hs hz
      unfold index at h
      exact Prod.ext (by omega) (by omega)
    simp only [pack,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,eq,ih hs.2,List.mem_cons]

theorem shown (p : Point) (s : Sites) (hs : inside p s = true) :
    draw s = shift (p.1-32) (p.2-32) (pic false (pack p s)) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [draw,shift,pic,GatePlane.fill,Bool.false_eq_true,ite_false,Nat.xor_zero,cellAt,
      decide_eq_true_eq,show x-(p.1-32)=x-p.1+32 by omega,
      show y-(p.2-32)=y-p.2+32 by omega]
  split
  · exact (membership p (x,y) s hs (by assumption)).symm
  · simp only [inside,List.all_eq_true,decide_eq_true_eq] at hs
    exact ⟨fun h => by have := hs (x,y) h; contradiction,fun h => by contradiction⟩

def check (r t : Nat) (c : Point) (s f : Sites) :=
  inside c s && inside c f && valid r (pack c f) t false (pack c s)

theorem checked (r t : Nat) (c : Point) (s f : Sites)
    (hr : r ∈ [453,461]) (hc : check r t c s f = true) :
    run r t (draw s) = draw f := by
  simp only [check,Bool.and_eq_true] at hc
  rw [shown c s hc.1.1,shown c f hc.1.2,run_shift]
  exact congrArg (shift (c.1-32) (c.2-32)) (sound r hr _ _ _ _ hc.2)

#print axioms checked
end CA.Gate
