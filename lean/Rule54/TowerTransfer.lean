import Climb54
import QueueTransfer

/-! Rule 54 towers and the fixed three-cell halting detector. -/
namespace CA.Weak
open Rule54 Rule54Lean Detector CA.Strip54

/-- The periodic part of a tower fits in the first H rows of a stamp. -/
private theorem repeatAbove {h : Int} (hh : 0 < h) (f : Int → Bool)
    (per : ∀ y, y < h → f (y-h) = f y) (y : Int) (hy : y < h) :
    f (y%h) = f y := by
  by_cases lo : 0 ≤ y
  · rw [Int.emod_eq_of_lt lo hy]
  · have p := repeatAbove hh f per (y+h) (by omega)
    rw [Int.add_emod_right] at p
    rw [p, ←per (y+h) (by omega), Int.add_sub_cancel]
termination_by (-y).toNat
decreasing_by omega

/-- After four logical generations the observation grid rises by four
blocks and moves horizontally by four times the one-generation drift.
Its three offsets point left because the tower reverses the source row. -/
theorem circuit54 {r : Rule} {W H G d : Nat} {s : Int} {p : Nat} {v : Bool}
    (delay : d < G * 4) (h : RunsRule54With r W H G d s p v) : Universal r := by
  obtain ⟨hw,hh,_,_,z,pic,per,bg,read⟩ := h
  let u : Stamp := ⟨W,H,by omega,by omega,true,.tower,1,by decide,fun _ b _ _ x y => pic b x y⟩
  let a : Test := ⟨p-W*point 0,(H:Int)-1,W*stride,W*s*4,-(H:Int)*4,G*4,d,delay,3,
    fun j => -(W:Int)*gap j,fun _ => v⟩
  have layout (row : Int → Bool) : u.paint row = fun x y => pic (row (-(x/W))) (x%W) y := by
    funext x y
    simp only [Stamp.paint,u,level,residue,ite_true]
    split
    · rename_i hy
      apply repeatAbove (by omega) _ _ _ hy
      intro i hi
      have h1 := per (x%W) i hi
      have h2 := per (x%W) (i-H) (by omega)
      cases row (-(x/W)) <;> simp only [h1.1,h1.2,h2.1]
    · split
      · rfl
      · rw [bg _ _ (2*(H:Int)) (by omega),bg _ _ _ (by omega)]
  have pos (i : Int) (k : Nat) (j : Fin 3) :
      a.x+a.dx*i+a.sx*k+a.offset j = (W:Int)*(s*((4*k : Nat) : Int)-(point i+gap j))+p := by
    have e : point i = point 0 - i*stride := grid_affine i
    rw [e,Int.mul_comm i stride]
    simp only [a,Int.natCast_mul,show ((4 : Nat) : Int) = 4 from rfl,
      Int.mul_sub,Int.mul_add,Int.neg_mul,Int.mul_assoc]
    omega
  have height (k : Nat) : a.y+a.sy*k = (H:Int)-1-H*((4*k : Nat) : Int) := by
    simp only [a,Int.natCast_mul,show ((4 : Nat) : Int) = 4 from rfl,
      Int.mul_assoc,Int.neg_mul,Int.sub_eq_add_neg]
  have observed (b : Bool) : (v ^^ b) = v ↔ b = false := by
    cases v <;> cases b <;> decide
  have same54 (t : Nat) (row : Int → Bool) : iter CA.rule54 t row = steps t row :=
    Detector.same t row
  have hit (row : Int → Bool) :
      a.hit r (u.paint row) ↔ ∃ (t : Nat) (i : Int), three (steps (4*t) row) (point i) := by
    simp only [Test.hit,layout,pos,height,show a.g = G * 4 from rfl,
      show a.d = d from rfl,show a.color = (fun _ => v) from rfl,
      Nat.mul_assoc G 4,read,observed,same54]
    constructor
    · rintro ⟨t,i,q⟩
      exact ⟨t,i,by simpa only [show gap 0 = 0 from rfl,Int.add_zero] using q 0,q 1,q 2⟩
    · rintro ⟨t,i,b,c,e⟩
      refine ⟨t,i,?_⟩
      intro j
      change Fin 3 at j
      have eq : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases eq with rfl|rfl|rfl
      · simpa only [show gap 0 = 0 from rfl,Int.add_zero] using b
      · exact c
      · exact e
  apply of_queue u a
  intro z
  rw [hit]
  refine (rule54_fixed_grid z.machine (z.state,z.tape)).trans ?_
  simp only [compiled,same_cycle,Stations.bit,Layout.bit,point]

end CA.Weak
