import Climb54
import QueueTransfer

/-! Rule 54 towers and the fixed three-cell halting detector. -/
namespace CA.Weak
open Rule54 Rule54Lean Detector CA.Strip54

/-- After four logical generations the observation grid rises by four
blocks and moves horizontally by four times the one-generation drift.
Its three offsets point left because the tower reverses the source row. -/
theorem circuit54_three {r : Rule} {W H G d : Nat} {s : Int} {p : Nat} {v : Bool}
    (delay : d < G * 4) (h : RunsRule54With r W H G d s p v) : ThreeGrid r := by
  obtain ⟨hw,hh,_,_,z,pic,per,bg,read⟩ := h
  let u : Stamp := ⟨W,H,by omega,by omega,true,.tower,1,by decide,fun _ b _ _ x y => pic b x y⟩
  let a : Test := ⟨p-W*point 0,(H:Int)-1,W*stride,W*s*4,-(H:Int)*4,G*4,d,delay,3,
    fun j => -(W:Int)*gap j,fun _ => v⟩
  have layout (row : Int → Bool) : u.paint row = fun x y => pic (row (-(x/W))) (x%W) y :=
    tower_layout hw hh pic per bg row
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
    change (∃ (t : Nat) (i : Int), ∀ j : Fin 3, steps (4*t) row (point i + gap j) = false) ↔ _
    simp only [three_probes, show gap 0 = 0 from rfl, Int.add_zero]
    rfl
  apply three_of_queue u a ⟨rfl,gap_injective (-(W:Int)) (by omega)⟩
  intro z
  rw [hit]
  refine (rule54_fixed_grid z.machine (z.state,z.tape)).trans ?_
  simp only [compiled,same_cycle,Stations.bit,Layout.bit,point]

theorem circuit54 {r : Rule} {W H G d : Nat} {s : Int} {p : Nat} {v : Bool}
    (delay : d < G * 4) (h : RunsRule54With r W H G d s p v) : Universal r :=
  (circuit54_three delay h).universal

end CA.Weak
