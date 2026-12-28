import Reduction

/-! Cook's word test for Theorem D. -/
namespace CA.Weak

private theorem colors (v b c : Bool) : (v ^^ b) = (v ^^ c) ↔ b = c := by
  cases v <;> cases b <;> cases c <;> decide

theorem circuit {r : Rule} {W H G d : Nat} {s : Int} {p : Nat} {v : Bool}
    (cook : Cook) (delay : d < G) (h : RunsRule110With r W H G d s p v) : Universal r := by
  obtain ⟨hw,hh,_,_,z,pic,per,bg,read⟩ := h
  let u : Stamp := ⟨W,H,by omega,by omega,true,.tower,1,by decide,fun _ b _ _ x y => pic b x y⟩
  let a : Test := ⟨p,(H:Int)-1,-(W:Int),W*s,-(H:Int),G,d,delay,14,
    fun j => -(W:Int)*j.val,fun j => v ^^ word j⟩
  apply of_cook cook u a
  intro row
  have layout := tower_layout hw hh pic per bg row
  rw [layout]
  have pos (i : Int) (k : Nat) (j : Fin 14) :
      a.x+a.dx*i+a.sx*k+a.offset j = (W:Int)*(s*k-(i+j.val))+p := by
    simp only [a,Int.mul_sub,Int.mul_add,Int.neg_mul,Int.mul_assoc]
    omega
  have height (k : Nat) : a.y+a.sy*k = (H:Int)-1-H*k := by
    simp only [a,Int.neg_mul,Int.sub_eq_add_neg]
  unfold Test.hit occurs
  simp only [pos,height,show a.g = G from rfl,show a.d = d from rfl,read]
  change _ ↔ ∃ (k : Nat) (i : Int), ∀ j : Fin 14,
    (v ^^ iter rule110 k row (i+j.val)) = (v ^^ word j)
  simp only [colors]

end CA.Weak
