import Reduction

/-! Cook's word test for Theorem D. -/
namespace CA.Weak

private theorem colors (v b c : Bool) : (v ^^ b) = (v ^^ c) ↔ b = c := by
  cases v <;> cases b <;> cases c <;> decide

/-- Theorem D's two infinite pictures reduce to two finite tables.
All rows above the caps repeat the final H rows before them. -/
private theorem tower_rows {h : Int} (hh : 0 < h) (f : Int → Bool)
    (per : ∀ y, y < h → f (y-h) = f y) (y : Int) (hy : y < h) :
    f (y%h) = f y := by
  by_cases lo : 0 ≤ y
  · rw [Int.emod_eq_of_lt lo hy]
  · have p := tower_rows hh f per (y+h) (by omega)
    rw [Int.add_emod_right] at p
    rw [p, ←per (y+h) (by omega), Int.add_sub_cancel]
termination_by (-y).toNat
decreasing_by omega

theorem circuit {r : Rule} {W H G d : Nat} {s : Int} {p : Nat} {v : Bool}
    (cook : Cook) (delay : d < G) (h : RunsRule110With r W H G d s p v) : Universal r := by
  obtain ⟨hw,hh,_,_,z,pic,per,bg,read⟩ := h
  let u : Stamp := ⟨W,H,by omega,by omega,true,.tower,1,by decide,fun _ b _ _ x y => pic b x y⟩
  let a : Test := ⟨p,(H:Int)-1,-(W:Int),W*s,-(H:Int),G,d,delay,14,
    fun j => -(W:Int)*j.val,fun j => v ^^ word j⟩
  apply of_cook cook u a
  intro row
  have layout : u.paint row = fun x y => pic (row (-(x/W))) (x%W) y := by
    funext x y
    simp only [Stamp.paint,u,level,residue,ite_true]
    split
    · rename_i hy
      apply tower_rows (by omega) _ _ _ hy
      intro i hi
      have h1 := per (x%W) i hi
      have h2 := per (x%W) (i-H) (by omega)
      cases row (-(x/W)) <;> simp only [h1.1,h1.2,h2.1]
    · split
      · rfl
      · rw [bg _ _ (2*(H:Int)) (by omega),bg _ _ _ (by omega)]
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
