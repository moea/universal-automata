import Reduction
import Universal.Plane

/-! The same fourteen source bits work for both Theorems A and D. -/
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
  let u : Stamp := ⟨W,H,by omega,by omega,true,.tower,fun b x y => pic b x y⟩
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

/-- Run Rule 110 separately on every horizontal line. -/
def bit (b : Bool) : Fin 2 := if b then 1 else 0

def horizontal : Automaton (Fin 2) :=
  VN fun o w e _ _ => bit ((110 : Nat).testBit (4*w.val+2*o.val+e.val))

def rows (a : Int → Bool) : Config (Fin 2) := fun x _ => bit (a x)

theorem horizontal_step (a : Int → Bool) : horizontal.step (rows a) = rows (rule110 a) := by
  funext x y
  unfold horizontal
  rw [VN_step]
  simp only [rows,rule110]
  cases a (x-1) <;> cases a x <;> cases a (x+1) <;> rfl

/-- A single pixel distinguishes the two blocks. Hence fourteen pixels
suffice, even in an arbitrarily large intrinsic simulation. -/
theorem intrinsic {r : Rule} (cook : Cook) (h : IntrinsicallyUniversal r.ca) : Universal r := by
  obtain ⟨w,g,f,hw,hg,inj,step⟩ := h 2 horizontal
  have pixel : ∃ x y, 0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ y < w ∧ f (bit false) x y ≠ f (bit true) x y := by
    apply Classical.byContradiction
    intro bad
    apply (show bit false ≠ bit true by decide)
    apply inj
    intro x y hx hX hy hY
    exact Classical.byContradiction fun ne => bad ⟨x,y,hx,hX,hy,hY,ne⟩
  obtain ⟨x,y,hx,hX,hy,hY,diff⟩ := pixel
  let u : Stamp := ⟨w,w,hw,hw,false,.repeatAll,fun b i j => f (bit b) i j⟩
  let a : Test := ⟨x,y,w,0,0,g,0,hg,14,fun j => w*j.val,fun j => f (bit (word j)) x y⟩
  have sim (k : Nat) (row : Int → Bool) :
      iter r.ca.step (g*k) (u.paint row) = u.paint (iter rule110 k row) := by
    induction k generalizing row with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_comm,iter_add]
      change iter _ _ (iter _ g (enc w f (rows row))) = _
      rw [step,horizontal_step]
      exact ih _
  have obs (row : Int → Bool) (i : Int) (j : Fin 14) :
      u.paint row (x+w*i+w*j.val) y = f (bit (row (i+j.val))) x y := by
    rw [Int.add_assoc,← Int.mul_add]
    simp only [Stamp.paint,u,level,residue,Bool.false_eq_true,ite_false,
      Int.add_mul_ediv_left _ _ (Int.ne_of_gt hw),Int.ediv_eq_zero_of_lt hx hX,
      Int.zero_add,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hx hX,Int.emod_eq_of_lt hy hY]
  have decode (b c : Bool) : f (bit b) x y = f (bit c) x y ↔ b = c := by
    cases b <;> cases c <;> simp [diff,Ne.symm diff]
  apply of_cook cook u a
  intro row
  simp only [occurs,Test.hit,a,Nat.add_zero,Int.zero_mul,Int.add_zero,sim,obs,decode]

end CA.Weak
