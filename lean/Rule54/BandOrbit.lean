import Band
import BandTables
import Strip54

/-! From 32 local tables to a finite-height Rule 54 simulation.
Outside the chosen band use the same code on the all-zero source. -/
namespace CA.Band
open Strip54
abbrev Row := Int → Bool

def paint (c : Code) (p : Bool) (a : Row) : Config Bool := fun x y =>
  let i := x / c.width
  c.atPixel p (i % c.period).toNat (a i) (x % c.width).toNat (y % c.height).toNat

def band (c : Code) (p : Bool) (a : Row) :=
  splice (c.cut+1-(c.height:Int)) c.cut (paint c p a) (paint c p (fun _ => false))

def around (a : Row) (i j : Int) :=
  if j < 0 then a (i-1) else if j > 0 then a (i+1) else a i

def piece (c : Code) (p : Bool) (a : Row) (i : Int) : Config Bool := fun x y =>
  c.atPixel p (((i%c.period).toNat + x/(c.width:Int)) % c.period).toNat
    (around a i (x/c.width)) (x % c.width).toNat (y % c.height).toNat

theorem reduce (x : Int) {w : Nat} (h : 0 < w) :
    (x % w).toNat ∈ List.range w ∧ ((x % w).toNat : Int) = x % w := by
  have hw : 0 < (w : Int) := by omega
  have lo := Int.emod_nonneg x (by omega : (w:Int) ≠ 0)
  have hi := Int.emod_lt_of_pos x hw
  exact ⟨List.mem_range.mpr (by omega),Int.toNat_of_nonneg lo⟩

/-- Transport a bounded light cone, allowing a change of origin. -/
theorem localize (r : Rule) (a b : Config Bool) (u v x y : Int) (t : Nat)
    (h : ∀ i j, x-t ≤ i → i ≤ x+t → a (u+i) (v+j) = b i j) :
    iter r.ca.step t a (u+x) (v+y) = iter r.ca.step t b x y := by
  induction t generalizing a b with
  | zero => exact h x y (by omega) (by omega)
  | succ t ih =>
    apply ih
    intro i j le ge
    rw [Rule.step_eq, Rule.step_eq]
    simp only [Int.add_assoc, Int.add_sub_assoc]
    congr 1 <;> apply h <;> omega

variable {c : Code} {n : Nat} (hc : good c) (hn : n ∈ c.hosts)
include hc in
theorem align (p : Bool) (a : Row) (x y : Int) (r : Rule) (t : Nat) (ht : t ≤ c.width) :
    iter r.ca.step t (paint c p a) x y =
      iter r.ca.step t (piece c p a (x/c.width)) (x % c.width) (y % c.height) := by
  have cw := hc.1
  have cp := hc.2.1
  have hw : (c.width:Int) ≠ 0 := by omega
  have eq := (reduce (x/c.width) (w:=c.period) (by omega)).2
  have f := localize r (paint c p a) (piece c p a (x/c.width))
    (x-x%c.width) (y-y%c.height) (x%c.width) (y%c.height) t
  rw [Int.sub_add_cancel,Int.sub_add_cancel] at f
  apply f
  intro i j lo hi
  have vx : (x-x%c.width+i)/c.width = x/c.width + i/c.width := by
    rcases cw with e|e <;> rw [e] <;> simp <;> omega
  have ux : (x-x%c.width+i)%c.width = i%c.width := by
    rw [Int.add_emod,Int.sub_emod,Int.emod_emod,Int.sub_self,Int.zero_emod,Int.zero_add,Int.emod_emod]
  have uy : (y-y%c.height+j)%c.height = j%c.height := by
    rw [Int.add_emod,Int.sub_emod,Int.emod_emod,Int.sub_self,Int.zero_emod,Int.zero_add,Int.emod_emod]
  simp only [paint,piece,vx,ux,uy,eq,Int.emod_add_emod]
  congr 1
  unfold around
  split <;> try split
  all_goals congr 1; rcases cw with e|e <;> simp [e] at * <;> omega

include hc hn in
theorem transition (p : Bool) (a : Row) (x y : Int) :
    let f := (Rule.ofNat n).ca.step
    let u := paint c p a
    let v := paint c p (fun _ => false)
    iter f c.width u x y = paint c (!p) (step54 a) x y ∧
    ((y%c.height).toNat ∈ [c.cut,c.cut+1] →
      u x y = v x y ∧ (c.width = 1 ∨ f u x y = f v x y)) := by
  let i := x/(c.width:Int)
  let r := Rule.ofNat n
  have cw := hc.1
  have cp := hc.2.1
  have ch := hc.2.2.1
  have ci := reduce i (w:=c.period) (by omega)
  have cx := reduce x (w:=c.width) (by omega)
  have cy := reduce y (w:=c.height) (by omega)
  have valid := hc.2.2.2.2 n hn p _ ci.1 (a (i-1)) (a i) (a (i+1))
  simp only [test,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at valid
  obtain ⟨next,edges⟩ := valid _ cx.1
  constructor
  · have t := next _ cy.1
    rw [cx.2,cy.2] at t
    rw [align hc _ _ _ _ _ _ (by omega)]
    exact t
  · intro edge
    have h := edges _ edge
    rw [cx.2,cy.2] at h
    have empty : piece c p (fun _ => false) i = fun (u v : Int) =>
        c.atPixel p (((i%c.period).toNat+u/(c.width:Int))%c.period).toNat false
          (u%c.width).toNat (v%c.height).toNat := by
      funext u v
      simp [piece,around]
    constructor
    · change iter r.ca.step 0 (paint c p a) x y = iter r.ca.step 0 (paint c p (fun _ => false)) x y
      rw [align hc _ _ _ _ _ _ (by omega),align hc _ _ _ _ _ _ (by omega)]
      change piece c p a i _ _ = piece c p _ i _ _
      rw [empty]
      exact h.1
    · rcases h.2 with e|e
      · exact .inl e
      right
      change iter r.ca.step 1 (paint c p a) x y = iter r.ca.step 1 (paint c p (fun _ => false)) x y
      rw [align hc _ _ _ _ _ _ (by omega),align hc _ _ _ _ _ _ (by omega)]
      change iter r.ca.step 1 (piece c p a i) _ _ = iter r.ca.step 1 (piece c p _ i) _ _
      rw [empty]
      exact e

include hc hn in
theorem advance (p : Bool) (a : Row) :
    iter (Rule.ofNat n).ca.step c.width (band c p a) = band c (!p) (step54 a) := by
  let r := Rule.ofNat n
  let u := paint c p a
  let v := paint c p (fun _ => false)
  have cw := hc.1
  have h := hc.2.2.1
  have edge : ∀ x y : Int,
      y = (c.cut+1-(c.height:Int))-1 ∨ y = c.cut+1-(c.height:Int) ∨
      y = c.cut ∨ y = c.cut+1 → u x y = v x y ∧
      (c.width = 1 ∨ r.ca.step u x y = r.ca.step v x y) := by
    intro x y hy
    apply (transition hc hn p a x y).2
    have e : ((c.cut:Int) % c.height) = c.cut := Int.emod_eq_of_lt (by omega) (by omega)
    have d : ((c.cut:Int)+1)%c.height = c.cut+1 := Int.emod_eq_of_lt (by omega) (by omega)
    rcases hy with h1|h1|h1|h1
    · rw [show y = c.cut-(c.height:Int) by omega, Int.sub_emod_right,e]; simp
    · rw [h1,Int.sub_emod_right,d]; simp
    · rw [h1,e]; simp
    · rw [h1,d]; simp
  have go (b : Row) : iter r.ca.step c.width (paint c p b) = paint c (!p) (step54 b) :=
    funext fun x => funext fun y => (transition hc hn p b x y).1
  unfold band
  rw [←go a, show paint c (!p) (fun _ => false) = iter r.ca.step c.width v from
    (go (fun _ => false)).symm]
  have first := step _ _ r u v (fun x y hy => (edge x y hy).1)
  change iter r.ca.step c.width (splice _ _ u v) = _
  rcases cw with w|w
  · rw [w]; exact first
  · rw [w]
    simp only [iter, first]
    exact step _ _ r _ _ (fun x y hy => (edge x y hy).2.resolve_left (by omega))

include hc hn in
theorem even_steps (a : Row) (t : Nat) :
    iter (Rule.ofNat n).ca.step (c.width*(2*t)) (band c false a) =
      band c false (iter step54 (2*t) a) := by
  induction t with
  | zero => simp [iter]
  | succ t ih =>
    rw [Nat.mul_succ, Nat.mul_add, iter_add, ih, Nat.mul_two c.width, iter_add,
        advance hc hn, advance hc hn, iter_add]
    rfl

include hc hn in
theorem readout (a : Row) (t : Nat) (x : Int) (odd : x%2 = 1) :
    iter (Rule.ofNat n).ca.step (c.width*(4*t)) (band c false a) (c.width*x) 0 =
      (iter step54 (4*t) a x ^^ c.inverted) := by
  rw [show 4*t = 2*(2*t) by omega, even_steps hc hn]
  have hw := hc.1
  have hh := hc.2.2.1
  have inside : (c.cut:Int)+1-c.height ≤ 0 ∧ (0:Int) ≤ c.cut := by omega
  have div : (c.width: Int)*x / c.width = x := by
    rcases hw with e|e <;> simp [e] <;> omega
  have mo : (c.width: Int)*x % c.width = 0 := by
    rcases hw with e|e <;> simp [e] <;> omega
  simp only [band, splice, if_pos inside, paint, div, mo, Int.zero_emod, Int.toNat_zero]
  have eq : (x%c.period).toNat = 1%c.period ∨ (x%c.period).toNat = 3%c.period := by
    rcases hc.2.1 with e|e|e <;> rw [e] <;> simp <;> omega
  rcases eq with e|e
  · rw [e]; exact hc.2.2.2.1 1 (by simp) _
  · rw [e]; exact hc.2.2.2.1 3 (by simp) _

theorem agrees {a b : Row} (l r : Int) (h : ∀ i, i ≤ l ∨ r ≤ i → a i = b i)
    (x y : Int) (outside : x / c.width ≤ l ∨ r ≤ x / c.width ∨
        y < (c.cut:Int)+1-c.height ∨ c.cut < y) :
    band c false a x y = band c false b x y := by
  simp only [band, splice, paint]
  split
  · rw [h _ (by omega)]
  · rfl

end CA.Band
