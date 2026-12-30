import InstancePrinter
import AlarmPrinter

/-! Literal tiled rectangles for the intrinsic alarm construction in
Appendix D of the pattern occurrence paper. Bounds are half-open. Rows use
absolute residue order, so the left tape must appear *after* the right tape.
The five regions and their tiles are finite data, independent of any
choice of a default background in the reader. -/
namespace CA.Weak.Rectangles
open Rule54Lean SourceMachine AlarmMachine InstanceBinary

structure Tile where
  width : Nat
  height : Nat
  rows : List Bits

def Tile.Valid (t : Tile) : Prop :=
  0 < t.width ∧ 0 < t.height ∧ t.rows.length = t.height ∧
    ∀ r ∈ t.rows, r.length = t.width

def Tile.read (t : Tile) (x y : Int) : Bool :=
  (t.rows.getD (y%t.height).toNat []).getD (x%t.width).toNat false

structure Rectangle where
  left : Option Int
  right : Option Int
  top : Option Int
  bottom : Option Int
  tile : Tile

def Rectangle.covers (r : Rectangle) (x y : Int) : Bool :=
  r.left.all (· ≤ x) && r.right.all (x < ·) && r.top.all (· ≤ y) && r.bottom.all (y < ·)

/-- Exactly one covering tile at each coordinate, with the stated colour. -/
def Represents (rs : List Rectangle) (c : Config Bool) : Prop :=
  (∀ r ∈ rs, r.tile.Valid) ∧ ∀ x y,
    ((rs.filter (fun r => r.covers x y)).map (fun r => r.tile.read x y)) = [c x y]

/-- Tag 10 means unbounded in the indicated direction. Tags 00 and 01
stand for nonnegative and negative endpoints. -/
def endpoint : Option Int → Bits
  | none => [true,false]
  | some x => [false,decide (x < 0)] ++ gamma (x.natAbs+1)

def Rectangle.bits (r : Rectangle) : Bits :=
  endpoint r.left ++ endpoint r.right ++ endpoint r.top ++ endpoint r.bottom ++
    gamma r.tile.width ++ gamma r.tile.height ++ r.tile.rows.flatten

def serialize (rs : List Rectangle) : Bits := gamma rs.length ++ rs.flatMap Rectangle.bits

namespace Strip
variable (w : Nat) (ψ : Cell → Int → Int → Bool)

/-- Each bit uses the pixel of a whole block, with its own local offsets. -/
def scan (y : Nat) (a : Cell) : Bits := List.ofFn (fun i : Fin w => ψ a i.val y)

def picture (cs : List Cell) : Tile :=
  ⟨cs.length*w,w,List.ofFn (fun j : Fin w => cs.flatMap (scan w ψ j.val))⟩

private theorem scan_length (cs : List Cell) (j : Nat) :
    (cs.flatMap (scan w ψ j)).length = cs.length*w := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    simp [scan]

theorem valid (hw : 0 < w) (cs : List Cell) (hc : 0 < cs.length) :
    (picture w ψ cs).Valid := by
  refine ⟨Nat.mul_pos hc hw,hw,List.length_ofFn,fun r hr => ?_⟩
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
  exact scan_length w ψ cs j.val

private theorem column (hw : 0 < w) (cs : List Cell) (i j : Nat)
    (hi : i < cs.length*w) :
    (cs.flatMap (scan w ψ j)).getD i false =
      ψ (cs.getD (i/w) blank) ((i%w:Nat):Int) j := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons a cs ih =>
    rw [List.flatMap_cons]
    have len : (scan w ψ j a).length = w := List.length_ofFn
    by_cases h : i < w
    · rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
      simp [scan,h]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [List.length_cons,Nat.succ_mul] at hi
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),len,
        Nat.add_sub_cancel_left,← List.getD_eq_getElem?_getD,ih k (by omega),
        Nat.add_div_left _ hw,Nat.add_mod_left]
      rfl

/-- Euclidean division is essential for the negative tape positions. -/
private theorem residue_block (x w m : Int) (hw : 0 < w) (hm : 0 < m) :
    x % (m*w) / w = (x/w)%m := by
  let a := x%w + w*((x/w)%m)
  have hr := Int.emod_nonneg x (Int.ne_of_gt hw)
  have lt := Int.emod_lt_of_pos x hw
  have hq := Int.emod_nonneg (x/w) (Int.ne_of_gt hm)
  have hlt := Int.emod_lt_of_pos (x/w) hm
  have pos : 0 ≤ a := Int.add_nonneg hr (Int.mul_nonneg (by omega) hq)
  have small : a < m*w := by
    have h := Int.mul_le_mul_of_nonneg_left
      (show (x/w)%m + 1 ≤ m by omega) (Int.le_of_lt hw)
    rw [Int.mul_add,Int.mul_one,Int.mul_comm w m] at h
    unfold a
    omega
  have eq : a + m*w*(x/w/m) = x := by
    unfold a
    rw [Int.add_assoc,Int.mul_comm m w,Int.mul_assoc,←Int.mul_add,
      Int.emod_add_mul_ediv,Int.emod_add_mul_ediv]
  have mod : x % (m*w) = a := by
    conv => lhs; rw [← eq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt pos small]
  rw [mod,Int.add_mul_ediv_left _ _ (Int.ne_of_gt hw),
    Int.ediv_eq_zero_of_lt hr lt,Int.zero_add]

theorem read (hw : 0 < w) (cs : List Cell) (hc : 0 < cs.length) (x y : Int) :
    (picture w ψ cs).read x y =
      ψ (cs.getD ((x/w)%cs.length).toNat blank) (x%w) (y%w) := by
  have wp : 0 < (w:Int) := by omega
  have cp : 0 < (cs.length:Int) := by omega
  have yp := Int.emod_nonneg y (Int.ne_of_gt wp)
  have yl := Int.emod_lt_of_pos y wp
  have ip := Int.emod_nonneg x (Int.ne_of_gt (Int.mul_pos cp wp))
  have il := Int.emod_lt_of_pos x (Int.mul_pos cp wp)
  let i := (x%((cs.length:Int)*w)).toNat
  have iEq : (i:Int) = x%((cs.length:Int)*w) := Int.toNat_of_nonneg ip
  have hix : i < cs.length*w := by rw [←Int.ofNat_lt,Int.natCast_mul,iEq]; exact il
  have div : i/w = ((x/w)%cs.length).toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_ediv,iEq,residue_block _ _ _ wp cp,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt cp))]
  have rem : ((i%w:Int)) = x%w := by
    rw [iEq,Int.emod_emod_of_dvd _ (Int.dvd_mul_left _ _)]
  simp only [picture,Tile.read,Int.natCast_mul,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dif_pos (show (y%w).toNat < w by omega),Option.getD_some]
  rw [← List.getD_eq_getElem?_getD, column w ψ hw cs i _ hix,div,Int.natCast_emod,rem,
    Int.toNat_of_nonneg yp]
  rfl

def symbol (b : Bool) : Cell := (b,none)

def cells (t : Tape) : List Cell :=
  (t.head,some 0) :: (t.right ++ t.left.reverse).map symbol

private theorem aligned (t : Tape) (q : Int)
    (lo : -(t.left.length:Int) ≤ q) (hi : q ≤ t.right.length) :
    (cells t).getD (q%(cells t).length).toNat blank = row 0 0 t q := by
  have len : (cells t).length = t.right.length+t.left.length+1 := by simp [cells]
  have hm : 0 < ((cells t).length:Int) := by omega
  cases q with
  | ofNat i =>
    change -(t.left.length:Int) ≤ (i:Int) at lo
    change (i:Int) ≤ t.right.length at hi
    change (cells t).getD ((i:Int)%(cells t).length).toNat blank = _
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    cases i with
    | zero => rfl
    | succ i =>
      have h : i < t.right.length := by omega
      change ((t.right ++ t.left.reverse).map symbol).getD i blank =
        (t.right[i]?.getD false,none)
      simp only [List.getD,List.getElem?_map,List.getElem?_append_left h,
        List.getElem?_eq_getElem h]
      rfl
  | negSucc i =>
    have h : i < t.left.length := by omega
    have eq : (Int.negSucc i%(cells t).length).toNat =
        t.right.length + (t.left.length-1-i) + 1 := by
      rw [←Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [eq]
    have e : t.left.length - 1 - (t.left.length - 1 - i) = i := by omega
    simp only [cells,List.getD,List.getElem?_cons_succ,List.getElem?_map,
      List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      List.getElem?_reverse (show t.left.length-1-i < t.left.length by omega),e,
      List.getElem?_eq_getElem h]
    simp [row,atSquare,List.getElem?_eq_getElem h,symbol]

private theorem away (t : Tape) (q : Int)
    (far : q < -(t.left.length:Int) ∨ (t.right.length:Int) < q) :
    row 0 0 t q = blank := by
  simp only [row,blank,Int.sub_zero,if_neg (show q ≠ 0 by omega),Prod.mk.injEq,and_true]
  cases q with
  | ofNat i =>
    change (i:Int) < -(t.left.length:Int) ∨ (t.right.length:Int) < i at far
    cases i with
    | zero => omega
    | succ i => exact blank_right t i (by omega)
  | negSucc i => exact blank_left t i (by omega)

def west (t : Tape) : Int := -(t.left.length:Int) * w
def east (t : Tape) : Int := ((t.right.length:Int)+1) * w

def rectangles (t : Tape) : List Rectangle :=
  let b := picture w ψ [blank]
  let l := some (west w t)
  let r := some (east w t)
  [⟨none,none,none,some 0,b⟩,⟨none,none,some w,none,b⟩,
   ⟨none,l,some 0,some w,b⟩,⟨r,none,some 0,some w,b⟩,
   ⟨l,r,some 0,some w,picture w ψ (cells t)⟩]

theorem represents (hw : 0 < w) (t : Tape) :
    Represents (rectangles w ψ t) (enc w ψ (Alarm.seed blank (row 0 0 t))) := by
  have hc : 0 < (cells t).length := by simp [cells]
  have wp : (0:Int) < w := by omega
  have hne : west w t < east w t :=
    Int.mul_lt_mul_of_pos_right (by omega) wp
  constructor
  · intro r hr
    simp only [rectangles,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first
      | exact valid w ψ hw [blank] (by decide)
      | exact valid w ψ hw _ hc
  intro x y
  have bg : (picture w ψ [blank]).read x y = ψ blank (x%w) (y%w) := by
    rw [read w ψ hw _ (by simp)]; simp
  have low : x < west w t ↔ x/w < -(t.left.length:Int) :=
    (Int.ediv_lt_iff_lt_mul wp).symm
  have high : east w t ≤ x ↔ (t.right.length:Int)+1 ≤ x/w :=
    (Int.le_ediv_iff_mul_le wp).symm
  have mid : y/w = 0 ↔ 0 ≤ y ∧ y < w := by
    have a := Int.ediv_lt_iff_lt_mul (a:=y) (b:=1) wp
    have b := Int.le_ediv_iff_mul_le (a:=0) (b:=y) wp
    rw [Int.one_mul] at a
    rw [Int.zero_mul] at b
    omega
  simp only [rectangles,List.filter_cons,Rectangle.covers,Option.all,decide_eq_true_eq,
    Bool.true_and,Bool.and_true,List.filter_nil,enc,Alarm.seed,mid]
  by_cases above : y < 0
  · simp [above,show ¬(w:Int) ≤ y by omega,show ¬0 ≤ y by omega,bg]
  by_cases below : (w:Int) ≤ y
  · simp [above,below,show ¬y < (w:Int) by omega,bg]
  have my : 0 ≤ y := by omega
  have my' : y < (w:Int) := by omega
  by_cases left : x < west w t
  · have empty := away t (x/w) (.inl (low.mp left))
    simp [above,below,my,my',left,show ¬west w t ≤ x by omega,
      show ¬east w t ≤ x by omega,empty,bg]
  by_cases right : east w t ≤ x
  · have empty := away t (x/w) (.inr (by have := high.mp right; omega))
    simp [above,below,my,my',left,right,show ¬x < east w t by omega,empty,bg]
  have eq := aligned t (x/w) (by omega) (by omega)
  rw [List.getD_eq_getElem?_getD] at eq
  simp [above,below,my,my',left,right,show west w t ≤ x by omega,
    show x < east w t by omega,read w ψ hw (cells t) hc,eq]

end Strip
end CA.Weak.Rectangles
