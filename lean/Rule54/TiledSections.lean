import GridDecision
import AlarmRectangles

/-! Finite sections of a plane tiled by finitely many rectangles. On each
axis keep the central interval and one complete period of each tail. -/
namespace CA.Affine
open Weak.Rectangles

def Same (R p : Nat) (x z : Int) : Prop :=
  x = z ∨ (((x < -(R:Int) ∧ z < -(R:Int)) ∨ ((R:Int) < x ∧ (R:Int) < z)) ∧
    x % (p:Int) = z % (p:Int))

def Tame (R p : Nat) (c : Config Bool) : Prop :=
  ∀ x z y v : Int, Same R p x z → Same R p y v → c x y = c z v

def read (rs : List Rectangle) : Config Bool := fun x y =>
  ((rs.filter (fun r => r.covers x y)).map (fun r => r.tile.read x y)).headD false

theorem read_eq {rs c} (h : Represents rs c) : read rs = c := by
  funext x y
  rw [read,h.2 x y]
  rfl

private def extent (r : Rectangle) : Nat :=
  max (max (r.left.getD 0).natAbs (r.right.getD 0).natAbs)
      (max (r.top.getD 0).natAbs (r.bottom.getD 0).natAbs)

def radius : List Rectangle → Nat
  | [] => 0
  | r :: rs => max (extent r) (radius rs)

def period : List Rectangle → Nat
  | [] => 1
  | r :: rs => Nat.lcm (Nat.lcm (max 1 r.tile.width) (max 1 r.tile.height)) (period rs)

theorem period_pos (rs : List Rectangle) : 0 < period rs := by
  induction rs with
  | nil => exact Nat.zero_lt_one
  | cons r rs ih => rw [period]; exact Nat.lcm_pos (Nat.lcm_pos (by omega) (by omega)) ih

private theorem cuts {r : Rectangle} {rs : List Rectangle} (hr : r ∈ rs) :
    extent r ≤ radius rs := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    rw [radius]
    rcases List.mem_cons.mp hr with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem factor {r : Rectangle} {rs : List Rectangle} (hr : r ∈ rs)
    (ok : r.tile.Valid) : Nat.lcm r.tile.width r.tile.height ∣ period rs := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    rw [period]
    rcases List.mem_cons.mp hr with rfl | h
    · rw [Nat.max_eq_right ok.1,Nat.max_eq_right ok.2.1]
      exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

private theorem cut_eq {R p : Nat} {x z : Int} (hx : Same R p x z)
    (a : Option Int) (ha : (a.getD 0).natAbs ≤ R) :
    a.all (· ≤ x) = a.all (· ≤ z) ∧ a.all (x < ·) = a.all (z < ·) := by
  cases a with
  | none => exact ⟨rfl,rfl⟩
  | some a =>
    simp only [Option.getD_some,Option.all_some] at *
    rcases hx with rfl | ⟨h,_⟩
    · exact ⟨rfl,rfl⟩
    · have le : a ≤ x ↔ a ≤ z := by omega
      have lt : x < a ↔ z < a := by omega
      simp [le,lt]

private theorem residue_eq {R p n : Nat} {x z : Int} (hx : Same R p x z) (d : n ∣ p) :
    x % (n:Int) = z % (n:Int) := by
  rcases hx with rfl | ⟨_,eq⟩
  · rfl
  · have hd := Int.ofNat_dvd.mpr d
    rw [← Int.emod_emod_of_dvd x hd,eq,Int.emod_emod_of_dvd z hd]

theorem read_tame {rs c} (h : Represents rs c) :
    Tame (radius rs) (period rs) (read rs) := by
  intro x z y v hx hy
  have cover : rs.filter (fun r => r.covers x y) = rs.filter (fun r => r.covers z v) := by
    apply List.filter_congr
    intro r hr
    have b := cuts hr
    unfold extent at b
    rw [Rectangle.covers,Rectangle.covers,
      (cut_eq hx r.left (by omega)).1,(cut_eq hx r.right (by omega)).2,
      (cut_eq hy r.top (by omega)).1,(cut_eq hy r.bottom (by omega)).2]
  unfold read
  rw [cover]
  apply congrArg (fun l : List Bool => l.headD false)
  apply List.map_congr_left
  intro r hr
  have mem := (List.mem_filter.mp hr).1
  have d := factor mem (h.1 r mem)
  rw [Tile.read,Tile.read,residue_eq hx (Nat.dvd_trans (Nat.dvd_lcm_left _ _) d),
    residue_eq hy (Nat.dvd_trans (Nat.dvd_lcm_right _ _) d)]

/-- The representative in the period starting at a. -/
private def wrap (p : Nat) (a x : Int) : Int := (x - a) % (p:Int) + a

private theorem wrap_mod (p : Nat) (a x : Int) :
    wrap p a x % (p:Int) = x % (p:Int) := by
  unfold wrap
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.sub_add_cancel]

private theorem wrap_range {p : Nat} (hp : 0 < p) (a x : Int) :
    a ≤ wrap p a x ∧ wrap p a x < a + p := by
  have lo := Int.emod_nonneg (x-a) (by omega : (p:Int) ≠ 0)
  have hi := Int.emod_lt_of_pos (x-a) (by omega : (0:Int) < p)
  unfold wrap
  omega

/-- The two exterior strips start at -R-p and R+1. -/
private def sample (R p : Nat) (x : Int) : Int :=
  if x < -(R:Int) then wrap p (-(R:Int)-p) x
  else if (R:Int) < x then wrap p ((R:Int)+1) x
  else x

private theorem sample_spec {p : Nat} (hp : 0 < p) (R : Nat) (x : Int) :
    Same R p (sample R p x) x ∧
    -(R:Int)-p ≤ sample R p x ∧ sample R p x ≤ (R:Int)+p := by
  unfold sample
  split
  · have b := wrap_range hp (-(R:Int)-p) x
    exact ⟨.inr ⟨.inl (by omega),wrap_mod ..⟩,by omega⟩
  split
  · have b := wrap_range hp ((R:Int)+1) x
    exact ⟨.inr ⟨.inr (by omega),wrap_mod ..⟩,by omega⟩
  · exact ⟨.inl rfl,by omega⟩

private theorem sample_eq {R p : Nat} {x z : Int} (hx : Same R p x z) :
    sample R p x = sample R p z := by
  rcases hx with rfl | ⟨h,eq⟩
  · rfl
  have same (a : Int) : wrap p a x = wrap p a z := by
    unfold wrap
    rw [Int.sub_emod x,eq,← Int.sub_emod]
  rcases h with ⟨l,r⟩ | ⟨l,r⟩
  · rw [sample,sample,if_pos l,if_pos r,same]
  · rw [sample,sample,if_neg (by omega),if_pos l,if_neg (by omega),if_pos r,same]

private def side (R p : Nat) := 2 * (R + p) + 1
private def slot (R p : Nat) (x : Int) := (sample R p x + R + p).toNat
private def point (R p i : Nat) := (i:Int) - R - p

private theorem slot_spec {p : Nat} (hp : 0 < p) (R : Nat) (x : Int) :
    slot R p x < side R p ∧ Same R p (point R p (slot R p x)) x := by
  obtain ⟨h,b⟩ := sample_spec hp R x
  have e : point R p (slot R p x) = sample R p x := by
    unfold point slot
    omega
  rw [e]
  exact ⟨by unfold slot side; omega,h⟩

def cells (R p : Nat) : Nat := side R p * side R p

theorem cells_eq (R p : Nat) : cells R p = (2 * (R + p) + 1)^2 := by
  rw [Nat.pow_two]
  rfl

/-- Store the square [-R-p,R+p]² in row order. -/
def pack (R p : Nat) (c : Config Bool) : List Bool :=
  List.ofFn fun i : Fin (cells R p) =>
    c (point R p (i.val % side R p)) (point R p (i.val / side R p))

def unpack (R p : Nat) (l : List Bool) : Config Bool := fun x y =>
  l.getD (side R p * slot R p y + slot R p x) false

theorem pack_length (R p : Nat) (c : Config Bool) :
    (pack R p c).length = cells R p := List.length_ofFn

theorem unpack_pack {R p : Nat} {c : Config Bool} (hp : 0 < p) (hc : Tame R p c) :
    unpack R p (pack R p c) = c := by
  funext x y
  obtain ⟨ix,hx⟩ := slot_spec hp R x
  obtain ⟨iy,hy⟩ := slot_spec hp R y
  have pos : 0 < side R p := by unfold side; omega
  have lt : side R p * slot R p y + slot R p x < cells R p := by
    have up := Nat.mul_le_mul_left (side R p) (Nat.succ_le_of_lt iy)
    rw [Nat.mul_succ] at up
    unfold cells
    omega
  simp only [unpack,pack,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
    dif_pos lt,Option.getD_some,Nat.mul_add_mod,Nat.mod_eq_of_lt ix,
    Nat.mul_add_div pos,Nat.div_eq_of_lt ix,Nat.add_zero]
  exact hc _ _ _ _ hx hy

theorem unpack_tame {R p : Nat} (_hp : 0 < p) (l : List Bool) :
    Tame R p (unpack R p l) := by
  intro x z y v hx hy
  unfold unpack slot
  rw [sample_eq hx,sample_eq hy]

end CA.Affine
