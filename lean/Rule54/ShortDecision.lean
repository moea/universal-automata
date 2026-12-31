import AffineAutomaton
import ShortRules

/-! Grid occurrence from a tiled plane for a rule with a known orbit repetition.
Each update enlarges the central interval by one on each side. The two tails
on each axis retain their original period. In each representative frame we
test one anchor per product of residue classes and central singletons. -/
namespace CA.Short
open Affine (Same Tame translate)
open FiniteOrbit GridCarry Weak.Rectangles

theorem iter_tame {R p : Nat} {c : Config Bool} (hc : Tame R p c) (r : Rule) (t : Nat) :
    Tame (R+t) p (iter r.ca.step t c) := by
  induction t with
  | zero => exact hc
  | succ t ih =>
    rw [iter_add _ t 1]
    intro x z y v hx hy
    have xx (d : Int) (hd : d.natAbs ≤ 1) :=
      translate (r := R+t) (d := d) hx (by omega)
    have yy (d : Int) (hd : d.natAbs ≤ 1) :=
      translate (r := R+t) (d := d) hy (by omega)
    have x0 : Same (R+t) p x z := by simpa using xx 0 (by decide)
    have y0 : Same (R+t) p y v := by simpa using yy 0 (by decide)
    simp only [iter, Rule.step_eq, Int.sub_eq_add_neg]
    congr 1 <;> apply ih <;> first | assumption | apply xx <;> decide | apply yy <;> decide

def stride (w p : Nat) (x : Int) : Int :=
  if x < -(w:Int) then -(p:Int) else if (w:Int) < x then p else 0

private theorem divide {p : Nat} (hp : 0 < p) (x : Int) (hx : 0 ≤ x) :
    ∃ i : Nat, 0 ≤ x - i*p ∧ x - i*p < p := by
  refine ⟨(x/p).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hx (by omega)), Int.mul_comm]
  have := Int.emod_add_mul_ediv x p
  have := Int.emod_nonneg x (by omega : (p:Int) ≠ 0)
  have := Int.emod_lt_of_pos x (by omega : 0 < (p:Int))
  omega

private theorem axis {p : Nat} (hp : 0 < p) (w : Nat) (x : Int) :
    ∃ a ∈ interval (w+p), ∃ i : Nat, x = a + i * stride w p a := by
  by_cases lo : x < -(w:Int)
  · obtain ⟨i, bound⟩ := divide hp (-(w:Int)-1-x) (by omega)
    refine ⟨x+i*p, interval_mem (by omega), i, ?_⟩
    rw [stride, if_pos (by omega), Int.mul_neg]
    omega
  by_cases hi : (w:Int) < x
  · obtain ⟨i, bound⟩ := divide hp (x-w-1) (by omega)
    refine ⟨x-i*p, interval_mem (by omega), i, ?_⟩
    rw [stride, if_neg (by omega), if_pos (by omega)]
    omega
  exact ⟨x, interval_mem (by omega), 0, by simp⟩

private theorem ray (w p : Nat) (x : Int) (i : Nat) :
    Same w p (x + i * stride w p x) x := by
  have nonneg : 0 ≤ (i:Int)*p := Int.mul_nonneg (by omega) (by omega)
  unfold stride
  split
  · rw [Int.mul_neg, ← Int.sub_eq_add_neg]
    exact .inr ⟨.inl (by omega), Int.sub_mul_emod_self_right ..⟩
  split
  · exact .inr ⟨.inr (by omega), Int.add_mul_emod_self_right ..⟩
  · exact .inl (by simp)

private theorem constant {R p : Nat} {c : Config Bool} (hc : Tame R p c) (h : Pattern)
    (x y : Int) (i j : Nat) (a : Int × Int × Bool) (ha : a ∈ h) :
    c (x + i * stride (width R h) p x + a.1) (y + j * stride (width R h) p y + a.2.1) =
      c (x+a.1) (y+a.2.1) := by
  have bounds := radius_spec (x := a.1) (y := a.2.1) (ps := offsets h)
    (List.mem_map.mpr ⟨a, ha, rfl⟩)
  exact hc _ _ _ _ (translate (ray _ _ _ _) (by unfold width; omega))
    (translate (ray _ _ _ _) (by unfold width; omega))

def frame (R p : Nat) (g : Grid) (h : Pattern) (c : Config Bool) (t gap : Nat) :=
  let w := width R h
  (interval (w+p)).any fun x => (interval (w+p)).any fun y =>
    test c h x y && g.meets x y (stride w p x) (stride w p y) t gap

theorem frame_iff {R p : Nat} {c : Config Bool} (hp : 0 < p) (hc : Tame R p c)
    (g : Grid) (h : Pattern) (t gap : Nat) :
    frame R p g h c t gap = true ↔
      ∃ (k : Nat) (x y : Int), g.atPoint x y (t+k*gap) ∧
        ∀ a ∈ h, c (x+a.1) (y+a.2.1) = a.2.2 := by
  simp only [frame, List.any_eq_true, Bool.and_eq_true, test, List.all_eq_true,
    beq_iff_eq, Grid.meets_iff]
  constructor
  · rintro ⟨x, _, y, _, matchAt, i, j, k, grid⟩
    exact ⟨k, _, _, grid, fun a ha => (constant hc h x y i j a ha).trans (matchAt a ha)⟩
  · rintro ⟨k, X, Y, grid, matchAt⟩
    obtain ⟨x, mx, i, rfl⟩ := axis hp (width R h) X
    obtain ⟨y, my, j, rfl⟩ := axis hp (width R h) Y
    exact ⟨x, mx, y, my, fun a ha => (constant hc h x y i j a ha).symm.trans (matchAt a ha),
      i, j, k, grid⟩

def search (r : Rule) (R p i j : Nat) (c : Config Bool) (g : Grid) (h : Pattern) :=
  (List.range j).any fun t =>
    frame (R+t) p g h (cell r c t) t (FiniteOrbit.period i j t)

/-- A known repetition of the given orbit suffices. -/
theorem search_iff {r : Rule} {R p i j : Nat} {c : Config Bool}
    (hp : 0 < p) (hc : Tame R p c) (lt : i < j) (eq : iter r.ca.step i c = iter r.ca.step j c)
    (g : Grid) (h : Pattern) :
    search r R p i j c g h = true ↔ Occurs r c g h := by
  simp only [search, List.any_eq_true, List.mem_range, cell_eq, frame_iff hp (iter_tame hc r _)]
  constructor
  · rintro ⟨t, _, k, x, y, grid, m⟩
    exact ⟨_, x, y, grid, by rw [recurrence eq lt]; exact m⟩
  · rintro ⟨u, x, y, grid, m⟩
    obtain ⟨t, tr, k, rfl⟩ := representative lt u
    rw [recurrence eq lt] at m
    exact ⟨t, tr, k, x, y, grid, m⟩

def checkRectangles (n : Nat) (rs : List Rectangle) (g : Grid) (h : Pattern) : Bool :=
  search (Rule.ofNat n) (Affine.radius rs) (Affine.period rs) 2 4 (Affine.read rs) g h

theorem rectangles_iff {n : Nat} (hn : n ∈ rules) {rs : List Rectangle} {c : Config Bool}
    (hc : Represents rs c) (g : Grid) (h : Pattern) :
    checkRectangles n rs g h = true ↔ Occurs (Rule.ofNat n) c g h := by
  rw [checkRectangles, search_iff (Affine.period_pos rs) (Affine.read_tame hc) (by decide)
    (orbit hn (Affine.read rs)).symm, Affine.read_eq hc]

#print axioms rectangles_iff
end CA.Short

namespace CA.Short.Examples
open GridCarry Weak.Rectangles

private def dark : List Rectangle := [⟨none, none, none, none, ⟨1, 1, [[false]]⟩⟩]
private def stripes : List Rectangle :=
  [⟨none, some 0, none, none, ⟨2, 1, [[true, false]]⟩⟩, ⟨some 0, none, none, none, ⟨1, 1, [[false]]⟩⟩]

-- Closed-cross NOR alternates on the dark plane.
#guard !checkRectangles 1 dark ⟨zero, [⟨0,0,2⟩]⟩ [(0,0,true)]
#guard checkRectangles 1 dark ⟨⟨0,0,11⟩, []⟩ [(0,0,true)]
-- At time zero the offset crosses from an odd stripe to an even one.
#guard checkRectangles 1 stripes ⟨⟨-9,0,0⟩, []⟩ [(0,0,false),(1,0,true)]
#guard !checkRectangles 1 stripes ⟨⟨-9,0,0⟩, []⟩ [(0,0,true)]

end CA.Short.Examples
