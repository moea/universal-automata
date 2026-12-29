import FiniteOrbit
import Diamond

/-! Occurrence on any affine spacetime grid. Cut each spatial axis into
singletons and two infinite rays. For a given frame the pattern match
is constant on each product. Time is a singleton or a progression. -/
namespace CA.FiniteOrbit
open GridCarry

def Occurs (r : Rule) (c : Config Bool) (g : Grid) (h : Pattern) : Prop :=
  ∃ (t : Nat) (x y : Int), g.atPoint x y t ∧
    ∀ a ∈ h, iter r.ca.step t c (x+a.1) (y+a.2.1) = a.2.2

def test (c : Config Bool) (h : Pattern) (x y : Int) :=
  h.all fun a => c (x+a.1) (y+a.2.1) == a.2.2

def offsets (h : Pattern) := h.map fun a => (a.1,a.2.1)

def width (R : Nat) (h : Pattern) := R + radiusOf (offsets h)

def direction (w : Nat) (x : Int) : Int :=
  if x < -(w:Int) then -1 else if (w:Int) < x then 1 else 0

def along (w : Nat) (x : Int) (i : Nat) := x + i * direction w x

private theorem axis (w : Nat) (x : Int) :
    ∃ a ∈ interval (w+1), ∃ i, x = along w a i := by
  by_cases lo : x < -(w:Int)
  · refine ⟨-(w:Int)-1,interval_mem (by omega),(-w-1-x : Int).toNat,?_⟩
    simp only [along,direction,if_pos (show -(w:Int)-1 < -w by omega),Int.mul_neg,Int.mul_one]
    omega
  by_cases hi : (w:Int) < x
  · refine ⟨(w:Int)+1,interval_mem (by omega),(x-w-1).toNat,?_⟩
    simp only [along,direction,if_neg (show ¬(w:Int)+1 < -w by omega),
      if_pos (show (w:Int) < w+1 by omega),Int.mul_one]
    omega
  exact ⟨x,interval_mem (by omega),0,by simp [along]⟩

private theorem ray {R w : Nat} {u : Int} (hu : R + u.natAbs ≤ w) (x : Int) (i : Nat) :
    along w x i = x ∨ (R < (x+u).natAbs ∧ R < (along w x i+u).natAbs) := by
  unfold along direction
  split
  · right; simp only [Int.mul_neg,Int.mul_one]; omega
  split
  · right; simp only [Int.mul_one]; omega
  · left; simp

private theorem constant {R : Nat} {b : Bool} {c : Config Bool} (box : Enclosed R b c)
    (h : Pattern) (x y : Int) (i j : Nat) (a : Int × Int × Bool) (ha : a ∈ h) :
    c (along (width R h) x i+a.1) (along (width R h) y j+a.2.1) =
    c (x+a.1) (y+a.2.1) := by
  have bounds := radius_spec (x := a.1) (y := a.2.1) (ps := offsets h)
    (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rcases ray (R := R) (w := width R h) (u := a.1) (by unfold width; omega) x i with ex|fx
  · rcases ray (R := R) (w := width R h) (u := a.2.1) (by unfold width; omega) y j with ey|fy
    · rw [ex,ey]
    · exact (box _ _ (.inr fy.2)).trans (box _ _ (.inr fy.1)).symm
  · exact (box _ _ (.inl fx.2)).trans (box _ _ (.inl fx.1)).symm

def checkFrame (R : Nat) (g : Grid) (h : Pattern) (c : Config Bool) (t p : Nat) :=
  let w := width R h
  (interval (w+1)).any fun x => (interval (w+1)).any fun y =>
    test c h x y && g.meets x y (direction w x) (direction w y) t p

theorem checkFrame_iff {R : Nat} {b : Bool} {c : Config Bool} (box : Enclosed R b c)
    (g : Grid) (h : Pattern) (t p : Nat) :
    checkFrame R g h c t p = true ↔
      ∃ (k : Nat) (x y : Int), g.atPoint x y (t+k*p) ∧
        ∀ a ∈ h, c (x+a.1) (y+a.2.1) = a.2.2 := by
  simp only [checkFrame,List.any_eq_true,Bool.and_eq_true,test,List.all_eq_true,
    beq_iff_eq,Grid.meets_iff]
  constructor
  · rintro ⟨x,_,y,_,matchAt,i,j,k,grid⟩
    exact ⟨k,_,_,grid,fun a ha => (constant box h x y i j a ha).trans (matchAt a ha)⟩
  · rintro ⟨k,X,Y,grid,matchAt⟩
    obtain ⟨x,mx,i,rfl⟩ := axis (width R h) X
    obtain ⟨y,my,j,rfl⟩ := axis (width R h) Y
    exact ⟨x,mx,y,my,fun a ha => (constant box h x y i j a ha).symm.trans (matchAt a ha),
      i,j,k,grid⟩

/-- For a certified radius the test is exact on the full spacetime grid. -/
def checkOrbit (r : Rule) (R : Nat) (b : Bool) (s : Sites) (g : Grid) (h : Pattern) :=
  let ij := cycle r R b s
  (List.range ij.2).any fun t =>
    checkFrame R g h (Frame.read R (evolve r R b s t)) t (period ij.1 ij.2 t)

theorem checkOrbit_iff {r : Rule} {R : Nat} {b : Bool} {s : Sites}
    (box : Confined r R b s) (g : Grid) (h : Pattern) :
    checkOrbit r R b s g h = true ↔ Occurs r (FiniteOrbit.start b s) g h := by
  obtain ⟨lt,eq⟩ := cycle_spec box
  simp only [checkOrbit,List.any_eq_true,List.mem_range,read_eq box,checkFrame_iff (box _)]
  constructor
  · rintro ⟨t,_,k,x,y,grid,m⟩
    exact ⟨_,x,y,grid,by rw [recurrence eq lt]; exact m⟩
  · rintro ⟨u,x,y,grid,m⟩
    obtain ⟨t,tr,k,rfl⟩ := representative lt u
    rw [recurrence eq lt] at m
    exact ⟨t,tr,k,x,y,grid,m⟩

end CA.FiniteOrbit

namespace Detector.Counts.Diamond
open CA CA.GridCarry CA.FiniteOrbit

theorem orbit {n : Nat} (ok : extended n) (b : Bool) (s : Sites) :
    Confined (Rule.ofNat n) (2*radiusOf s+1) b s := by
  have init : inBox (radiusOf s) b (FiniteOrbit.start b s) := by
    intro x y out
    apply initial
    unfold outside at out
    omega
  have e : background (Rule.ofNat n) = bg n := by funext a; cases a <;> rfl
  intro t x y far
  rw [e]
  exact covered ok (by omega) init t x y (by unfold outside; omega)

def checkGrid (n : Nat) (b : Bool) (g : Grid) (h : Pattern) (s : Sites) :=
  checkOrbit (Rule.ofNat n) (2*radiusOf s+1) b s g h

theorem checkGrid_iff {n : Nat} (ok : extended n) (b : Bool) (g : Grid)
    (h : Pattern) (s : Sites) :
    checkGrid n b g h s = true ↔ Occurs (Rule.ofNat n) (FiniteOrbit.start b s) g h :=
  checkOrbit_iff (orbit ok b s) g h

def occurrenceDecidable {n : Nat} (ok : extended n) (b : Bool) (g : Grid)
    (h : Pattern) (s : Sites) :
    Decidable (Occurs (Rule.ofNat n) (FiniteOrbit.start b s) g h) :=
  decidable_of_iff _ (checkGrid_iff ok b g h s)

theorem decisions :
    (Weak.classes.filter extended).length = 804 ∧
    (Weak.catalogue.filter extended).length = 1576 ∧
    ∀ n ∈ Weak.catalogue.filter extended, ∀ b g h s,
      checkGrid n b g h s = true ↔ Occurs (Rule.ofNat n) (FiniteOrbit.start b s) g h :=
  ⟨total.2.2.2.2.2.2.1,total.2.2.2.2.2.1,fun _ m => checkGrid_iff (List.mem_filter.mp m).2⟩

/-- Any proposed reduction gives an explicit Boolean decider on source
instances. This implication needs no computability assumptions. -/
theorem source_decider {n : Nat} (ok : extended n) (b : Bool) (g : Grid)
    (h : Pattern) (E : Weak.Instance → Sites)
    (reduction : ∀ z, z.halts ↔ Occurs (Rule.ofNat n) (FiniteOrbit.start b (E z)) g h) :
    ∀ z, checkGrid n b g h (E z) = true ↔ z.halts :=
  fun z => (checkGrid_iff ok b g h (E z)).trans (reduction z).symm

/-- Definition of strong universality relative to a class of encoders.
All three parts of the observer are fixed before the source instance. -/
def Strong (encoder : (Weak.Instance → Sites) → Prop) (n : Nat) : Prop :=
  ∃ (b : Bool) (g : Grid) (h : Pattern) (E : Weak.Instance → Sites), encoder E ∧
    ∀ z, z.halts ↔ Occurs (Rule.ofNat n) (FiniteOrbit.start b (E z)) g h

/-- The computability boundary is explicit. The source has no effective
decider, and an admitted encoder followed by this finite algorithm is
effective. Neither premise is inferred from Lean's termination checker. -/
theorem not_strong {n : Nat} (ok : extended n)
    (encoder : (Weak.Instance → Sites) → Prop)
    (effective : (Weak.Instance → Bool) → Prop)
    (undecidable : ¬∃ d, effective d ∧ ∀ z, d z = true ↔ z.halts)
    (compose : ∀ E, encoder E → ∀ b g h, effective (fun z => checkGrid n b g h (E z))) :
    ¬Strong encoder n := by
  rintro ⟨b,g,h,E,he,reduction⟩
  exact undecidable ⟨_,compose E he b g h,source_decider ok b g h E reduction⟩

end Detector.Counts.Diamond

/- Executable regression tests. In particular a grid may have no
nonnegative time, or reach the required site only by a negative index. -/
namespace CA.FiniteOrbit.Examples
open GridCarry Detector.Counts.Diamond

private def evenOrOdd (d : Int) : Grid := ⟨⟨0,0,d⟩,[⟨0,0,2⟩]⟩

#guard !scan (Rule.ofNat 453) false [] 2 4
#guard scan (Rule.ofNat 453) false [] 1 2
#guard scan (Rule.ofNat 1739) true [(0,0),(0,0)] 2 1
#guard !checkGrid 1 false (evenOrOdd 0) [(0,0,true)] []
#guard checkGrid 1 false (evenOrOdd (-21)) [(0,0,true)] []
#guard !checkGrid 0 false ⟨⟨0,0,-1⟩,[]⟩ [] []
#guard checkGrid 0 false ⟨⟨-20,10,0⟩,[]⟩ [(0,0,false)] [(0,0)]
#guard checkGrid 0 false ⟨⟨6,-4,0⟩,[⟨3,-2,0⟩]⟩ [(0,0,true)] [(0,0)]
#guard !checkGrid 0 false ⟨⟨6,-4,1⟩,[⟨3,-2,0⟩]⟩ [(0,0,true)] [(0,0)]
#guard checkGrid 0 true ⟨zero,[⟨0,0,1⟩]⟩ [(0,0,false),(1,0,true)] [(0,0)]

end CA.FiniteOrbit.Examples
