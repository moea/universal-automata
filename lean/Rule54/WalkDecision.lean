import WalkAutomaton
import AffineDecision
import ShortDecision
import FrozenDecision

/-! Grid occurrence on tiled planes. Combine walks and affine rules with
short orbits and the propagation of equal pairs. On uniform exteriors
the latter two families already satisfy confinement. -/
namespace CA.Walk
open GridCarry FiniteOrbit Weak.Rectangles

private def finish (mode : Kind) (R p : Nat) (s : State) (x y : Int) (t : Nat) : Bool :=
  if t = 0 then atZero R p s x y else
    finish mode R p (advance mode R p s (x%2) (y%2) (t%2)) (x/2) (y/2) (t/2)
termination_by t
decreasing_by omega

private theorem finish_iff (mode : Kind) {R p : Nat} (pos : 0 < R) (hp : 0 < p)
    (s : State) (x y : Int) (t : Nat) :
    finish mode R p s x y t = true ↔ Matches mode R p s x y t := by
  induction t using Nat.strongRecOn generalizing s x y with
  | ind t ih =>
    rw [finish]
    split
    · subst t; exact atZero_iff ..
    · rw [ih (t/2) (by omega),advance_iff pos hp mode _ (by omega) (by omega)
        (by omega) (by omega) (by omega)]
      rw [show 2*(x/2)+x%2 = x by omega, show 2*(y/2)+y%2 = y by omega,
        show 2*(t/2)+t%2 = t by omega]

def search (r p n : Nat) (c : Config Bool) (g : Grid) (h : Pattern) : Bool :=
  let R := Affine.extentFor r h
  acceptsGrid (stateBound R p h.length) (advance (kind n) R p) (finish (kind n) R p)
    (initial R p n c h) g

theorem search_iff {r p n : Nat} {c : Config Bool} (hn : n ∈ rules) (hp : 0 < p)
    (hc : Affine.Tame r p c) (g : Grid) (h : Pattern) :
    search r p n c g h = true ↔ Occurs (Rule.ofNat n) c g h := by
  let R := Affine.extentFor r h
  have pos : 0 < R := Nat.succ_pos _
  obtain ⟨pool,len,cover⟩ := finite_states R p h.length
  have cert := acceptsGrid_iff (stateBound R p h.length) (advance (kind n) R p)
    (finish (kind n) R p) (initial R p n c h) g (Matches (kind n) R p)
    (Good R p h.length) pool (Nat.le_of_eq len) cover
    (fun _ hs i j k _ _ _ _ _ => advance_good (kind n) hs i j k)
    (initial_good R p n c h) (fun s _ => finish_iff (kind n) pos hp s)
    (fun s _ _ _ _ => advance_iff pos hp (kind n) s)
  simpa only [search,R,initial_iff hn hp hc,Occurs] using cert

def tiled (n : Nat) :=
  Affine.rules.contains n || rules.contains n || Short.rules.contains n || Frozen.rules.contains n
def uniform (n : Nat) := Affine.combined n || rules.contains n

def checkRectangles (n : Nat) (rs : List Rectangle) (g : Grid) (h : Pattern) : Bool :=
  if n ∈ Affine.rules then Affine.checkRectangles n rs g h else
  if n ∈ rules then search (Affine.radius rs) (Affine.period rs) n (Affine.read rs) g h else
  if n ∈ Short.rules then Short.checkRectangles n rs g h else
    Frozen.checkRectangles n rs g h

theorem rectangles_iff {n : Nat} (hn : tiled n) {rs : List Rectangle} {c : Config Bool}
    (hc : Represents rs c) (g : Grid) (h : Pattern) :
    checkRectangles n rs g h = true ↔ Occurs (Rule.ofNat n) c g h := by
  unfold checkRectangles
  by_cases ha : n ∈ Affine.rules
  · rw [if_pos ha,Affine.rectangles_iff ha hc]
  rw [if_neg ha]
  by_cases hw : n ∈ rules
  · rw [if_pos hw,search_iff hw (Affine.period_pos rs) (Affine.read_tame hc),Affine.read_eq hc]
  rw [if_neg hw]
  split
  next hs => exact Short.rectangles_iff hs hc g h
  next hs => exact Frozen.rectangles_iff (by simpa [tiled,ha,hw,hs] using hn) hc g h

def checkFinite (n : Nat) (b : Bool) (g : Grid) (h : Pattern) (s : Sites) : Bool :=
  if Affine.combined n then Affine.checkFinite n b g h s else
    search (radiusOf s) 1 n (FiniteOrbit.start b s) g h

theorem finite_iff {n : Nat} (hn : uniform n) (b : Bool) (g : Grid) (h : Pattern) (s : Sites) :
    checkFinite n b g h s = true ↔ Occurs (Rule.ofNat n) (FiniteOrbit.start b s) g h := by
  unfold checkFinite
  split
  next ha => exact Affine.finite_iff ha b g h s
  next ha =>
    have hw : n ∈ rules := by simpa [uniform,ha] using hn
    exact search_iff hw (by decide) (Affine.finite_tame b s) g h

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The two additional families contribute sixteen and two classes.
All their rules already occur in the uniform confinement count. -/
theorem additional :
    Frozen.rules.map Short.wolfram = [3888,207] ∧
    Frozen.rules.map Weak.exchange = Frozen.rules ∧
    (Weak.classes.filter Short.rules.contains).length = 16 ∧
    (Weak.catalogue.filter Short.rules.contains).length = 32 ∧
    (Weak.classes.filter Frozen.rules.contains).length = 2 ∧
    (Weak.catalogue.filter Frozen.rules.contains).length = 2 ∧
    (Short.rules ++ Frozen.rules).all Detector.Counts.Diamond.extended = true := by
  decide +kernel

/-- The first four walk rules add two exchange classes to the uniform
count. Every tiled case lies outside the positive occurrence census
and its colour exchanges. -/
theorem classification :
    rules.map Weak.exchange = [2048,4094,2080,4030,4095,0,4032,63] ∧
    rules.filter (fun n => !(Affine.combined n)) = [4094,2048,4030,2080] ∧
    rules.filter Detector.Counts.Diamond.extended = [0,4095,4032,63] ∧
    ((Weak.withExchanges Weak.allRules).filter tiled).isEmpty = true ∧
    (Weak.classes.filter tiled).length = 26 ∧ (Weak.catalogue.filter tiled).length = 46 ∧
    (Weak.classes.filter uniform).length = 809 ∧ (Weak.catalogue.filter uniform).length = 1584 := by
  decide +kernel
end

theorem tiled_decisions :
    (Weak.classes.filter tiled).length = 26 ∧ (Weak.catalogue.filter tiled).length = 46 ∧
    ∀ n ∈ Weak.catalogue.filter tiled, ∀ rs c, Represents rs c → ∀ g h,
      checkRectangles n rs g h = true ↔ Occurs (Rule.ofNat n) c g h :=
  ⟨classification.2.2.2.2.1,classification.2.2.2.2.2.1,
    fun _ m _ _ hc => rectangles_iff (List.mem_filter.mp m).2 hc⟩

theorem uniform_decisions :
    (Weak.classes.filter uniform).length = 809 ∧ (Weak.catalogue.filter uniform).length = 1584 ∧
    ∀ n ∈ Weak.catalogue.filter uniform, ∀ b g h s,
      checkFinite n b g h s = true ↔ Occurs (Rule.ofNat n) (FiniteOrbit.start b s) g h :=
  ⟨classification.2.2.2.2.2.2.1,classification.2.2.2.2.2.2.2,
    fun _ m => finite_iff (List.mem_filter.mp m).2⟩

theorem not_weak {n : Nat} (hn : tiled n)
    (admitted : (Weak.Instance → List Rectangle) → Prop)
    (effective : (Weak.Instance → Bool) → Prop)
    (undecidable : ¬∃ d, effective d ∧ ∀ z, d z = true ↔ z.halts)
    (compose : ∀ E, admitted E → ∀ g h, effective (fun z => checkRectangles n (E z) g h)) :
    ¬Affine.WeakBy admitted n := by
  rintro ⟨E,g,h,he,reduction⟩
  refine undecidable ⟨_,compose E he g h,?_⟩
  intro z
  obtain ⟨_,hc,iff⟩ := reduction z
  exact (rectangles_iff hn hc g h).trans iff.symm

#print axioms additional
#print axioms tiled_decisions
#print axioms uniform_decisions
#print axioms not_weak
end CA.Walk

namespace CA.Walk.Examples
open GridCarry Weak.Rectangles

private def point (x y t : Int) : Grid := ⟨⟨x,y,t⟩,[]⟩
private def seam : List Rectangle :=
  [⟨none,some 0,none,none,⟨1,1,[[false]]⟩⟩,
   ⟨some 0,none,none,none,⟨2,1,[[true,false]]⟩⟩]

-- At odd time the four-neighbour rule misses the origin of a singleton.
#guard checkFinite 4094 false (point 0 0 3) [(0,0,true)] [(0,0)]
#guard checkFinite 4030 false (point 0 0 3) [(0,0,false),(1,0,true)] [(0,0)]
#guard checkFinite 2080 true (point 0 0 3) [(0,0,true),(1,0,false)] [(0,0)]
#guard checkFinite 2048 true (point (-4) 0 4) [(0,0,false)] [(0,0)]

-- Signed grid coefficients, a tiled seam, and several bits at one anchor.
#guard checkRectangles 4094 seam ⟨⟨-1,0,-1⟩,[⟨0,0,-2⟩]⟩ [(0,0,true),(-2,0,false)]
#guard !checkRectangles 4030 seam ⟨zero,[⟨1,0,1⟩]⟩ [(0,0,true),(0,0,false)]
#guard !checkRectangles 4094 seam (point 0 0 (-1)) []

-- Constants preserve the input at time zero. Identity and negation
-- also exercise the grid search when time is restricted to one parity.
#guard checkRectangles 0 seam (point 0 0 0) [(0,0,true)]
#guard !checkRectangles 0 seam (point 0 0 1) [(0,0,true)]
#guard checkRectangles 4095 seam (point (-1) 0 2) [(0,0,true)]
#guard checkRectangles 4032 seam (point 0 0 5) [(0,0,true),(1,0,false)]
#guard !checkRectangles 63 seam ⟨zero,[⟨0,0,2⟩]⟩ [(0,0,false)]
#guard checkRectangles 63 seam ⟨⟨0,0,-1⟩,[⟨0,0,2⟩]⟩ [(0,0,false),(1,0,true)]

-- At this seam the column at x = 0 is live, with equal vertical
-- neighbours. Closed-cross NOR kills it, while equal pairs persist.
#guard !checkRectangles 1 seam (point 0 0 1) [(0,0,true)]
#guard checkRectangles 4000 seam (point 0 0 1) [(0,0,true)]
#guard checkRectangles 95 seam (point 0 0 1) [(0,0,false)]

end CA.Walk.Examples
