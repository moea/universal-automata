import FrozenRules
import WalkAutomaton

/-! A site has a private witness d for the capped distance. Read its
digits alongside the common query digits. The automata for the closed
cross check presence at d and absence at d-1. A stationary walk checks
the colour after d or d+t toggles. Only the two arithmetic carries and
the comparison of the discarded parts of d and t need extra storage. -/
namespace CA.Frozen
open FiniteOrbit

structure Site where
  order : Ordering
  borrow : Bool
  carry : Bool
  now : Walk.State
  prev : Walk.State
  bit : Walk.State
  deriving DecidableEq

private def rank (o : Ordering) (d t : Nat) :=
  if d = t then o else if d < t then Ordering.lt else Ordering.gt

private def before (R p : Nat) (b : Bool) (s : Walk.State) (x y : Int) (d : Nat) :=
  (b = true ∧ d = 0) ∨ Walk.Matches .closed R p s x y (d-b.toNat)

private def test (R p n : Nat) (s : Site) (x y : Int) (t d : Nat) :=
  rank s.order d t ≠ .gt ∧
    (rank s.order d t = .eq ∨ Walk.Matches .closed R p s.now x y d) ∧
    before R p s.borrow s.prev x y d ∧
    Walk.Matches .stationary R p s.bit x y (d + extra n t + s.carry.toNat)

def Holds (R p n : Nat) (s : Site) (x y : Int) (t : Nat) := ∃ d, test R p n s x y t d

def advance (R p n : Nat) (s : Site) (i j : Int) (k l : Nat) : Site :=
  let u := l + extra n k + s.carry.toNat
  ⟨rank s.order l k,s.borrow && (l == 0),decide (2 ≤ u),
   Walk.advance .closed R p s.now i j l,
   Walk.advance .closed R p s.prev i j ((l+2-s.borrow.toNat)%2),
   Walk.advance .stationary R p s.bit i j (u%2)⟩

private theorem rank_eq (o : Ordering) (d t : Nat) {l k : Nat} (hl : l ≤ 1) (hk : k ≤ 1) :
    rank (rank o l k) d t = rank o (2*d+l) (2*t+k) := by
  by_cases e : d = t
  · subst d; simp [rank]
  by_cases h : d < t
  · simp [rank,e,h,show 2*d+l ≠ 2*t+k by omega,show 2*d+l < 2*t+k by omega]
  · simp [rank,e,h,show 2*d+l ≠ 2*t+k by omega,show ¬2*d+l < 2*t+k by omega]

private theorem before_iff {R p : Nat} (pos : 0 < R) (hp : 0 < p) (b : Bool)
    (s : Walk.State) {i j : Int} {l : Nat} (i0 : 0 ≤ i) (i1 : i ≤ 1)
    (j0 : 0 ≤ j) (j1 : j ≤ 1) (hl : l ≤ 1) (x y : Int) (d : Nat) :
    before R p (b && (l == 0)) (Walk.advance .closed R p s i j ((l+2-b.toNat)%2)) x y d ↔
    before R p b s (2*x+i) (2*y+j) (2*d+l) := by
  rw [before, before, Walk.advance_iff pos hp _ _ i0 i1 j0 j1 (by omega)]
  rcases (show l = 0 ∨ l = 1 by omega) with rfl|rfl <;> cases b <;> simp
  by_cases z : d = 0
  · simp [z]
  rw [show 2*(d-1)+1 = 2*d-1 by omega,show (2*d=0) = (d=0) by apply propext; omega]

private theorem add_digits (n : Nat) (c : Bool) (t d : Nat) {l k : Nat}
    (hl : l ≤ 1) (hk : k ≤ 1) :
    let u := l + extra n k + c.toNat
    2*(d+extra n t+(decide (2 ≤ u)).toNat) + u%2 =
      2*d+l+extra n (2*t+k)+c.toNat := by
  dsimp
  by_cases a : 2 ≤ l + extra n k + c.toNat
  · rw [decide_eq_true a]
    cases c <;> by_cases h : n = 95 <;> simp [extra,h] at * <;> omega
  · rw [decide_eq_false a]
    cases c <;> by_cases h : n = 95 <;> simp [extra,h] at * <;> omega

private theorem test_iff {R p : Nat} (pos : 0 < R) (hp : 0 < p) (n : Nat)
    (s : Site) {i j : Int} {k l : Nat} (i0 : 0 ≤ i) (i1 : i ≤ 1)
    (j0 : 0 ≤ j) (j1 : j ≤ 1) (hk : k ≤ 1) (hl : l ≤ 1)
    (x y : Int) (t d : Nat) :
    test R p n (advance R p n s i j k l) x y t d ↔
    test R p n s (2*x+i) (2*y+j) (2*t+k) (2*d+l) := by
  simp only [test,advance,rank_eq _ _ _ hl hk,before_iff pos hp _ _ i0 i1 j0 j1 hl,
    Walk.advance_iff pos hp .closed _ i0 i1 j0 j1 hl]
  rw [Walk.advance_iff pos hp .stationary _ i0 i1 j0 j1 (by omega),add_digits _ _ _ _ hl hk]

theorem advance_iff {R p : Nat} (pos : 0 < R) (hp : 0 < p) (n : Nat)
    (s : Site) {i j : Int} {k : Nat} (i0 : 0 ≤ i) (i1 : i ≤ 1)
    (j0 : 0 ≤ j) (j1 : j ≤ 1) (hk : k ≤ 1) (x y : Int) (t : Nat) :
    (Holds R p n (advance R p n s i j k 0) x y t ∨
     Holds R p n (advance R p n s i j k 1) x y t) ↔
    Holds R p n s (2*x+i) (2*y+j) (2*t+k) := by
  have low := test_iff pos hp n s i0 i1 j0 j1 hk (show 0 ≤ 1 by decide) x y t
  have high := test_iff pos hp n s i0 i1 j0 j1 hk (Nat.le_refl _) x y t
  constructor
  · rintro (⟨d,h⟩ | ⟨d,h⟩)
    · exact ⟨_,(low d).mp h⟩
    · exact ⟨_,(high d).mp h⟩
  · rintro ⟨d,h⟩
    rcases (show d = 2*(d/2)+0 ∨ d = 2*(d/2)+1 by omega) with e|e
    · exact .inl ⟨_,(low (d/2)).mpr (by rwa [←e])⟩
    · exact .inr ⟨_,(high (d/2)).mpr (by rwa [←e])⟩

private def origin (b : Bool) : Pattern := [(0,0,b)]

private def move (c : Config Bool) (a : Int × Int × Bool) : Config Bool :=
  fun x y => c (x+a.1) (y+a.2.1)

def initial (R p : Nat) (c : Config Bool) (a : Int × Int × Bool) : Site :=
  ⟨.eq,true,false,
    Walk.initial R p 4094 (move (seeds c) a) (origin true),
    Walk.initial R p 4094 (move (seeds c) a) (origin false),
    Walk.initial R p 63 (move c a) (origin a.2.2)⟩

private theorem move_iter (r : Rule) (c : Config Bool) (a : Int × Int × Bool) (t : Nat) :
    iter r.ca.step t (move c a) = move (iter r.ca.step t c) a := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    have e : r.ca.step (move c a) = move (r.ca.step c) a := by
      funext x y
      simp only [move,Automaton.step,Int.add_right_comm x a.1,Int.add_right_comm y a.2.1]
    rw [iter,e,ih,iter]

private theorem walk_iff {w p m : Nat} (hp : 0 < p) (hm : m ∈ Walk.rules)
    {c : Config Bool} (a : Int × Int × Bool) (hc : Affine.Tame w p (move c a))
    (b : Bool) (x y : Int) (t : Nat) :
    Walk.Matches (Walk.kind m) (w+1) p (Walk.initial (w+1) p m (move c a) (origin b)) x y t ↔
      iter (Rule.ofNat m).ca.step t c (x+a.1) (y+a.2.1) = b := by
  have h := Walk.initial_iff hm hp hc (origin b) x y t
  rw [show Affine.extentFor w (origin b) = w+1 by rfl] at h
  simpa only [origin,List.forall_mem_singleton,Int.add_zero,move_iter] using h

private theorem tame {r p : Nat} {c : Config Bool} (hc : Affine.Tame r p c)
    {h : Pattern} {a : Int × Int × Bool} (ha : a ∈ h) :
    Affine.Tame (width (r+1) h) p (move c a) ∧
    Affine.Tame (width (r+1) h) p (move (seeds c) a) := by
  have off := radius_spec (x := a.1) (y := a.2.1) (ps := offsets h)
    (List.mem_map.mpr ⟨a,ha,rfl⟩)
  constructor
  · intro x z y v hx hy
    exact hc _ _ _ _ (Affine.translate hx (by unfold width; omega))
      (Affine.translate hy (by unfold width; omega))
  · intro x z y v hx hy
    simp only [move,seeds,Int.sub_eq_add_neg,Int.add_assoc]
    congr 1 <;> apply hc <;> apply Affine.translate <;> first
      | exact hx
      | exact hy
      | unfold width; omega

private theorem rank_le (d t : Nat) : rank .eq d t ≠ .gt ↔ d ≤ t := by
  unfold rank
  split <;> (try split) <;> simp <;> omega

private theorem rank_same (d t : Nat) : rank .eq d t = .eq ↔ d = t := by
  unfold rank
  split <;> (try split) <;> simp_all

theorem initial_iff {r p n : Nat} (hn : n ∈ rules) (hp : 0 < p)
    {c : Config Bool} (hc : Affine.Tame r p c) {h : Pattern}
    {a : Int × Int × Bool} (ha : a ∈ h) (x y : Int) (t : Nat) :
    Holds (width (r+1) h+1) p n (initial (width (r+1) h+1) p c a) x y t ↔
      iter (Rule.ofNat n).ca.step t c (x+a.1) (y+a.2.1) = a.2.2 := by
  obtain ⟨src,seed⟩ := tame hc ha
  have closed := walk_iff hp (m := 4094) (by decide) a seed
  have single := walk_iff hp (m := 63) (by decide) a src
  rw [show Walk.kind 4094 = .closed by rfl] at closed
  rw [show Walk.kind 63 = .stationary by rfl] at single
  simp only [Holds,test,initial,before,rank_le,rank_same,closed,single,Bool.toNat_false,
    Bool.toNat_true,Nat.add_zero,true_and,colour hn,Capped,reached,and_assoc]

private def atZero (R p : Nat) (s : Site) (x y : Int) : Bool :=
  decide (s.order ≠ .gt) &&
  (decide (s.order = .eq) || Walk.atZero R p s.now x y) &&
  (s.borrow || Walk.atZero R p s.prev x y) &&
  Walk.atZero R p (Walk.advance .stationary R p s.bit (x%2) (y%2) s.carry.toNat) (x/2) (y/2)

private theorem atZero_iff {R p : Nat} (pos : 0 < R) (hp : 0 < p) (n : Nat) (s : Site)
    (x y : Int) : atZero R p s x y = true ↔ Holds R p n s x y 0 := by
  have z : Holds R p n s x y 0 ↔ test R p n s x y 0 0 := by
    constructor
    · rintro ⟨d,h⟩
      have le := h.1
      have e : d = 0 := by
        by_cases ne : d = 0
        · exact ne
        simp [rank,ne] at le
      exact e ▸ h
    · exact fun h => ⟨0,h⟩
  have bit := Walk.advance_iff pos hp .stationary s.bit
    (show 0 ≤ x%2 by omega) (by omega) (show 0 ≤ y%2 by omega) (by omega)
    (show s.carry.toNat ≤ 1 by cases s.carry <;> decide) (x/2) (y/2) 0
  rw [show 2*(x/2)+x%2 = x by omega,show 2*(y/2)+y%2 = y by omega] at bit
  simp only [atZero,z,test,before,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Walk.atZero_iff .closed R p s.now,Walk.atZero_iff .closed R p s.prev,
    Walk.atZero_iff .stationary R p (Walk.advance ..),bit,rank,if_true,
    show extra n 0 = 0 by simp [extra],Nat.mul_zero,Nat.zero_add,Nat.zero_sub,and_true,and_assoc]

/-- At a grid carry, finish each distance guess separately. -/
def finish (R p n : Nat) (s : Site) (x y : Int) (t : Nat) : Bool :=
  if t = 0 then atZero R p s x y else
    finish R p n (advance R p n s (x%2) (y%2) (t%2) 0) (x/2) (y/2) (t/2) ||
    finish R p n (advance R p n s (x%2) (y%2) (t%2) 1) (x/2) (y/2) (t/2)
termination_by t
decreasing_by all_goals omega

theorem finish_iff {R p : Nat} (pos : 0 < R) (hp : 0 < p) (n : Nat)
    (s : Site) (x y : Int) (t : Nat) :
    finish R p n s x y t = true ↔ Holds R p n s x y t := by
  induction t using Nat.strongRecOn generalizing s x y with
  | ind t ih =>
    rw [finish]
    split
    · subst t; exact atZero_iff pos hp n s x y
    · simp only [Bool.or_eq_true,ih (t/2) (by omega)]
      rw [advance_iff pos hp n s (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [show 2*(x/2)+x%2 = x by omega,show 2*(y/2)+y%2 = y by omega,
        show 2*(t/2)+t%2 = t by omega]

def Good (R p : Nat) (s : Site) : Prop :=
  Walk.Good R p 1 s.now ∧ Walk.Good R p 1 s.prev ∧ Walk.Good R p 1 s.bit

theorem initial_good (R p : Nat) (c : Config Bool) (a : Int × Int × Bool) :
    Good R p (initial R p c a) :=
  ⟨Walk.initial_good _ _ _ _ (origin _),Walk.initial_good _ _ _ _ (origin _),
    Walk.initial_good _ _ _ _ (origin _)⟩

theorem advance_good {R p : Nat} {s : Site} (hs : Good R p s)
    (n : Nat) (i j : Int) (k l : Nat) : Good R p (advance R p n s i j k l) :=
  ⟨Walk.advance_good _ hs.1 _ _ _,Walk.advance_good _ hs.2.1 _ _ _,
    Walk.advance_good _ hs.2.2 _ _ _⟩

def stateBound (R p : Nat) :=
  let w := Walk.stateBound R p 1
  3 * (2 * (2 * (w * (w * w))))

theorem finite_states (R p : Nat) :
    ∃ pool : List Site, pool.length = stateBound R p ∧ ∀ s, Good R p s → s ∈ pool := by
  obtain ⟨a,len,cover⟩ := Walk.finite_states R p 1
  let orders := [Ordering.lt,.eq,.gt]
  let bits := [false,true]
  let ws := Affine.pairs Prod.mk a (Affine.pairs Prod.mk a a)
  let body := Affine.pairs Prod.mk bits (Affine.pairs Prod.mk bits ws)
  let build := fun (o : Ordering) (v : Bool × Bool × Walk.State × Walk.State × Walk.State) =>
    Site.mk o v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  refine ⟨Affine.pairs build orders body,?_,?_⟩
  · simp only [body,ws,Affine.pairs_length,len,stateBound]; rfl
  · rintro ⟨o,b,d,u,v,w⟩ ⟨hu,hv,hw⟩
    have bo (bit : Bool) : bit ∈ bits := by cases bit <;> decide
    have oo : o ∈ orders := by cases o <;> decide
    exact Affine.mem_pairs build oo (Affine.mem_pairs Prod.mk (bo b)
      (Affine.mem_pairs Prod.mk (bo d) (Affine.mem_pairs Prod.mk (cover u hu)
        (Affine.mem_pairs Prod.mk (cover v hv) (cover w hw)))))

end CA.Frozen
