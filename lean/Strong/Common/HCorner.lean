import HJoin
/-! Exact projection ranges of the chosen geometric envelopes, as opposed
to the generally smaller sets of live cells. Measured relative to the corner. -/
namespace CA.Wire
open Gate Stage
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

structure Band (a : Link) (f : Point → Int) (lo hi low high : Int) : Prop where
  fixed : ∀ p, a.fixed p → lo ≤ f p ∧ f p ≤ hi
  moving : ∀ i p, a.moving i p → low ≤ f p ∧ f p ≤ high

theorem Band.chain {a b : Link} {proj : Point → Int} {x y u v : Int}
    (h : Band a proj x y u v) (g : Band b proj x y u v) :
    Band (chain a b) proj x y u v := by
  constructor
  · intro p e
    exact Or.elim e (h.fixed p) (g.fixed p)
  · intro i p e
    exact Or.elim e (h.moving i p) (g.moving _ p)

theorem turn_band (x y : Int) (m : Frame) (a : Box) (f : Point → Int) (l r u v : Int)
    (h : ∀ p, Close 48 ((Rigid.mk (x,y) m).atPoint a.center) p → l ≤ f p ∧ f p ≤ r) :
    Band (turn x y m a).wire f l r u v := ⟨h,fun _ _ z => False.elim z⟩

theorem move_band (x y : Int) (m : Frame) (s : Bool) (n : Nat)
    (f : Point → Int) (l r u v : Int)
    (h : ∀ i p, 0 ≤ i → i ≤ (n:Int) → Close 11 (alongLine (x,y) m i) p →
       u ≤ f p ∧ f p ≤ v) :
    Band (move x y m s n).wire f l r u v :=
  ⟨fun _ z => False.elim z,fun i p hz => h i p hz.1 hz.2.1 hz.2.2⟩

def edgeMin : Bool → Bool → Int
  | true,true => -70
  | true,false => -18
  | false,true => -234
  | false,false => -58

def edgeMax : Bool → Bool → Int
  | true,true => 48
  | true,false => 216
  | false,true => 224
  | false,false => 392

theorem corner_bounds (s t : Bool) :
    Band (elbow s t 0 0) east (edgeMin s t) (if t then 26 else 224) (-523)
      (if t then 11 else 187) ∧
    Band (elbow s t 0 0) (if s then north else south) (-48) (edgeMax s t) (-11) 523 := by
  cases s <;> cases t <;> simp only [elbow,Bool.false_eq_true,ite_false,ite_true,edgeMin,edgeMax]
  all_goals constructor
  all_goals simp only [Staged,List.map_cons,List.map_nil,series]
  all_goals repeat' apply Band.chain
  all_goals first | apply move_band | apply turn_band
  all_goals simp [Close,Rigid.atPoint,Frame.act,alongLine,h,u,d,east,north,south]
  all_goals intros; omega

end CA.Wire
