import GateBounds
import HCross

/-! A composition theorem for arbitrary finite layers of pieces.
The grouping and number of pieces may change at every time. All support
conditions concern the earlier end of each step only. -/
namespace CA.Gate.Assembly
open CA.Gate

abbrev Evolve := Scene → Scene

def empty : Scene := fun _ _ => false
def join (s t : Scene) : Scene := fun x y => s x y || t x y
def cover : List Scene → Scene
  | [] => empty
  | s::l => join s (cover l)

def SeparateAt (d : Int) (s t : Scene) : Prop :=
  ∀ x y, s x y = true → ∀ u v, t u v = true → ¬ Close d (x,y) (u,v)

def Radius (d : Int) (f : Evolve) : Prop :=
  ∀ s t x y, (∀ i j, Close d (x,y) (i,j) → s i j = t i j) → f s x y = f t x y

/-- Enclosing support in a finite diamond states precisely what is needed
for a finite perturbation of the empty plane. -/
def Bounded (s : Scene) : Prop :=
  ∃ n : Nat, ∀ x y : Int, n < dist x y → s x y = false

theorem separated_draw (s t : Sites) (h : Separate s t) :
    SeparateAt 4 (draw s) (draw t) := by
  intro x y hs u v ht
  exact h (x,y) (of_decide_eq_true hs) (u,v) (of_decide_eq_true ht)

theorem draw_cover (l : List Sites) : draw l.flatten = cover (l.map draw) := by
  induction l with
  | nil => funext x y; simp [cover,empty,draw]
  | cons a l ih =>
    funext x y
    simp only [List.flatten_cons,List.map_cons,cover,join,←ih]
    simp [draw]

theorem drawn (s : Sites) : Bounded (draw s) := by
  induction s with
  | nil => exact ⟨0,fun _ _ _ => rfl⟩
  | cons z s ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max n (dist z.1 z.2),?_⟩
    intro x y far
    have hz : (x,y) ≠ z := by
      rintro rfl
      simp only at far
      omega
    have hs := h x y (by omega)
    simpa [draw,hz] using hs

theorem bounded_cover (l : List Scene) (h : ∀ s ∈ l, Bounded s) :
    Bounded (cover l) := by
  induction l with
  | nil => exact ⟨0,fun _ _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨m,u⟩ := h a (by simp)
    obtain ⟨n,v⟩ := ih (by intro s hs; exact h s (by simp [hs]))
    refine ⟨max m n,?_⟩
    intro x y far
    simp only [cover,join,u x y (by omega),v x y (by omega),Bool.or_self]

theorem member_cover (l : List Scene) (x y : Int) :
    cover l x y = true ↔ ∃ p ∈ l, p x y = true := by
  induction l with
  | nil => simp [cover,empty]
  | cons a l ih => simp [cover,join,ih]

theorem two (d : Int) (f : Evolve) (locality : Radius d f)
    (quiet : f empty = empty) (s t : Scene) (h : SeparateAt (d+d) s t) :
    f (join s t) = join (f s) (f t) := by
  funext x y
  by_cases hit : ∃ i j, Close d (x,y) (i,j) ∧ s i j = true
  · obtain ⟨i,j,close,p⟩ := hit
    have other : ∀ u v, Close d (x,y) (u,v) → t u v = false := by
      intro u v near
      cases b : t u v
      · rfl
      · exact False.elim (h i j p u v b (by simp only [Close] at close near ⊢; omega))
    have off : f t x y = false := by
      rw [locality t empty x y other,quiet]; rfl
    rw [locality (join s t) s x y (by
      intro u v near
      simp [join,other u v near])]
    simp [join,off]
  · have other : ∀ u v, Close d (x,y) (u,v) → s u v = false := by
      intro u v near
      cases b : s u v
      · rfl
      · exact False.elim (hit ⟨u,v,near,b⟩)
    have off : f s x y = false := by
      rw [locality s empty x y other,quiet]; rfl
    rw [locality (join s t) t x y (by
      intro u v near
      simp [join,other u v near])]
    simp [join,off]

theorem many (d : Int) (f : Evolve) (locality : Radius d f)
    (quiet : f empty = empty) (l : List Scene)
    (h : l.Pairwise (SeparateAt (d+d))) :
    f (cover l) = cover (l.map f) := by
  induction l with
  | nil => exact quiet
  | cons a l ih =>
    obtain ⟨far,rest⟩ := List.pairwise_cons.mp h
    have sep : SeparateAt (d+d) a (cover l) := by
      intro x y ha u v hb
      obtain ⟨p,hp,huv⟩ := (member_cover l u v).mp hb
      exact far _ hp x y ha u v huv
    rw [cover,two d f locality quiet a _ sep,ih rest,List.map_cons,cover]

/-- The payloads on either side of a cut may be regrouped using equality
of the covered scenes. Sources and targets need not share a fixed indexing. -/
structure Cut (d : Int) (f : Evolve) (p q : Scene) where
  cells : List (Scene × Scene)
  source : cover (cells.map Prod.fst) = p
  target : cover (cells.map Prod.snd) = q
  separate : (cells.map Prod.fst).Pairwise (SeparateAt (d+d))
  local_run : ∀ c ∈ cells, f c.1 = c.2

theorem Cut.run {d : Int} {f : Evolve} {p q : Scene} (w : Cut d f p q)
    (locality : Radius d f) (quiet : f empty = empty) : f p = q := by
  rcases w with ⟨cells,rfl,rfl,sep,run⟩
  rw [many _ _ locality quiet _ sep,List.map_map]
  apply congrArg cover
  apply List.map_congr_left
  exact run

theorem Cut.bounded {d : Int} {f : Evolve} {p q : Scene} (w : Cut d f p q)
    (h : ∀ c ∈ w.cells, Bounded c.1) : Bounded p := by
  rw [←w.source]
  apply bounded_cover
  intro s hs
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hs
  exact h c hc

#print axioms two
#print axioms many
#print axioms Cut.run
end CA.Gate.Assembly

namespace CA.Gate.Assembly
open CA.Gate

def background (t : Nat) : Bool := decide (t%2=1)
def encode (t : Nat) (s : Scene) : Scene := fun x y => background t ^^ s x y
def tick (r t : Nat) (s : Scene) : Scene :=
  encode (t+1) ((Rule.ofNat r).ca.step (encode t s))

theorem involution (t : Nat) (s : Scene) : encode t (encode t s) = s := by
  funext x y
  simp [encode]

theorem start (s : Scene) : encode 0 s = s := by
  funext x y
  simp [encode,background]

theorem tick_local (r t : Nat) : Radius 1 (tick r t) := by
  intro s q x y h
  unfold tick
  apply congrArg (fun z => background (t+1) ^^ z)
  apply light1
  intro i j close
  simp only [encode,h i j close]

theorem tick_blank (r : Nat) (hr : r ∈ [453,461]) (t : Nat) :
    tick r t empty = empty := by
  have e : background (t+1) = !background t := by
    simp only [background]
    by_cases h : t%2=1
    · rw [decide_eq_true h,decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_false h,decide_eq_true (by omega)]
      rfl
  funext x y
  simp only [tick,encode,empty,Rule.step_eq,Bool.xor_false,e]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> cases background t <;> rfl

theorem diagonal_blank (r : Nat) (hr : r ∈ [453,461]) :
    run r 2 empty = empty := by
  funext x y
  exact blank2 r hr x y

theorem diagonal_history (r : Nat) (hr : r ∈ [453,461]) (v : Nat → Scene)
    (w : ∀ t, Cut 2 (run r 2) (v t) (v (t+1))) (t : Nat) :
    run r (2*t) (v 0) = v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,show run r (2*t+2) (v 0) =
        run r 2 (run r (2*t) (v 0)) from iter_add _ _ _ _,ih]
    exact (w t).run (light2 r) (diagonal_blank _ hr)

theorem physical_history (r : Nat) (hr : r ∈ [453,461]) (v : Nat → Scene)
    (w : ∀ t, Cut 1 (tick r t) (v t) (v (t+1))) (t : Nat) :
    run r t (v 0) = encode t (v t) := by
  induction t with
  | zero => exact (start _).symm
  | succ t ih =>
    have h := (w t).run (tick_local r t) (tick_blank r hr t)
    rw [show run r (t+1) (v 0) =
        run r 1 (run r t (v 0)) from iter_add _ _ _ _,ih,←h,tick,involution]
    rfl

/-- A finite initial scene and an unbounded sequence of possibly regrouped
cuts. The observation grid does not depend on the schedule. -/
theorem assembled (r : Nat) (hr : r ∈ [453,461]) (v : Nat → Scene)
    (w : ∀ t, Cut 2 (run r 2) (v t) (v (t+1)))
    (finite : ∀ c ∈ (w 0).cells, Bounded c.1) :
    Bounded (v 0) ∧ (∀ t, run r (2*t) (v 0) = v t) ∧
    ((∃ t, run r (2*t) (v 0) 0 0 = true) ↔ ∃ t, v t 0 0 = true) := by
  refine ⟨(w 0).bounded finite,diagonal_history r hr v w,?_⟩
  simp only [diagonal_history r hr v w]

#print axioms physical_history
#print axioms diagonal_history
#print axioms assembled
end CA.Gate.Assembly

namespace CA.Gate.Assembly
open CA.Gate

theorem cover_one (p : Scene) : cover [p] = p := by
  funext x y
  simp [cover,join,empty]

def singleton {d : Int} {f : Evolve} {p q : Scene} (h : f p = q) : Cut d f p q where
  cells := [(p,q)]
  source := cover_one _
  target := cover_one _
  separate := by simp
  local_run := by
    intro c hc
    simp only [List.mem_singleton] at hc
    subst c
    exact h

end CA.Gate.Assembly
