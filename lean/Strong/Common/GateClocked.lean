import GateDevices

/-! A clocked physical composition theorem.
At a clock edge, outputs and inputs must be the very same plane. Within
a slot the only inter-component side condition is spatial separation. -/
namespace CA.Gate
open Assembly

structure Movie (r period : Nat) where
  first : Scene
  last : Scene
  finite : Bounded first
  transition : run r (2*period) first = last

namespace Movie
variable {r P : Nat}

def frame (w : Movie r P) (k : Nat) := run r (2*k) w.first

@[simp] theorem initial (w : Movie r P) : w.frame 0 = w.first := rfl

@[simp] theorem final (w : Movie r P) : w.frame P = w.last := w.transition

theorem advance (w : Movie r P) (k : Nat) : run r 2 (w.frame k) = w.frame (k+1) := by
  unfold frame run
  rw [Nat.mul_succ,iter_add]

def sequence {Q : Nat} (a : Movie r P) (b : Movie r Q) (link : a.last = b.first) :
    Movie r (P+Q) where
  first := a.first
  last := b.last
  finite := a.finite
  transition := by
    rw [Nat.mul_add,show run r (2*P+2*Q) a.first =
        run r (2*Q) (run r (2*P) a.first) from iter_add _ _ _ _,
        a.transition,link,b.transition]

/-- Arbitrary time allocation on each side of an active gate, in any
physical position and orientation, with independent input bits. -/
def gate (g : Device) (a b : Bool) (lead tail : Nat) (p : Point) (m : Frame)
    (hr : g.r = r) (hP : lead+g.len+tail = P) : Movie r P where
  first := draw (pose p m (g.inSites a b lead))
  last := draw (pose p m (g.outSites a b tail))
  finite := drawn _
  transition := by
    subst r
    subst P
    exact transport p m (g.traverse a b lead tail)

theorem gate_before (g : Device) (a b : Bool) (lead tail : Nat)
    (p : Point) (m : Frame) (hr : g.r = r) (hP : lead+g.len+tail = P)
    (j k : Nat) (h : k+j=lead) :
    (gate g a b lead tail p m hr hP).frame k =
      draw (pose p m (g.inSites a b j)) := by
  subst r
  subst lead
  exact transport p m (g.approach a b k j)

theorem gate_after (g : Device) (a b : Bool) (lead tail : Nat)
    (p : Point) (m : Frame) (hr : g.r = r) (hP : lead+g.len+tail = P)
    (k : Nat) :
    (gate g a b lead tail p m hr hP).frame (lead+g.len+k) =
      draw (pose p m (g.outSites a b k)) := by
  subst r
  exact transport p m (g.traverse a b lead k)

/-- A timed segment of an actual H or J ray. -/
def wire (hr : r ∈ [453,461]) (p : Point) (m : Frame) (s : Sites)
    (hs : s=H ∨ s=J) (P : Nat) : Movie r P where
  first := draw (pose p m s)
  last := draw (pose (fly p m P) m s)
  finite := drawn _
  transition := flight r hr p m s hs P

theorem wire_at (hr : r ∈ [453,461]) (p : Point) (m : Frame) (s : Sites)
    (hs : s=H ∨ s=J) (P k : Nat) :
    (wire hr p m s hs P).frame k = draw (pose (fly p m k) m s) :=
  flight r hr p m s hs k

def firstLayer (l : List (Movie r P)) := cover (l.map first)
def lastLayer (l : List (Movie r P)) := cover (l.map last)
def frames (l : List (Movie r P)) (k : Nat) := l.map (fun w => w.frame k)

def IsolatedAt (l : List (Movie r P)) : Prop :=
  ∀ k < P, (frames l k).Pairwise (SeparateAt 4)

theorem first_finite (l : List (Movie r P)) : Bounded (firstLayer l) := by
  apply bounded_cover
  intro s h
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
  exact w.finite

theorem parallel_run (hr : r ∈ [453,461]) (l : List (Movie r P))
    (clear : IsolatedAt l) (k : Nat) (hk : k ≤ P) :
    run r (2*k) (firstLayer l) = cover (frames l k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,show run r (2*k+2) (firstLayer l) =
        run r 2 (run r (2*k) (firstLayer l)) from iter_add _ _ _ _,
        ih (by omega),many 2 _ (light2 r) (diagonal_blank r hr) _ (clear k hk)]
    simp only [frames,List.map_map,Function.comp_def,advance]

def parallel (hr : r ∈ [453,461]) (l : List (Movie r P)) (clear : IsolatedAt l) :
    Movie r P where
  first := firstLayer l
  last := lastLayer l
  finite := first_finite _
  transition := by
    rw [parallel_run hr l clear P (Nat.le_refl _)]
    simp only [frames,final,lastLayer]

end Movie

/-- The lists may have different lengths and group the pulses differently
on either side of a clock edge. A wire cannot be implicitly reset. -/
structure Clocked (r P : Nat) where
  host : r ∈ [453,461]
  positive : 0 < P
  events : Nat → List (Movie r P)
  disjoint : ∀ q, Movie.IsolatedAt (events q)
  handed : ∀ q, Movie.lastLayer (events q) = Movie.firstLayer (events (q+1))

namespace Clocked
variable {r P : Nat}

def seed (C : Clocked r P) := Movie.firstLayer (C.events 0)
theorem bounded (C : Clocked r P) : Bounded C.seed := Movie.first_finite _

theorem edge (C : Clocked r P) (q : Nat) :
    run r (2*(P*q)) C.seed = Movie.firstLayer (C.events q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ,Nat.mul_add,show run r (2*(P*q)+2*P) C.seed =
        run r (2*P) (run r (2*(P*q)) C.seed) from iter_add _ _ _ _,ih]
    exact (Movie.parallel C.host _ (C.disjoint q)).transition.trans (C.handed q)

theorem execute (C : Clocked r P) (q k : Nat) (h : k ≤ P) :
    run r (2*(P*q+k)) C.seed = cover (Movie.frames (C.events q) k) := by
  rw [Nat.mul_add,show run r (2*(P*q)+2*k) C.seed =
      run r (2*k) (run r (2*(P*q)) C.seed) from iter_add _ _ _ _,C.edge]
  exact Movie.parallel_run C.host _ (C.disjoint q) k h

theorem all_even (C : Clocked r P) (t : Nat) :
    run r (2*t) C.seed = cover (Movie.frames (C.events (t/P)) (t%P)) := by
  have h := C.execute (t/P) (t%P) (Nat.le_of_lt (Nat.mod_lt t C.positive))
  rw [Nat.div_add_mod] at h
  exact h

theorem observed (C : Clocked r P) :
    (∃ t, run r (2*t) C.seed 0 0 = true) ↔
      ∃ q k, k<P ∧ ∃ e ∈ C.events q, e.frame k 0 0 = true := by
  constructor
  · rintro ⟨t,ht⟩
    rw [C.all_even] at ht
    obtain ⟨s,hs,bit⟩ := (member_cover _ _ _).mp ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    exact ⟨_,_,Nat.mod_lt t C.positive,e,he,bit⟩
  · rintro ⟨q,k,hk,e,he,bit⟩
    refine ⟨P*q+k,?_⟩
    rw [C.execute _ _ (Nat.le_of_lt hk)]
    exact (member_cover _ _ _).mpr ⟨_,List.mem_map.mpr ⟨_,he,rfl⟩,bit⟩

#print axioms Movie.gate
#print axioms Movie.parallel
#print axioms execute
#print axioms bounded
#print axioms observed
end Clocked
end CA.Gate
