import PortLayout

/-! Nine actual storage lines on the same plane, translated into the
coordinates of the layout. Both the port interactions and the finite
lists of unrelated flights run in parallel. -/
namespace CA.Echo.Port.Cross.Layout
open Gate.Assembly
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

abbrev Index := Fin 9
abbrev Streams := Index → Stream
def height (i : Index) : Int := (i.val+1 : Int) * (40*2^132)
def place (i : Index) (p : C) : C := Gate.shift (height i-20) (-height i-20) p
def group (f : Index → C) : C := cover ((List.finRange 9).map fun i => place i (f i))

def shifted {r P : Nat} (i : Index) (m : Gate.Movie r P) : Gate.Movie r P where
  first := place i m.first
  last := place i m.last
  finite := by
    obtain ⟨b,h⟩ := m.finite
    refine ⟨b + 2*(height i).natAbs + 40,?_⟩
    intro x y far
    unfold place Gate.shift
    apply h
    unfold Gate.dist at far ⊢
    omega
  transition := by rw [place,place,Gate.run_shift,m.transition]

theorem shifted_at {r P : Nat} (i : Index) (m : Gate.Movie r P) (t : Nat) :
    (shifted i m).frame t = place i (m.frame t) := by
  change Gate.run r (2*t) (place i m.first) = _
  rw [place,Gate.run_shift]
  rfl

def Narrow (p : C) := ∀ x y, p x y = true → -268 ≤ x-y ∧ x-y ≤ 268

theorem spacing : ∀ i j : Index, i ≠ j →
    height i+270 < height j ∨ height j+270 < height i := by decide +kernel

theorem separate {i j : Index} (ne : i ≠ j) {p z : C} (a : Narrow p) (b : Narrow z) :
    SeparateAt 4 (place i p) (place j z) := by
  intro x y hx u v hu close
  unfold place Gate.shift at hx hu
  have one := a _ _ hx
  have two := b _ _ hu
  have apart := spacing i j ne
  simp only [Gate.Close] at close
  omega

def movies {r P : Nat} (f : Index → Gate.Movie r P) :=
  (List.finRange 9).map fun i => shifted i (f i)

theorem isolation {r P : Nat} (f : Index → Gate.Movie r P)
    (small : ∀ i t, t < P → Narrow ((f i).frame t)) :
    Gate.Movie.IsolatedAt (movies f) := by
  intro t ht
  simp only [Gate.Movie.frames,movies,List.map_map,Function.comp_def,shifted_at]
  have unique : (List.finRange 9).Nodup := by decide +kernel
  rw [List.pairwise_map]
  exact unique.imp (fun {i j} ne => separate ne (small i t ht) (small j t ht))

def together {r P : Nat} (hr : r ∈ [453,461]) (f : Index → Gate.Movie r P)
    (small : ∀ i t, t < P → Narrow ((f i).frame t)) : Gate.Movie r P :=
  Gate.Movie.parallel hr (movies f) (isolation f small)

theorem first {r P : Nat} (hr : r ∈ [453,461]) (f : Index → Gate.Movie r P)
    (small : ∀ i t, t < P → Narrow ((f i).frame t)) :
    (together hr f small).first = group fun i => (f i).first := by
  change cover (((List.finRange 9).map fun i => shifted i (f i)).map Gate.Movie.first) = _
  rw [List.map_map]
  rfl

theorem last {r P : Nat} (hr : r ∈ [453,461]) (f : Index → Gate.Movie r P)
    (small : ∀ i t, t < P → Narrow ((f i).frame t)) :
    (together hr f small).last = group fun i => (f i).last := by
  change cover (((List.finRange 9).map fun i => shifted i (f i)).map Gate.Movie.last) = _
  rw [List.map_map]
  rfl

theorem group_join (f g : Index → C) : (group fun i => join (f i) (g i)) =
    join (group f) (group g) := by
  unfold group
  induction List.finRange 9 with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,cover,cover,cover,ih]
    funext x y
    simp only [join,place,Gate.shift]
    simp [Bool.or_assoc,Bool.or_left_comm]

theorem narrow_active (r : Nat) (hr : r ∈ [453,461]) (W A : Streams)
    (ok : ∀ i, Allowed (W i) (A i)) (q d : Nat) (hd : 4 ≤ d) (h : d ≤ 128)
    (i : Index) (t : Nat) (ht : t < d+128) :
    Narrow ((Lead.active (setup r hr) (W i) (A i) (ok i) q d 128 hd
      (by exact Nat.le_trans h (show 128 ≤ 2^176 by decide)) (by decide)).frame t) := by
  intro x y live
  have b := Lead.active_bound (setup r hr) _ _ (ok i) q d 128 hd _ _ t (by omega) x y live
  unfold Lead.zone at b
  omega

theorem narrow_cross (r : Nat) (hr : r ∈ [453,461]) (W : Streams)
    (q : Nat) (b : Inputs) (t : Nat) (i : Index) (u : Nat) (hu : u < 1) :
    Narrow ((cuts r hr i (W i) q b t).frame u) := by
  rw [show u=0 by omega,Gate.Movie.initial]
  intro x y live
  change cover (Lead.spent 176 (W i) q t ::
    beams ((routes i).filter (liveAt t)) b t) x y = true at live
  obtain ⟨p,hp,h⟩ := (member_cover _ _ _).mp live
  rcases List.mem_cons.mp hp with eq|m
  · subst p
    have := Lead.line 176 _ _ x y h
    omega
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
  obtain ⟨mem,ontime⟩ := List.mem_filter.mp hw
  have test := (checks _ _ (checked i)).1 w mem
  simp only [valid,Bool.and_eq_true,Bool.not_eq_true'] at test
  have shape := support w b t test.1.1 x y h
  simp only [liveAt,decide_eq_true_eq] at ontime
  omega

def operating (r : Nat) (hr : r ∈ [453,461]) (W A : Streams)
    (ok : ∀ i, Allowed (W i) (A i)) (q d : Nat) (hd : 4 ≤ d) (h : d ≤ 128) :
    Gate.Movie r (d+128) :=
  together hr _ (narrow_active r hr W A ok q d hd h)

def crossing (r : Nat) (hr : r ∈ [453,461]) (W : Streams)
    (q : Nat) (b : Inputs) (t : Nat) : Gate.Movie r 1 :=
  together hr _ (narrow_cross r hr W q b t)

#print axioms operating
#print axioms crossing
end CA.Echo.Port.Cross.Layout
