import Universal.BlockLower

/-! How many different maps can one fixed finite set of encoded planes support?
For each map we record its image and one output per class of inputs. On a
common image the difference of any two corrected host powers (later minus
earlier) acts by a permutation. Whether such a permutation fixes an output
therefore does not depend on which of the two powers produced it. -/

namespace CA.Typical
open BlockLower

variable {X : Type}

/-- The action of one translated power on a fixed list of encoded planes. -/
def Realized (F : Automaton Bool) (E : X → Config Bool) (f : X → X) : Prop :=
  ∃ (g : Nat) (dx dy : Int), ∀ x i j, iter F.step g (E x) (i+dx) (j+dy) = E (f x) i j

private structure Move where
  t : Nat
  dx : Int
  dy : Int

private def Move.run (p : Move) (F : Automaton Bool) (c : Config Bool) : Config Bool :=
  shift p.dx p.dy (iter F.step p.t c)

private theorem Move.comm (p r : Move) (F : Automaton Bool) (c : Config Bool) :
    p.run F (r.run F c) = r.run F (p.run F c) := by
  unfold Move.run
  rw [iter_shift, iter_shift, ← iter_add, ← iter_add, Nat.add_comm r.t]
  funext x y
  simp only [shift, Int.add_right_comm x p.dx r.dx, Int.add_right_comm y p.dy r.dy]

private theorem Move.factor {p r : Move} (F : Automaton Bool) (h : p.t ≤ r.t) :
    ∃ d : Move, ∀ c, r.run F c = d.run F (p.run F c) := by
  refine ⟨⟨r.t-p.t,r.dx-p.dx,r.dy-p.dy⟩, fun c => ?_⟩
  simp only [Move.run, iter_shift, ← iter_add, Nat.add_sub_of_le h]
  funext x y
  simp only [shift]
  rw [Int.add_assoc, Int.sub_add_cancel, Int.add_assoc, Int.sub_add_cancel]

private theorem enum {Y : Type} (code : Coded X) (k : X → Y) :
    ∃ l : List Y, l.Nodup ∧ ∀ y, y ∈ l ↔ ∃ x, k x = y := by
  have dedup (l : List Y) : ∃ m : List Y, m.Nodup ∧ ∀ y, y ∈ m ↔ y ∈ l := by
    induction l with
    | nil => exact ⟨[], .nil, fun _ => Iff.rfl⟩
    | cons y l ih =>
      obtain ⟨m, hm, e⟩ := ih
      by_cases h : y ∈ m
      · refine ⟨m, hm, fun a => ?_⟩
        rw [List.mem_cons, ← e]
        exact ⟨Or.inr, fun he => he.elim (fun eq => eq ▸ h) id⟩
      · exact ⟨y :: m, List.nodup_cons.mpr ⟨h, hm⟩, fun a => by simp only [List.mem_cons, e]⟩
  obtain ⟨m, hm, he⟩ := dedup ((List.finRange code.m).map (fun i => k (code.dec i)))
  refine ⟨m, hm, fun y => ?_⟩
  rw [he, List.mem_map]
  exact ⟨fun ⟨i,_,e⟩ => ⟨code.dec i,e⟩,
    fun ⟨x,e⟩ => ⟨code.enc x,List.mem_finRange _,by simpa only [code.dec_enc]⟩⟩

/-- On a finite image an onto map admits cancellation. -/
private theorem cancel {Y : Type} {l : List Y} (nd : l.Nodup) (u : Y → Y)
    (onto : ∀ y ∈ l, ∃ x ∈ l, u x = y) {a b : Y} (ha : a ∈ l) (hb : b ∈ l)
    (h : u a = u b) : a = b := by
  classical
  apply Classical.byContradiction
  intro ne
  have sub : l ⊆ (l.erase a).map u := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := onto y hy
    apply List.mem_map.mpr
    by_cases e : z = a
    · exact ⟨b,(List.mem_erase_of_ne (Ne.symm ne)).mpr hb,by rw [e,h]⟩
    · exact ⟨z,(List.mem_erase_of_ne e).mpr hz,rfl⟩
  have bad := nd.length_le_of_subset sub
  rw [List.length_map, List.length_erase_of_mem ha] at bad
  have := List.length_pos_of_mem ha
  omega

private noncomputable def image (f : X → X) : X → Bool := by
  classical
  exact fun z => decide (∃ x, f x = z)

private theorem image_eq {f : X → X} {z : X} : image f z = true ↔ ∃ x, f x = z :=
  by classical exact decide_eq_true_iff

variable {F : Automaton Bool} {E : X → Config Bool} {f g : X → X}

/-- Take all tests that a translated power acts on the same finite image
and fixes a given point. These tests are used to define classes, not stored. -/
private def Keeps (F : Automaton Bool) (E : X → Config Bool) (s : X → Bool) (r : Move) :=
  ∀ x, s x = true → ∃ y, s y = true ∧ r.run F (E x) = E y

private def tests (F : Automaton Bool) (E : X → Config Bool) (s : X → Bool) (z : X)
    (r : Move) : Prop := Keeps F E s r → r.run F (E z) = E z

private theorem difference {p r : Move} (hp : ∀ x, p.run F (E x) = E (f x))
    (hr : ∀ x, r.run F (E x) = E (g x)) (le : p.t ≤ r.t) :
    ∃ d : Move, ∀ x, d.run F (E (f x)) = E (g x) := by
  obtain ⟨d, hd⟩ := Move.factor F le
  exact ⟨d,fun x => by rw [← hp x, ← hd, hr]⟩

private theorem keeps_diff (same : image f = image g) {d : Move}
    (hd : ∀ x, d.run F (E (f x)) = E (g x)) : Keeps F E (image f) d := by
  intro z hz
  obtain ⟨x, rfl⟩ := image_eq.mp hz
  exact ⟨g x, by rw [same]; exact image_eq.mpr ⟨x,rfl⟩, hd x⟩

private theorem tests_eq (code : Coded X) (same : image f = image g) {d : Move}
    (hd : ∀ x, d.run F (E (f x)) = E (g x)) (x : X) :
    tests F E (image f) (f x) = tests F E (image g) (g x) := by
  obtain ⟨l, nd, mem⟩ := enum code (fun a => E (f a))
  have onto : ∀ y ∈ l, ∃ z ∈ l, d.run F z = y := by
    intro y hy
    obtain ⟨a, rfl⟩ := (mem y).mp hy
    have h : image g (f a) = true := by rw [← same]; exact image_eq.mpr ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := image_eq.mp h
    exact ⟨E (f b), (mem _).mpr ⟨b,rfl⟩, by rw [hd, hb]⟩
  rw [← same]
  funext r
  apply propext
  constructor
  · intro h kr
    rw [← hd x, Move.comm, h kr]
  · intro h kr
    obtain ⟨z, hz, e⟩ := kr (f x) (image_eq.mpr ⟨x,rfl⟩)
    obtain ⟨a, rfl⟩ := image_eq.mp hz
    have hmem := (mem _).mpr ⟨a,e.symm⟩
    exact cancel nd (d.run F) onto hmem ((mem _).mpr ⟨x,rfl⟩) (by rw [Move.comm,hd,h kr])

/-- Choose one input per class. -/
private noncomputable def pick {Y : Type} (k : X → Y) (x : X) : X :=
  Classical.choose (show ∃ y, k y = k x from ⟨x,rfl⟩)

private theorem pick_spec {Y : Type} (k : X → Y) (x : X) : k (pick k x) = k x :=
  Classical.choose_spec (show ∃ y, k y = k x from ⟨x,rfl⟩)

private theorem pick_eq {Y : Type} {k : X → Y} {x y : X} (h : k x = k y) :
    pick k x = pick k y := by
  unfold pick
  congr 1
  funext i
  rw [h]

private noncomputable def classes (F : Automaton Bool) (E : X → Config Bool) (f : X → X)
    (x : X) := tests F E (image f) (f x)

/-- The image and the set of outputs on the chosen representatives. -/
noncomputable def tag (F : Automaton Bool) (E : X → Config Bool) (f : X → X) :
    (X → Bool) × (X → Bool) :=
  (image f, image (fun x => f (pick (classes F E f) x)))

private theorem tag_diff (code : Coded X) (inj : Function.Injective E)
    (ht : tag F E f = tag F E g) {d : Move}
    (hd : ∀ x, d.run F (E (f x)) = E (g x)) : f = g := by
  have same : image f = image g := congrArg Prod.fst ht
  have classes_eq : classes F E f = classes F E g := funext (tests_eq code same hd)
  let k := classes F E f
  have outputs : image (fun z => f (pick k z)) = image (fun z => g (pick k z)) := by
    have := congrArg Prod.snd ht
    simp only [tag, ← classes_eq] at this
    exact this
  funext x
  have h : image (fun z => g (pick k z)) (f (pick k x)) = true := by
    rw [← outputs]
    exact image_eq.mpr ⟨x,rfl⟩
  obtain ⟨y, hy⟩ := image_eq.mp h
  have key : k x = k y := by
    rw [← pick_spec k x, ← pick_spec k y]
    change classes F E f (pick k x) = classes F E f (pick k y)
    rw [congrFun classes_eq (pick k y)]
    unfold classes
    rw [same, hy]
  have rep : f (pick k x) = g (pick k x) :=
    hy.symm.trans (congrArg g (pick_eq key).symm)
  have fixed : k (pick k x) d := by
    intro _
    rw [hd,rep]
  rw [pick_spec k x] at fixed
  apply inj
  exact (fixed (keeps_diff same hd)).symm.trans (hd x)

/-- Two subsets of X suffice to encode every action on E(X) induced by a
translated power of a fixed host. No time or translation bound is needed. -/
theorem tag_inj (code : Coded X) {F : Automaton Bool} {E : X → Config Bool}
    (inj : Function.Injective E) {f f' : X → X} (hf : Realized F E f) (hf' : Realized F E f')
    (ht : tag F E f = tag F E f') : f = f' := by
  obtain ⟨t, x, y, p⟩ := hf
  obtain ⟨t', x', y', r⟩ := hf'
  have hp : ∀ a, (Move.mk t x y).run F (E a) = E (f a) :=
    fun a => funext fun i => funext fun j => p a i j
  have hr : ∀ a, (Move.mk t' x' y').run F (E a) = E (f' a) :=
    fun a => funext fun i => funext fun j => r a i j
  rcases Nat.le_total t t' with le | le
  · obtain ⟨d, hd⟩ := difference hp hr le
    exact tag_diff code inj ht hd
  · obtain ⟨d, hd⟩ := difference hr hp le
    exact (tag_diff code inj ht.symm hd).symm

end CA.Typical
