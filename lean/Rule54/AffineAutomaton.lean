import AffineRules
import TiledSections

/-! A finite automaton for pattern matches in the spacetime diagram.
Each prescribed site starts with a translated copy of the same plane.
A low digit of time asks for zero or one update before taking a section
of stride two. This keeps all cut points inside a fixed central interval. -/
namespace CA.Affine
open FiniteOrbit

private theorem translate {r R p : Nat} {x z d : Int} (h : Same R p x z)
    (le : r + d.natAbs ≤ R) : Same r p (x+d) (z+d) := by
  rcases h with rfl | ⟨side, eq⟩
  · exact .inl rfl
  · refine .inr ⟨by omega, ?_⟩
    rw [Int.add_emod, Int.add_emod z, eq]

/-- A spatial digit and a nearest neighbour give offsets from -1 to 2. -/
private theorem scaled {R p : Nat} {x z i : Int} (pos : 0 < R) (h : Same R p x z)
    (lo : -1 ≤ i) (hi : i ≤ 2) : Same R p (2*x+i) (2*z+i) := by
  rcases h with rfl | ⟨side, eq⟩
  · exact .inl rfl
  · refine .inr ⟨by omega, ?_⟩
    rw [Int.add_emod, Int.add_emod (2*z), Int.mul_emod, Int.mul_emod 2 z, eq]

theorem section_tame {R p : Nat} {c : Config Bool} (pos : 0 < R) (hc : Tame R p c)
    (r : Rule) {i j : Int} {k : Nat}
    (i0 : 0 ≤ i) (i1 : i ≤ 1) (j0 : 0 ≤ j) (j1 : j ≤ 1) (k1 : k ≤ 1) :
    Tame R p (sectionAt (iter r.ca.step k c) i j) := by
  intro x z y v hx hy
  have xx (d : Int) (lo : -1 ≤ d) (hi : d ≤ 2) := scaled pos hx lo hi
  have yy (d : Int) (lo : -1 ≤ d) (hi : d ≤ 2) := scaled pos hy lo hi
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact hc _ _ _ _ (xx i (by omega) (by omega)) (yy j (by omega) (by omega))
  · simp only [sectionAt, iter, Rule.step_eq, Int.sub_eq_add_neg, Int.add_assoc]
    congr 1 <;> apply hc <;> first | apply xx <;> omega | apply yy <;> omega

/-- The Boolean in each pair is the prescribed output at that site. -/
structure State where
  rule : Nat
  tests : List (List Bool × Bool)
  deriving DecidableEq

def Good (R p m : Nat) (s : State) :=
  s.rule ∈ rules ∧ s.tests.length = m ∧ ∀ a ∈ s.tests, a.1.length = cells R p

def Matches (R p : Nat) (s : State) (x y : Int) (t : Nat) :=
  ∀ a ∈ s.tests, iter (Rule.ofNat s.rule).ca.step t (unpack R p a.1) x y = a.2

def checkAt (R p : Nat) (s : State) (x y : Int) (t : Nat) : Bool :=
  s.tests.all fun a => cell (Rule.ofNat s.rule) (unpack R p a.1) t x y == a.2

theorem checkAt_iff (R p : Nat) (s : State) (x y : Int) (t : Nat) :
    checkAt R p s x y t = true ↔ Matches R p s x y t := by
  simp only [checkAt, List.all_eq_true, beq_iff_eq, cell_eq, Matches]

def advance (R p : Nat) (s : State) (i j : Int) (k : Nat) : State :=
  ⟨nextRule s.rule, s.tests.map fun a =>
    (pack R p (sectionAt (iter (Rule.ofNat s.rule).ca.step k (unpack R p a.1)) i j), a.2)⟩

theorem advance_good {R p m : Nat} {s : State} (hs : Good R p m s) (i j : Int) (k : Nat) :
    Good R p m (advance R p s i j k) := by
  refine ⟨next_mem hs.1, (List.length_map ..).trans hs.2.1, ?_⟩
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  simp only [pack_length]

theorem advance_iff {R p : Nat} (pos : 0 < R) (hp : 0 < p)
    {s : State} (hs : s.rule ∈ rules) {i j : Int} {k : Nat}
    (i0 : 0 ≤ i) (i1 : i ≤ 1) (j0 : 0 ≤ j) (j1 : j ≤ 1) (k1 : k ≤ 1)
    (x y : Int) (t : Nat) :
    Matches R p (advance R p s i j k) x y t ↔ Matches R p s (2*x+i) (2*y+j) (2*t+k) := by
  have tidy (l : List Bool) := section_tame pos (unpack_tame (R := R) hp l)
    (Rule.ofNat s.rule) i0 i1 j0 j1 k1
  simp only [Matches, advance, List.forall_mem_map, unpack_pack hp (tidy _), section_iter hs]
  rfl

def initialState (R p n : Nat) (c : Config Bool) (h : Pattern) : State :=
  ⟨n, h.map fun a => (pack R p (fun x y => c (x+a.1) (y+a.2.1)), a.2.2)⟩

theorem initial_good {R p n : Nat} (hn : n ∈ rules) (c : Config Bool) (h : Pattern) :
    Good R p h.length (initialState R p n c h) := by
  refine ⟨hn, List.length_map .., ?_⟩
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  simp only [pack_length]

def extentFor (r : Nat) (h : Pattern) := r + radiusOf (offsets h) + 1

private theorem shifted (r : Rule) (c : Config Bool) (t : Nat) (u v : Int) :
    iter r.ca.step t (fun x y => c (x+u) (y+v)) =
    fun x y => iter r.ca.step t c (x+u) (y+v) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    have step : r.ca.step (fun x y => c (x+u) (y+v)) =
        fun x y => r.ca.step c (x+u) (y+v) := by
      funext x y
      simp only [Automaton.step, Int.add_right_comm x u, Int.add_right_comm y v]
    rw [iter, step, ih]
    rfl

theorem initial_iff {r p : Nat} {c : Config Bool} (hp : 0 < p) (hc : Tame r p c)
    (n : Nat) (h : Pattern) (x y : Int) (t : Nat) :
    Matches (extentFor r h) p (initialState (extentFor r h) p n c h) x y t ↔
    ∀ a ∈ h, iter (Rule.ofNat n).ca.step t c (x+a.1) (y+a.2.1) = a.2.2 := by
  simp only [Matches, initialState, List.forall_mem_map]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  have off := radius_spec (x := a.1) (y := a.2.1) (ps := offsets h)
    (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have tame : Tame (extentFor r h) p (fun x y => c (x+a.1) (y+a.2.1)) := by
    intro X Z Y V hx hy
    apply hc
    · exact translate hx (by unfold extentFor; omega)
    · exact translate hy (by unfold extentFor; omega)
  rw [unpack_pack hp tame, shifted]

/- The exhaustive lists below witness finiteness. Only the size bound is
used at run time. -/
private def pairs {A B C : Type} (f : A → B → C) (as : List A) (bs : List B) :=
  as.flatMap fun a => bs.map (f a)

private theorem pairs_length {A B C : Type} (f : A → B → C) (as : List A) (bs : List B) :
    (pairs f as bs).length = as.length * bs.length := by
  unfold pairs
  induction as with
  | nil => simp
  | cons a as ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem mem_pairs {A B C : Type} (f : A → B → C) {as : List A} {bs : List B}
    {a : A} {b : B} (ha : a ∈ as) (hb : b ∈ bs) : f a b ∈ pairs f as bs :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

private def words {A : Type} (as : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => pairs List.cons as (words as k)

private theorem words_length {A : Type} (as : List A) (k : Nat) :
    (words as k).length = as.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [words, pairs_length, ih, Nat.pow_succ, Nat.mul_comm]

private theorem mem_words {A : Type} {as xs : List A} {k : Nat}
    (len : xs.length = k) (ok : ∀ x ∈ xs, x ∈ as) : xs ∈ words as k := by
  subst k
  induction xs with
  | nil => simp [words]
  | cons a xs ih =>
    rw [List.length_cons, words]
    exact mem_pairs _ (ok a (by simp)) (ih (fun b hb => ok b (by simp [hb])))

def stateBound (R p m : Nat) := rules.length * (2 ^ cells R p * 2) ^ m

theorem finite_states (R p m : Nat) :
    ∃ pool : List State, pool.length = stateBound R p m ∧ ∀ s, Good R p m s → s ∈ pool := by
  let bits := [false, true]
  let tests := pairs Prod.mk (words bits (cells R p)) bits
  refine ⟨pairs State.mk rules (words tests m), ?_, ?_⟩
  · simp only [pairs_length, words_length, tests, stateBound]
    rfl
  · rintro ⟨n, ts⟩ ⟨hn, len, good⟩
    apply mem_pairs State.mk hn
    apply mem_words len
    rintro ⟨l,b⟩ ha
    exact mem_pairs Prod.mk (mem_words (good _ ha) (fun u _ => by cases u <;> decide))
      (by cases b <;> decide)

/-- Read a word of triples least significant bit first. The final spatial
arguments are sign extensions (0 or -1), and time is unsigned. -/
abbrev Digit := Bool × Bool × Bool

def digitsValue (sx sy : Int) : List Digit → Int × Int × Nat
  | [] => (sx, sy, 0)
  | (i,j,k)::ds =>
    let (x,y,t) := digitsValue sx sy ds
    (2*x+i.toNat, 2*y+j.toNat, 2*t+k.toNat)

private theorem digit (x : Int) :
    2 * (x/2) + (decide (x%2 = 1)).toNat = x := by
  by_cases h : x%2 = 1 <;> simp [h] <;> omega

/-- Common padding suffices even when the two spatial signs differ. -/
theorem digits_cover (x y : Int) (t : Nat) :
    ∃ sx ∈ [0,-1], ∃ sy ∈ [0,-1], ∃ ds, digitsValue sx sy ds = (x,y,t) := by
  by_cases h : (x = 0 ∨ x = -1) ∧ (y = 0 ∨ y = -1) ∧ t = 0
  · exact ⟨x, by simp [h.1], y, by simp [h.2.1], [], by simp [digitsValue, h.2.2]⟩
  obtain ⟨a,ha,b,hb,ds,e⟩ := digits_cover (x/2) (y/2) (t/2)
  refine ⟨a,ha,b,hb,(decide (x%2 = 1),decide (y%2 = 1),decide (t%2 = 1)) :: ds, ?_⟩
  simp only [digitsValue, e, digit]
  by_cases ht : t%2 = 1 <;> simp [ht] <;> omega
termination_by x.natAbs + y.natAbs + t
decreasing_by omega

def transition (R p : Nat) (s : State) (d : Digit) :=
  advance R p s d.1.toNat d.2.1.toNat d.2.2.toNat

theorem automatic {R p : Nat} (pos : 0 < R) (hp : 0 < p) (sx sy : Int)
    (ds : List Digit) {s : State} (hs : s.rule ∈ rules) :
    checkAt R p (ds.foldl (transition R p) s) sx sy 0 = true ↔
    let (x,y,t) := digitsValue sx sy ds
    Matches R p s x y t := by
  induction ds generalizing s with
  | nil => exact checkAt_iff ..
  | cons d ds ih =>
    have bit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
    rw [List.foldl_cons, ih (next_mem hs)]
    simp only [transition, digitsValue]
    exact advance_iff pos hp hs (by omega) (by have := bit d.1; omega)
      (by omega) (by have := bit d.2.1; omega) (bit _) _ _ _

end CA.Affine
