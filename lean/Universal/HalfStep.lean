/-
Rule 54 in every intrinsically universal automaton, under an encoding that
transfers neither of two four-letter words.

Let b and a be the rows of period 14 with the letters 10010001000000 and
10100000100000. Four generations of Rule 54 restore either row. The word
0101 occurs in the orbit of a and not in that of b, and 1001 occurs in the
orbit of b and not in that of a.

The automaton of this file holds rows of Rule 54 on the lines of the plane
and takes two steps for a generation. Wherever a window of fifteen letters
comes from one of the eight rows in the two orbits, the first step writes
the letter of the next row in the cyclic order
  b, a, R b, R a, R²b, R²a, R³b, R³a.
Elsewhere it writes a mark that carries the next generation near the site.
The second step completes the generation from every row. From b, however,
the first step leads to a itself, without any mark. The obstruction of
Universal.Obstruction therefore applies, and it passes to every automaton
that simulates this one.
-/
import Universal.Obstruction
namespace CA.HalfStep
open CA.Transfer

/-! ### The eight rows -/

/-- The letters at the sites 0 to 13, with site 0 in the lowest bit. -/
def bits (j : Nat) : Nat := [137, 261, 8671, 9103, 4640, 5200, 16240, 16120].getD (j % 8) 0

/-- Row number j. Even numbers belong to b and odd numbers to a. -/
def X (j : Nat) (x : Int) : Bool := (bits j).testBit (x % 14).toNat

theorem X_congr {j j' : Nat} {x x' : Int} (hj : j % 8 = j' % 8) (hx : x % 14 = x' % 14) :
    X j x = X j' x' := by
  simp only [X, bits, hj, hx]

private theorem residue (x : Int) : ∃ s ∈ List.range 14, x % 14 = (s : Int) % 14 :=
  ⟨(x % 14).toNat, List.mem_range.mpr (by omega), by omega⟩

private theorem next_table : ∀ j ∈ List.range 8, ∀ s ∈ List.range 14,
    local54 (X j ((s:Int) - 1)) (X j (s:Int)) (X j ((s:Int) + 1)) = X (j + 2) (s:Int) := by
  decide +kernel

/-- Rule 54 takes row j to row j + 2. -/
theorem X_next (j : Nat) (x : Int) :
    local54 (X j (x - 1)) (X j x) (X j (x + 1)) = X (j + 2) x := by
  obtain ⟨s, hs, e⟩ := residue x
  have t := next_table (j % 8) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) s hs
  rw [X_congr (j := j) (j' := j % 8) (x := x - 1) (x' := (s:Int) - 1) (by omega) (by omega),
    X_congr (j := j) (j' := j % 8) (x := x) (x' := (s:Int)) (by omega) (by omega),
    X_congr (j := j) (j' := j % 8) (x := x + 1) (x' := (s:Int) + 1) (by omega) (by omega),
    X_congr (j := j + 2) (j' := j % 8 + 2) (x := x) (x' := (s:Int)) (by omega) (by omega)]
  exact t

private theorem distinct_table : ∀ j ∈ List.range 8, ∀ j' ∈ List.range 8,
    ∀ s ∈ List.range 14, ∀ s' ∈ List.range 14,
    (∀ k ∈ List.range 14, X j ((s:Int) + (k:Int)) = X j' ((s':Int) + (k:Int))) → j = j' ∧ s = s' := by
  decide +kernel

/-- Fourteen consecutive letters determine the row and the site. -/
theorem X_distinct {j j' : Nat} {x x' : Int}
    (same : ∀ k : Nat, k < 14 → X j (x + k) = X j' (x' + k)) :
    j % 8 = j' % 8 ∧ x % 14 = x' % 14 := by
  obtain ⟨s, hs, e⟩ := residue x
  obtain ⟨s', hs', e'⟩ := residue x'
  have t := distinct_table (j % 8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (j' % 8) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) s hs s' hs' (by
      intro k hk
      have := same k (List.mem_range.mp hk)
      rw [X_congr (j := j) (j' := j % 8) (x' := (s:Int) + (k:Int)) (by omega) (by omega),
        X_congr (j := j') (j' := j' % 8) (x' := (s':Int) + (k:Int)) (by omega) (by omega)] at this
      exact this)
  exact ⟨t.1, by rw [e, e', t.2]⟩

/-! ### The automaton -/

/-- Rule 54 on every line of the plane: a planar automaton with two states. -/
def lines54 : Automaton Bool :=
  ⟨[(-1,0),(0,0),(1,0)], fun v => local54 (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) (v ⟨2, by decide⟩)⟩

theorem lines54_step (c : Config Bool) (x y : Int) :
    lines54.step c x y = local54 (c (x-1) y) (c x y) (c (x+1) y) := by
  show local54 (c (x + -1) (y + 0)) (c (x + 0) (y + 0)) (c (x + 1) (y + 0)) = _
  simp only [Int.add_zero, Int.sub_eq_add_neg]

/-- A letter, or a mark that carries fifteen letters of the next generation. -/
abbrev St := Bool ⊕ (Fin 15 → Bool)

def codedSt : Coded St := codedBool.sum (codedBool.vector 15)

def letter : St → Bool
  | .inl b => b
  | .inr _ => false

/-- The configuration with the letters of c and no mark. -/
def letters (c : Config Bool) : Config St := fun x y => .inl (c x y)

open Classical in
/-- The local rule, for the line u seen from the site. If a mark is visible
at the distance k - 1, its entry k is the letter to write. If the fifteen
letters from -1 to 13 come from row j, the rule writes the letter of row
j + 1. Otherwise it writes a mark, whose entry k is the next generation of
Rule 54 at the distance 1 - k. -/
noncomputable def half (u : Int → St) : St :=
  if h : ∃ (k : Fin 15) (z : Fin 15 → Bool), u ((k.val:Int) - 1) = .inr z then
    .inl (h.choose_spec.choose h.choose)
  else if h : ∃ (j : Nat) (s : Int), ∀ k : Fin 15,
      u ((k.val:Int) - 1) = .inl (X j (s + ((k.val:Int) - 1))) then
    .inl (X (h.choose + 1) h.choose_spec.choose)
  else .inr fun k => local54 (letter (u (1 - (k.val:Int) - 1))) (letter (u (1 - (k.val:Int))))
    (letter (u (1 - (k.val:Int) + 1)))

/-- The automaton reads the sites from -14 to 13 of its line. -/
noncomputable def halfStep : Automaton St :=
  ⟨(List.range 28).map fun k : Nat => ((k:Int) - 14, (0:Int)),
   fun v => half fun d => look (.inl false) _ v (d, 0)⟩

theorem halfStep_step (c : Config St) (x y : Int) :
    ∃ u : Int → St, halfStep.step c x y = half u ∧
      ∀ d : Int, -14 ≤ d → d < 14 → u d = c (x + d) y := by
  refine ⟨fun d => look (.inl false) halfStep.nbhd
    (fun i => c (x + (halfStep.nbhd.get i).1) (y + (halfStep.nbhd.get i).2)) (d, 0),
    rfl, fun d lo hi => ?_⟩
  have mem : (d, (0:Int)) ∈ (List.range 28).map fun k : Nat => ((k:Int) - 14, (0:Int)) :=
    List.mem_map.mpr ⟨(d + 14).toNat, List.mem_range.mpr (by omega), by
      rw [Int.toNat_of_nonneg (by omega), Int.add_sub_cancel]⟩
  have r := look_get (.inl false) (fun p : Int × Int => c (x + p.1) (y + p.2)) _ _ mem
  rw [Int.add_zero] at r
  exact r

/-- The fifteen letters at the distances -1 to 13 come from row j. -/
def Match (c : Config Bool) (x y : Int) (j : Nat) (s : Int) : Prop :=
  ∀ k : Fin 15, c (x + ((k.val:Int) - 1)) y = X j (s + ((k.val:Int) - 1))

theorem Match.unique {c : Config Bool} {x y : Int} {j j' : Nat} {s s' : Int}
    (h : Match c x y j s) (h' : Match c x y j' s') : j % 8 = j' % 8 ∧ s % 14 = s' % 14 := by
  have := X_distinct (j := j) (j' := j') (x := s - 1) (x' := s' - 1) (by
    intro k hk
    have a := h ⟨k, by omega⟩
    have b := h' ⟨k, by omega⟩
    dsimp only at a b
    rw [X_congr (j := j) (j' := j) (x' := s + ((k:Int) - 1)) rfl (by omega),
      X_congr (j := j') (j' := j') (x' := s' + ((k:Int) - 1)) rfl (by omega), ← a, ← b])
  exact ⟨this.1, by omega⟩

/-- The windows of two neighbouring sites come from one row, at neighbouring sites. -/
theorem Match.succ {c : Config Bool} {x y : Int} {j j' : Nat} {s s' : Int}
    (h : Match c x y j s) (h' : Match c (x+1) y j' s') : j' % 8 = j % 8 ∧ s' % 14 = (s+1) % 14 := by
  have := X_distinct (j := j') (j' := j) (x := s' - 1) (x' := s) (by
    intro k hk
    have a := h ⟨k+1, by omega⟩
    have b := h' ⟨k, by omega⟩
    dsimp only at a b
    rw [show x + 1 + ((k:Int) - 1) = x + (((k+1 : Nat):Int) - 1) by omega] at b
    rw [X_congr (j := j') (j' := j') (x' := s' + ((k:Int) - 1)) rfl (by omega),
      X_congr (j := j) (j' := j) (x' := s + (((k+1 : Nat):Int) - 1)) rfl (by omega), ← a, ← b])
  exact ⟨this.1, by omega⟩

/-- The first step from a configuration without marks. -/
theorem first (c : Config Bool) (x y : Int) :
    (∃ j s, Match c x y j s ∧ halfStep.step (letters c) x y = .inl (X (j+1) s)) ∨
    ((¬∃ j s, Match c x y j s) ∧ ∃ z : Fin 15 → Bool, halfStep.step (letters c) x y = .inr z ∧
      ∀ k : Fin 15, z k = lines54.step c (x + (1 - (k.val:Int))) y) := by
  obtain ⟨u, e, rd⟩ := halfStep_step (letters c) x y
  have vis (k : Fin 15) : u ((k.val:Int) - 1) = .inl (c (x + ((k.val:Int) - 1)) y) :=
    rd _ (by omega) (by omega)
  have unmarked : ¬∃ (k : Fin 15) (z : Fin 15 → Bool), u ((k.val:Int) - 1) = .inr z := by
    rintro ⟨k, z, h⟩
    rw [vis k] at h
    cases h
  rw [e]
  unfold half
  rw [dite_eq_right unmarked]
  by_cases h : ∃ (j : Nat) (s : Int), ∀ k : Fin 15,
      u ((k.val:Int) - 1) = .inl (X j (s + ((k.val:Int) - 1)))
  · left
    rw [dite_eq_left h]
    refine ⟨h.choose, h.choose_spec.choose, fun k => ?_, rfl⟩
    have := h.choose_spec.choose_spec k
    rw [vis k] at this
    exact Sum.inl.inj this
  · right
    rw [dite_eq_right h]
    refine ⟨?_, _, rfl, fun k => ?_⟩
    · rintro ⟨j, s, m⟩
      exact h ⟨j, s, fun k => by rw [vis k, m k]⟩
    · rw [lines54_step, rd _ (by omega) (by omega), rd _ (by omega) (by omega),
        rd _ (by omega) (by omega)]
      simp only [letters, letter, Int.add_sub_assoc, Int.add_assoc]

/-- **Two steps are one generation of Rule 54**, from every configuration
of letters. -/
theorem two_steps (c : Config Bool) :
    halfStep.step (halfStep.step (letters c)) = letters (lines54.step c) := by
  funext x y
  obtain ⟨u, e, rd⟩ := halfStep_step (halfStep.step (letters c)) x y
  have vis (k : Fin 15) :
      u ((k.val:Int) - 1) = halfStep.step (letters c) (x + ((k.val:Int) - 1)) y :=
    rd _ (by omega) (by omega)
  rw [e]
  unfold half
  by_cases marked : ∃ (k : Fin 15) (z : Fin 15 → Bool), u ((k.val:Int) - 1) = .inr z
  · rw [dite_eq_left marked]
    have h := marked.choose_spec.choose_spec
    generalize marked.choose_spec.choose = z at h ⊢
    generalize marked.choose = k at h ⊢
    rw [vis k] at h
    rcases first c (x + ((k.val:Int) - 1)) y with ⟨j, s, _, e'⟩ | ⟨_, z', e', val⟩
    · rw [e'] at h; cases h
    · rw [e'] at h
      cases h
      show Sum.inl _ = Sum.inl _
      rw [val k, show x + ((k.val:Int) - 1) + (1 - (k.val:Int)) = x by omega]
  · rw [dite_eq_right marked]
    have hit (k : Nat) (hk : k < 15) : ∃ j s, Match c (x + ((k:Int) - 1)) y j s ∧
        halfStep.step (letters c) (x + ((k:Int) - 1)) y = .inl (X (j+1) s) := by
      rcases first c (x + ((k:Int) - 1)) y with h | ⟨_, z, e', _⟩
      · exact h
      · exact (marked ⟨⟨k, hk⟩, z, by rw [vis ⟨k, hk⟩]; exact e'⟩).elim
    obtain ⟨j, s0, m0, v0⟩ := hit 0 (by decide)
    have chain (k : Nat) (hk : k < 15) : ∃ j' s', j' % 8 = j % 8 ∧ s' % 14 = (s0 + k) % 14 ∧
        Match c (x + ((k:Int) - 1)) y j' s' ∧
        halfStep.step (letters c) (x + ((k:Int) - 1)) y = .inl (X (j'+1) s') := by
      induction k with
      | zero => exact ⟨j, s0, rfl, by omega, m0, v0⟩
      | succ k ih =>
        obtain ⟨j₁, s₁, hj, hs, m₁, _⟩ := ih (by omega)
        obtain ⟨j₂, s₂, m₂, v₂⟩ := hit (k+1) hk
        have up := Match.succ m₁ (j' := j₂) (s' := s₂) (by
          rw [show x + ((k:Int) - 1) + 1 = x + (((k+1 : Nat):Int) - 1) by omega]
          exact m₂)
        exact ⟨j₂, s₂, by omega, by omega, m₂, v₂⟩
    have row : ∃ (j' : Nat) (s' : Int), ∀ k : Fin 15,
        u ((k.val:Int) - 1) = .inl (X j' (s' + ((k.val:Int) - 1))) := by
      refine ⟨j + 1, s0 + 1, fun k => ?_⟩
      obtain ⟨j', s', hj, hs, _, v⟩ := chain k.val k.isLt
      rw [vis k, v, X_congr (j := j'+1) (j' := j+1) (by omega)]
      omega
    rw [dite_eq_left row]
    have h := row.choose_spec.choose_spec
    generalize row.choose_spec.choose = s' at h ⊢
    generalize row.choose = j' at h ⊢
    have same := X_distinct (j := j') (j' := j + 1) (x := s' - 1) (x' := s0) (by
      intro k hk
      obtain ⟨j₁, s₁, hj, hs, _, v⟩ := chain k (by omega)
      have a := h ⟨k, by omega⟩
      rw [vis ⟨k, by omega⟩] at a
      dsimp only at a
      rw [v] at a
      have a := Sum.inl.inj a
      rw [X_congr (j := j') (j' := j') (x' := s' + ((k:Int) - 1)) rfl (by omega), ← a]
      exact X_congr (by omega) (by omega))
    show Sum.inl _ = Sum.inl (lines54.step c x y)
    have near (k : Nat) (hk : k < 3) : c (x + ((k:Int) - 1)) y = X j (s0 + (k:Int)) := by
      obtain ⟨j₁, s₁, hj, hs, m₁, _⟩ := chain 1 (by decide)
      have n := m₁ ⟨k, by omega⟩
      dsimp only at n
      rw [show x + (((1:Nat):Int) - 1) + ((k:Int) - 1) = x + ((k:Int) - 1) by omega] at n
      rw [n]
      exact X_congr hj (by omega)
    have l := near 0 (by decide)
    have m := near 1 (by decide)
    have r := near 2 (by decide)
    rw [lines54_step, show x - 1 = x + (((0:Nat):Int) - 1) by omega, l,
      show c x y = c (x + (((1:Nat):Int) - 1)) y by rw [show x + (((1:Nat):Int) - 1) = x by omega], m,
      show x + 1 = x + (((2:Nat):Int) - 1) by omega, r]
    have n := X_next j (s0 + 1)
    rw [show s0 + 1 - 1 = s0 + ((0:Nat):Int) by omega,
      show s0 + 1 + 1 = s0 + ((2:Nat):Int) by omega] at n
    have n' : local54 (X j (s0 + ((0:Nat):Int))) (X j (s0 + ((1:Nat):Int))) (X j (s0 + ((2:Nat):Int)))
        = X (j+2) (s0+1) := n
    rw [n']
    exact congrArg Sum.inl (X_congr (by omega) (by omega))

/-! ### The eight rows in the automaton and in Rule 54 -/

/-- Row j leads to row j + 1 in one step, without a mark. -/
theorem half_row (j : Nat) :
    halfStep.step (letters (columns (X j))) = letters (columns (X (j+1))) := by
  funext x y
  have m : Match (columns (X j)) x y j x := fun _ => rfl
  rcases first (columns (X j)) x y with ⟨j', s, m', e⟩ | ⟨no, _⟩
  · obtain ⟨hj, hs⟩ := m'.unique m
    rw [e]
    exact congrArg Sum.inl (X_congr (by omega) hs)
  · exact (no ⟨j, x, m⟩).elim

theorem rule54_row (j : Nat) : rule54 (X j) = X (j + 2) :=
  funext fun x => X_next j x

theorem orbit_row (t : Nat) : ∀ j : Nat, iter rule54 t (X j) = X (j + 2*t) := by
  induction t with
  | zero => intro j; rfl
  | succ t ih =>
    intro j
    show iter rule54 t (rule54 (X j)) = _
    rw [rule54_row, ih]
    exact congrArg X (by omega)

/-- On constant columns the planar automaton lines54 is Rule 54. -/
theorem lines54_columns (a : Int → Bool) : lines54.step (columns a) = columns (rule54 a) := by
  funext x y
  exact lines54_step _ _ _

theorem eca_54 : (eca 54).step = rule54 := by
  funext a x
  rw [eca_step]
  show _ = local54 (a (x-1)) (a x) (a (x+1))
  cases a (x-1) <;> cases a x <;> cases a (x+1) <;> rfl

def word0101 : List (Int × Bool) := [(0,false),(1,true),(2,false),(3,true)]
def word1001 : List (Int × Bool) := [(0,true),(1,false),(2,false),(3,true)]

private theorem table0101 : ∀ i ∈ List.range 4, ∀ s ∈ List.range 14,
    ¬∀ p ∈ word0101, X (2*i) ((s:Int) + p.1) = p.2 := by decide +kernel
private theorem table1001 : ∀ i ∈ List.range 4, ∀ s ∈ List.range 14,
    ¬∀ p ∈ word1001, X (2*i+1) ((s:Int) + p.1) = p.2 := by decide +kernel

/-- No row with an even number shows 0101, so 0101 is absent from the orbit of b. -/
theorem absent0101 (j : Nat) (even : j % 2 = 0) : ¬Present word0101 (X j) := by
  rintro ⟨x, h⟩
  obtain ⟨s, hs, e⟩ := residue x
  refine table0101 (j % 8 / 2) (List.mem_range.mpr (by omega)) s hs fun p hp => ?_
  rw [← h p hp]
  exact X_congr (by omega) (by omega)

/-- No row with an odd number shows 1001, so 1001 is absent from the orbit of a. -/
theorem absent1001 (j : Nat) (odd : j % 2 = 1) : ¬Present word1001 (X j) := by
  rintro ⟨x, h⟩
  obtain ⟨s, hs, e⟩ := residue x
  refine table1001 (j % 8 / 2) (List.mem_range.mpr (by omega)) s hs fun p hp => ?_
  rw [← h p hp]
  exact X_congr (by omega) (by omega)

theorem present0101 : Present word0101 (X 1) := ⟨-1, by decide⟩
theorem present1001 : Present word1001 (X 0) := ⟨0, by decide⟩

/-! ### The theorem -/

variable {β : Type}

/-- **An encoding of Rule 54 that transfers neither 0101 nor 1001.** Every
intrinsically universal automaton F block-simulates the automaton that runs
Rule 54 on every line of the plane, with a block code φ under which no set
of patterns of F, finite or infinite, transfers the occurrence of 0101 in
the orbits of Rule 54, and none transfers that of 1001. Rows are encoded by
constant columns of blocks. -/
theorem not_transferred {F : Automaton β} (universal : IntrinsicallyUniversal F) :
    ∃ (w : Int) (g : Nat) (φ : Bool → Int → Int → β),
      0 < w ∧ 0 < g ∧ BlockInjective w φ ∧
      (∀ c, iter F.step g (enc w φ c) = enc w φ (lines54.step c)) ∧
      ∀ P : Pattern β → Prop,
        ¬TransfersUnder F (fun a => enc w φ (columns a)) rule54 (Present word0101) P ∧
        ¬TransfersUnder F (fun a => enc w φ (columns a)) rule54 (Present word1001) P := by
  obtain ⟨w, g, φ, hw, hg, inj, sim⟩ : Sim F.step halfStep.step :=
    Sim.trans (universal _ (recode codedSt halfStep)) ⟨1, 1, recode_runs _ _⟩
  have move (j : Nat) : enc w (fun b => φ (.inl b)) (columns (X (j+1)))
      = shift (0,0) (iter F.step g (enc w (fun b => φ (.inl b)) (columns (X j)))) := by
    have e := sim (letters (columns (X j)))
    rw [half_row] at e
    funext x y
    show enc w φ (letters (columns (X (j+1)))) x y
       = iter F.step g (enc w φ (letters (columns (X j)))) (x+0) (y+0)
    rw [e, Int.add_zero, Int.add_zero]
  refine ⟨w, g*2, fun b => φ (.inl b), hw, Nat.mul_pos hg (by decide), ?_, ?_, fun P => ⟨?_, ?_⟩⟩
  · intro s t h
    exact Sum.inl.inj (inj _ _ h)
  · intro c
    have e := iter_scaled sim 2 (letters c)
    show iter F.step (g*2) (enc w φ (letters c)) = enc w φ (letters (lines54.step c))
    rw [e]
    exact congrArg (enc w φ) (two_steps c)
  · apply obstruction F (fun a => enc w (fun b => φ (.inl b)) (columns a)) rule54
      (Present word0101) (a := X 1) (b := X 0) (move 0)
    · exact ⟨0, present0101⟩
    · rintro ⟨t, h⟩
      rw [orbit_row] at h
      exact absent0101 _ (by omega) h
  · apply obstruction F (fun a => enc w (fun b => φ (.inl b)) (columns a)) rule54
      (Present word1001) (a := X 2) (b := X 1) (move 1)
    · refine ⟨3, ?_⟩
      show Present word1001 (iter rule54 3 (X 2))
      rw [orbit_row]
      obtain ⟨x, h⟩ := present1001
      exact ⟨x, fun p hp => by rw [← h p hp]; exact X_congr rfl rfl⟩
    · rintro ⟨t, h⟩
      rw [orbit_row] at h
      exact absent1001 _ (by omega) h

/-- Two encodings of Rule 54 in one automaton F. The word 0101 is
transferred by one pattern on four cells under the first, and by no set of
patterns under the second. Both give every letter a block, and both show
the blocks of every generation after a fixed number of steps per
generation: the first in one block row over a fixed tiling, the second in
all block rows. -/
def TwoEncodings (F : Automaton β) : Prop :=
    (∃ (w : Int) (g m : Nat) (ψ : Bool → Int → Int → β) (τ : Int → Int → β) (p q : β),
      0 < w ∧ 0 < g ∧ 0 < m ∧ p ≠ q ∧ BlockInjective w ψ ∧
      (∀ (a : Int → Bool) (k : Nat) (x i j : Int), 0 ≤ i → i < w → 0 ≤ j → j < w →
        iter F.step (g*k) (plane w ψ τ a) (w*x+i) j = ψ (iter rule54 k a x) i j) ∧
      TransfersUnder F (plane w ψ τ) rule54 (Present word0101) (· = stamps (w*m) p q)) ∧
    (∃ (w : Int) (g : Nat) (φ : Bool → Int → Int → β),
      0 < w ∧ 0 < g ∧ BlockInjective w φ ∧
      (∀ c, iter F.step g (enc w φ c) = enc w φ (lines54.step c)) ∧
      ∀ P : Pattern β → Prop,
        ¬TransfersUnder F (fun a => enc w φ (columns a)) rule54 (Present word0101) P)

/-- **Transfer depends on the encoding**, in every intrinsically universal automaton. -/
theorem two_encodings {F : Automaton β} (universal : IntrinsicallyUniversal F) :
    TwoEncodings F := by
  constructor
  · obtain ⟨w, g, m, ψ, τ, p, q, hw, hg, hm, ne, inj, _, shown, tr⟩ :=
      transfer_pattern universal codedBool (eca 54) word0101
    rw [eca_54] at tr shown
    exact ⟨w, g, m, ψ, τ, p, q, hw, hg, hm, ne, inj, shown, tr⟩
  · obtain ⟨w, g, φ, hw, hg, inj, sim, no⟩ := not_transferred universal
    exact ⟨w, g, φ, hw, hg, inj, sim, fun P => (no P).1⟩

#print axioms two_steps
#print axioms not_transferred
#print axioms two_encodings

end CA.HalfStep
