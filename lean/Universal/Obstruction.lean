/-
Transfer of pattern occurrence under a given encoding: a necessary
condition, an example, and the transfer theorem in the same terms.

Part 1. Take any source (a set of configurations with a step and a
property of configurations), any planar host and any encoding map. If
the encoding of a is a translate of a configuration in the host orbit of
the encoding of b, and the property occurs in the source orbit of a but
not in that of b, then no family of host patterns transfers the property
under this encoding.

Part 2. A small example. Rule 766 of the paper, which is number 990 in
the numbering of Rule.ofNat, acts as Rule 54 on constant columns. It
therefore simulates the square of Rule 54, two steps for each generation.
For the square of Rule 54 the word 001 cannot be transferred under this
encoding. The source of this example is not Rule 54: with Rule 54 as the
source the hypothesis of the obstruction gives nothing for constant
columns. Universal.HalfStep has an example with Rule 54 as the source.

Part 3. The transfer theorem of Universal.Transfer restated with the
definitions of Part 1, and the dependence of its encoding on the row.
-/
import Universal.Transfer
import Universal.Rule54
namespace CA.Transfer

variable {β : Type}

/-! ### Part 1. The obstruction -/

/-- Translate a configuration. -/
def shift (v : Int × Int) (c : Config β) : Config β := fun x y => c (x + v.1) (y + v.2)

theorem step_shift (F : Automaton β) (v : Int × Int) (c : Config β) :
    F.step (shift v c) = shift v (F.step c) := by
  funext x y
  show F.rule _ = F.rule _
  congr 1
  funext i
  show c (x + (F.nbhd.get i).1 + v.1) (y + (F.nbhd.get i).2 + v.2)
     = c (x + v.1 + (F.nbhd.get i).1) (y + v.2 + (F.nbhd.get i).2)
  rw [Int.add_right_comm x, Int.add_right_comm y]

theorem iter_shift (F : Automaton β) (v : Int × Int) (n : Nat) (c : Config β) :
    iter F.step n (shift v c) = shift v (iter F.step n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show iter F.step n (F.step (shift v c)) = shift v (iter F.step n (F.step c))
    rw [step_shift, ih]

/-- A pattern of the host: finitely many cells with prescribed states. -/
abbrev Pattern (β : Type) := List (Int × Int × β)

/-- The pattern occurs in the configuration at the translate (X, Y). -/
def occursAt (l : Pattern β) (c : Config β) (X Y : Int) : Prop :=
  ∀ r ∈ l, c (X + r.1) (Y + r.2.1) = r.2.2

/-- Some pattern of the family P occurs in the host orbit of c, at some
time and at some translate. A single pattern l is the family (· = l), and
a finite list L of patterns is the family (· ∈ L). -/
def HostOccurs (F : Automaton β) (P : Pattern β → Prop) (c : Config β) : Prop :=
  ∃ l, P l ∧ ∃ (t : Nat) (X Y : Int), occursAt l (iter F.step t c) X Y

theorem HostOccurs.of_shift {F : Automaton β} {P : Pattern β → Prop} {v : Int × Int}
    {c : Config β} (h : HostOccurs F P (shift v c)) : HostOccurs F P c := by
  obtain ⟨l, hl, t, X, Y, hit⟩ := h
  refine ⟨l, hl, t, X + v.1, Y + v.2, ?_⟩
  intro r hr
  have := hit r hr
  rw [iter_shift] at this
  show iter F.step t c (X + v.1 + r.1) (Y + v.2 + r.2.1) = r.2.2
  rw [Int.add_right_comm X, Int.add_right_comm Y]
  exact this

theorem HostOccurs.of_iter {F : Automaton β} {P : Pattern β → Prop} {n : Nat}
    {c : Config β} (h : HostOccurs F P (iter F.step n c)) : HostOccurs F P c := by
  obtain ⟨l, hl, t, X, Y, hit⟩ := h
  refine ⟨l, hl, n + t, X, Y, ?_⟩
  rw [iter_add]
  exact hit

/-- The property Q holds in some configuration of the source orbit of a. -/
def SourceOccurs {A : Type} (f : A → A) (Q : A → Prop) (a : A) : Prop :=
  ∃ t : Nat, Q (iter f t a)

/-- A pattern of a row: finitely many offsets with prescribed letters. It is
present if it occurs at some translate. -/
def Present {S : Type} (l : List (Int × S)) (r : Int → S) : Prop :=
  ∃ x : Int, ∀ p ∈ l, r (x + p.1) = p.2

/-- The family P of host patterns transfers the property Q under the
encoding E: for every source configuration, Q occurs in its orbit exactly
if some pattern of P occurs in the host orbit of its encoding. -/
def TransfersUnder {A : Type} (F : Automaton β) (E : A → Config β) (f : A → A)
    (Q : A → Prop) (P : Pattern β → Prop) : Prop :=
  ∀ a, SourceOccurs f Q a ↔ HostOccurs F P (E a)

/-- **Obstruction to transfer.** The source, its property, the host and
the encoding are arbitrary; the encoding need not be a simulation. -/
theorem obstruction {A : Type} (F : Automaton β) (E : A → Config β) (f : A → A)
    (Q : A → Prop) {a b : A} {n : Nat} {v : Int × Int}
    (reach : E a = shift v (iter F.step n (E b)))
    (inA : SourceOccurs f Q a) (notB : ¬SourceOccurs f Q b) (P : Pattern β → Prop) :
    ¬TransfersUnder F E f Q P := by
  intro tr
  apply notB
  apply (tr b).2
  apply HostOccurs.of_iter (n := n)
  apply HostOccurs.of_shift (v := v)
  rw [← reach]
  exact (tr a).1 inA

/-- No single pattern transfers the property. -/
theorem obstruction_single {A : Type} (F : Automaton β) (E : A → Config β) (f : A → A)
    (Q : A → Prop) {a b : A} {n : Nat} {v : Int × Int}
    (reach : E a = shift v (iter F.step n (E b)))
    (inA : SourceOccurs f Q a) (notB : ¬SourceOccurs f Q b) (l : Pattern β) :
    ¬TransfersUnder F E f Q (· = l) :=
  obstruction F E f Q reach inA notB _

/-- No finite set of patterns transfers the property. -/
theorem obstruction_finite {A : Type} (F : Automaton β) (E : A → Config β) (f : A → A)
    (Q : A → Prop) {a b : A} {n : Nat} {v : Int × Int}
    (reach : E a = shift v (iter F.step n (E b)))
    (inA : SourceOccurs f Q a) (notB : ¬SourceOccurs f Q b) (L : List (Pattern β)) :
    ¬TransfersUnder F E f Q (· ∈ L) :=
  obstruction F E f Q reach inA notB _

/-- For a one-dimensional automaton and a local event, occurrence in the
sense of Universal.Transfer is occurrence in the sense used here. -/
theorem occurs_iff {S : Type} (G : Line S) (e : Event S) (a : Int → S) :
    Occurs G e a ↔ SourceOccurs G.step (fun r => ∃ x, e.holds r x = true) a :=
  Iff.rfl

/-! ### Part 2. Rule 766 and the square of Rule 54 -/

/-- Constant columns: every cell of column x shows the letter a x. -/
def columns (a : Int → Bool) : Config Bool := fun x _ => a x

/-- Rule 766 of the paper is number 990 here. On constant columns one
step of it is one generation of Rule 54. -/
theorem columns_step (a : Int → Bool) :
    (Rule.ofNat 990).ca.step (columns a) = columns (rule54 a) := by
  have key : ∀ l m r : Bool, (Rule.ofNat 990).next m m r m l = local54 l m r := by
    intro l m r
    cases l <;> cases m <;> cases r <;> decide
  funext x y
  show (Rule.ofNat 990).next (a (x + 0)) (a (x + 0)) (a (x + 1)) (a (x + 0)) (a (x + -1))
     = local54 (a (x - 1)) (a x) (a (x + 1))
  rw [Int.add_zero, ← Int.sub_eq_add_neg]
  exact key _ _ _

theorem columns_orbit (n : Nat) (b : Int → Bool) :
    iter (Rule.ofNat 990).ca.step n (columns b) = columns (iter rule54 n b) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    show iter (Rule.ofNat 990).ca.step n ((Rule.ofNat 990).ca.step (columns b))
       = columns (iter rule54 n (rule54 b))
    rw [columns_step, ih]

/-- With Rule 54 itself as the source, the hypothesis of the obstruction
is never met by constant columns in a useful way: if the columns of a are
a translate of a configuration in the host orbit of the columns of b,
then a is a translate of a row of the orbit of b under Rule 54, so every
pattern of the orbit of a occurs in the orbit of b. -/
theorem columns_reach {a b : Int → Bool} {n : Nat} {v : Int × Int}
    (reach : columns a = shift v (iter (Rule.ofNat 990).ca.step n (columns b))) (x : Int) :
    a x = iter rule54 n b (x + v.1) := by
  have h := congrFun (congrFun reach x) 0
  rw [columns_orbit] at h
  exact h

/-- The square of Rule 54: two generations in one step. It is a
different automaton from Rule 54. -/
def rule54sq (a : Int → Bool) : Int → Bool := rule54 (rule54 a)

/-- Rule 766 simulates the square of Rule 54 on constant columns, with
two steps for each generation. -/
theorem square_simulated (a : Int → Bool) :
    iter (Rule.ofNat 990).ca.step 2 (columns a) = columns (rule54sq a) := by
  show (Rule.ofNat 990).ca.step ((Rule.ofNat 990).ca.step (columns a)) = columns (rule54sq a)
  rw [columns_step, columns_step]
  rfl

/-- The row of period four with the letters p, q, r, s at the sites 0, 1, 2, 3. -/
def per4 (p q r s : Bool) : Int → Bool := fun x =>
  if x % 4 = 0 then p else if x % 4 = 1 then q else if x % 4 = 2 then r else s

theorem rule54_per4 (p q r s : Bool) :
    rule54 (per4 p q r s)
      = per4 (local54 s p q) (local54 p q r) (local54 q r s) (local54 r s p) := by
  funext x
  show local54 (per4 p q r s (x - 1)) (per4 p q r s x) (per4 p q r s (x + 1))
     = per4 (local54 s p q) (local54 p q r) (local54 q r s) (local54 r s p) x
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have h1 : (x - 1) % 4 = 3 := by omega
    have h2 : (x + 1) % 4 = 1 := by omega
    simp [per4, h, h1, h2]
  · have h1 : (x - 1) % 4 = 0 := by omega
    have h2 : (x + 1) % 4 = 2 := by omega
    simp [per4, h, h1, h2]
  · have h1 : (x - 1) % 4 = 1 := by omega
    have h2 : (x + 1) % 4 = 3 := by omega
    simp [per4, h, h1, h2]
  · have h1 : (x - 1) % 4 = 2 := by omega
    have h2 : (x + 1) % 4 = 0 := by omega
    simp [per4, h, h1, h2]

/-- The rows of period 1101, 0010, 0111 and 1000. Rule 54 maps each to the next. -/
def row1101 : Int → Bool := per4 true true false true
def row0010 : Int → Bool := per4 false false true false
def row0111 : Int → Bool := per4 false true true true
def row1000 : Int → Bool := per4 true false false false

theorem next_1101 : rule54 row1101 = row0010 := by
  rw [row1101, rule54_per4]; rfl
theorem next_0010 : rule54 row0010 = row0111 := by
  rw [row0010, rule54_per4]; rfl
theorem next_0111 : rule54 row0111 = row1000 := by
  rw [row0111, rule54_per4]; rfl
theorem next_1000 : rule54 row1000 = row1101 := by
  rw [row1000, rule54_per4]; rfl

theorem sq_1101 : rule54sq row1101 = row0111 := by
  rw [rule54sq, next_1101, next_0010]
theorem sq_0111 : rule54sq row0111 = row1101 := by
  rw [rule54sq, next_0111, next_1000]

/-- The word 001 occurs in the row. -/
def has001 : (Int → Bool) → Prop := Present [(0,false),(1,false),(2,true)]

theorem has001_iff (a : Int → Bool) :
    has001 a ↔ ∃ x : Int, a x = false ∧ a (x + 1) = false ∧ a (x + 2) = true := by
  simp [has001, Present]

theorem per4_no001 (p q r s : Bool)
    (h0 : ¬(p = false ∧ q = false ∧ r = true)) (h1 : ¬(q = false ∧ r = false ∧ s = true))
    (h2 : ¬(r = false ∧ s = false ∧ p = true)) (h3 : ¬(s = false ∧ p = false ∧ q = true)) :
    ¬has001 (per4 p q r s) := by
  rw [has001_iff]
  rintro ⟨x, a0, a1, a2⟩
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hx with e | e | e | e
  · have e1 : (x + 1) % 4 = 1 := by omega
    have e2 : (x + 2) % 4 = 2 := by omega
    simp only [per4, e, e1, e2] at a0 a1 a2
    exact h0 ⟨by simpa using a0, by simpa using a1, by simpa using a2⟩
  · have e1 : (x + 1) % 4 = 2 := by omega
    have e2 : (x + 2) % 4 = 3 := by omega
    simp only [per4, e, e1, e2] at a0 a1 a2
    exact h1 ⟨by simpa using a0, by simpa using a1, by simpa using a2⟩
  · have e1 : (x + 1) % 4 = 3 := by omega
    have e2 : (x + 2) % 4 = 0 := by omega
    simp only [per4, e, e1, e2] at a0 a1 a2
    exact h2 ⟨by simpa using a0, by simpa using a1, by simpa using a2⟩
  · have e1 : (x + 1) % 4 = 0 := by omega
    have e2 : (x + 2) % 4 = 1 := by omega
    simp only [per4, e, e1, e2] at a0 a1 a2
    exact h3 ⟨by simpa using a0, by simpa using a1, by simpa using a2⟩

theorem no001_1101 : ¬has001 row1101 :=
  per4_no001 _ _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem no001_0111 : ¬has001 row0111 :=
  per4_no001 _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem has001_0010 : has001 row0010 :=
  (has001_iff _).2 ⟨0, by decide, by decide, by decide⟩

/-- Under the square of Rule 54 the orbit of 1101 consists of 1101 and 0111. -/
theorem orbit_1101 (t : Nat) : ∀ r : Int → Bool, (r = row1101 ∨ r = row0111) →
    (iter rule54sq t r = row1101 ∨ iter rule54sq t r = row0111) := by
  induction t with
  | zero => intro r h; exact h
  | succ t ih =>
    intro r h
    show iter rule54sq t (rule54sq r) = row1101 ∨ iter rule54sq t (rule54sq r) = row0111
    apply ih
    rcases h with rfl | rfl
    · exact Or.inr sq_1101
    · exact Or.inl sq_0111

/-- **The example.** The word 001 occurs in the orbit of 0010 under the
square of Rule 54 and not in that of 1101, while the columns of 0010 are
the successor of the columns of 1101 under rule 766. Hence no family of
patterns of rule 766 transfers the word 001 of the square of Rule 54
under the encoding by constant columns. -/
theorem no_transfer_001 (P : Pattern Bool → Prop) :
    ¬TransfersUnder (Rule.ofNat 990).ca columns rule54sq has001 P := by
  apply obstruction (a := row0010) (b := row1101) (n := 1) (v := (0, 0))
  · show columns row0010 = shift (0, 0) ((Rule.ofNat 990).ca.step (columns row1101))
    rw [columns_step, next_1101]
    funext x y
    show row0010 x = row0010 (x + 0)
    rw [Int.add_zero]
  · exact ⟨0, has001_0010⟩
  · rintro ⟨t, h⟩
    rcases orbit_1101 t row1101 (Or.inl rfl) with e | e
    · rw [e] at h; exact no001_1101 h
    · rw [e] at h; exact no001_0111 h

/-! ### Part 3. The transfer theorem in these terms -/

variable {S : Type}

/-- Either of two events. -/
def Event.or (e e' : Event S) : Event S where
  window := e.window ++ e'.window
  test v := e.test (fun i => v ⟨i.val, by rw [List.length_append]; omega⟩) ||
    e'.test (fun i => v ⟨e.window.length + i.val, by rw [List.length_append]; omega⟩)

theorem Event.or_holds (e e' : Event S) (a : Int → S) (x : Int) :
    (e.or e').holds a x = (e.holds a x || e'.holds a x) := by
  have l : (fun i : Fin e.window.length => a (x + (e.window ++ e'.window).get
      ⟨i.val, by rw [List.length_append]; omega⟩)) = fun i => a (x + e.window.get i) := by
    funext i
    simp only [List.get_eq_getElem]
    rw [List.getElem_append_left i.isLt]
  have r : (fun i : Fin e'.window.length => a (x + (e.window ++ e'.window).get
      ⟨e.window.length + i.val, by rw [List.length_append]; omega⟩))
      = fun i => a (x + e'.window.get i) := by
    funext i
    simp only [List.get_eq_getElem]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
  have l' := congrArg e.test l
  have r' := congrArg e'.test r
  calc (e.or e').holds a x
      = (e.test (fun i => a (x + (e.window ++ e'.window).get
          ⟨i.val, by rw [List.length_append]; omega⟩)) ||
        e'.test (fun i => a (x + (e.window ++ e'.window).get
          ⟨e.window.length + i.val, by rw [List.length_append]; omega⟩))) := rfl
    _ = (e.holds a x || e'.holds a x) := by rw [l', r']; rfl

/-- One of finitely many patterns is present. -/
def Event.anyOf [DecidableEq S] : List (List (Int × S)) → Event S
  | [] => ⟨[], fun _ => false⟩
  | l :: L => (Event.pattern l).or (Event.anyOf L)

theorem Event.anyOf_holds [DecidableEq S] (L : List (List (Int × S))) (a : Int → S) (x : Int) :
    (Event.anyOf L).holds a x = true ↔ ∃ l ∈ L, ∀ p ∈ l, a (x + p.1) = p.2 := by
  induction L with
  | nil =>
    constructor
    · intro h
      cases h
    · rintro ⟨_, h, _⟩
      cases h
  | cons l L ih =>
    rw [Event.anyOf, Event.or_holds, Bool.or_eq_true, Event.pattern_holds, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

/-- **Transfer in every intrinsically universal automaton.** Let G be a
one-dimensional automaton on a finite alphabet and L a finite set of
patterns of rows. There are a block ψ s for every letter s, a block τ, a
delay g and two states p ≠ q, all fixed before the row, such that for every
row a, started as the plane with the blocks ψ (a i) in one block row and τ
elsewhere:
the host shows the block of each letter of generation k at step g k, and
some pattern of L occurs in the orbit of a exactly if p, p, q, q occurs in
some column of the host orbit at the spacing w m, at any translate and any
time. The encoding depends on G and on L. -/
theorem transfer_under {F : Automaton β} (universal : IntrinsicallyUniversal F)
    (code : Coded S) (G : Line S) (L : List (List (Int × S))) :
    ∃ (w : Int) (g m : Nat) (ψ : S → Int → Int → β) (τ : Int → Int → β) (p q : β),
      0 < w ∧ 0 < g ∧ 0 < m ∧ p ≠ q ∧ BlockInjective w ψ ∧
      (∀ s, ∃ i j, 0 ≤ i ∧ i < w ∧ 0 ≤ j ∧ j < w ∧ ψ s i j ≠ τ i j) ∧
      (∀ (a : Int → S) (k : Nat) (x i j : Int), 0 ≤ i → i < w → 0 ≤ j → j < w →
        iter F.step (g*k) (plane w ψ τ a) (w*x+i) j = ψ (iter G.step k a x) i j) ∧
      TransfersUnder F (plane w ψ τ) G.step (fun r => ∃ l ∈ L, Present l r)
        (· = stamps (w*m) p q) := by
  classical
  obtain ⟨w, g, m, ψ, τ, p, q, hw, hg, hm, ne, _, _, inj, diff, shown, iff, _⟩ :=
    transfer universal code G (Event.anyOf L)
  refine ⟨w, g, m, ψ, τ, p, q, hw, hg, hm, ne, inj, diff, shown, fun a => ?_⟩
  constructor
  · rintro ⟨t, l, hl, x, h⟩
    obtain ⟨t', X, Y, hit⟩ := (iff a).1 ⟨t, x, (Event.anyOf_holds L _ x).2 ⟨l, hl, h⟩⟩
    exact ⟨_, rfl, t', X, Y, hit⟩
  · rintro ⟨_, rfl, t', X, Y, hit⟩
    obtain ⟨t, x, h⟩ := (iff a).2 ⟨t', X, Y, hit⟩
    obtain ⟨l, hl, h⟩ := (Event.anyOf_holds L _ x).1 h
    exact ⟨t, l, hl, x, h⟩

/-- The same for one pattern of the source. -/
theorem transfer_pattern {F : Automaton β} (universal : IntrinsicallyUniversal F)
    (code : Coded S) (G : Line S) (l : List (Int × S)) :
    ∃ (w : Int) (g m : Nat) (ψ : S → Int → Int → β) (τ : Int → Int → β) (p q : β),
      0 < w ∧ 0 < g ∧ 0 < m ∧ p ≠ q ∧ BlockInjective w ψ ∧
      (∀ s, ∃ i j, 0 ≤ i ∧ i < w ∧ 0 ≤ j ∧ j < w ∧ ψ s i j ≠ τ i j) ∧
      (∀ (a : Int → S) (k : Nat) (x i j : Int), 0 ≤ i → i < w → 0 ≤ j → j < w →
        iter F.step (g*k) (plane w ψ τ a) (w*x+i) j = ψ (iter G.step k a x) i j) ∧
      TransfersUnder F (plane w ψ τ) G.step (Present l) (· = stamps (w*m) p q) := by
  obtain ⟨w, g, m, ψ, τ, p, q, hw, hg, hm, ne, inj, diff, shown, tr⟩ :=
    transfer_under universal code G [l]
  refine ⟨w, g, m, ψ, τ, p, q, hw, hg, hm, ne, inj, diff, shown, fun a => ?_⟩
  rw [← tr a]
  simp [SourceOccurs]

/-- The four cells of the host pattern are distinct. -/
theorem stamps_cells {w : Int} {m : Nat} (hw : 0 < w) (hm : 0 < m) (p q : β) :
    (stamps (w*m) p q).length = 4 ∧
    ((stamps (w*m) p q).map fun r => (r.1, r.2.1)).Nodup :=
  ⟨rfl, stamps_distinct (Int.mul_pos hw (by omega)) p q⟩

/-- The encoding depends on the row only inside the blocks of height
zero, and there only through the letter of the block. -/
theorem plane_agree (w : Int) (ψ : S → Int → Int → β) (τ : Int → Int → β)
    (a b : Int → S) (x y : Int) (h : y / w ≠ 0 ∨ a (x / w) = b (x / w)) :
    plane w ψ τ a x y = plane w ψ τ b x y := by
  unfold plane
  rcases h with h | h
  · simp only [h, ↓reduceIte]
  · rw [h]

/-- Rows that differ only on the sites lo ≤ i < hi have encodings that
differ only inside the rectangle of the blocks of these sites. -/
theorem plane_finite {w : Int} (hw : 0 < w) (ψ : S → Int → Int → β) (τ : Int → Int → β)
    (a b : Int → S) (lo hi : Int) (same : ∀ i, i < lo ∨ hi ≤ i → a i = b i) (x y : Int)
    (out : x < w * lo ∨ w * hi ≤ x ∨ y < 0 ∨ w ≤ y) :
    plane w ψ τ a x y = plane w ψ τ b x y := by
  apply plane_agree
  rcases out with h | h | h | h
  · right
    apply same
    left
    rw [Int.mul_comm] at h
    exact Int.ediv_lt_of_lt_mul hw h
  · right
    apply same
    right
    rw [Int.mul_comm] at h
    exact Int.le_ediv_of_mul_le hw h
  · left
    exact ediv_ne_zero hw y (Or.inl h)
  · left
    exact ediv_ne_zero hw y (Or.inr h)

/-- A period of the row at a site gives a horizontal period of the
encoding on the columns of its block. -/
theorem plane_period {w : Int} (hw : 0 < w) (ψ : S → Int → Int → β) (τ : Int → Int → β)
    (a : Int → S) (p x y : Int) (per : a (x / w + p) = a (x / w)) :
    plane w ψ τ a (x + w * p) y = plane w ψ τ a x y := by
  unfold plane
  have h1 : (x + w * p) / w = x / w + p := Int.add_mul_ediv_left x p (Int.ne_of_gt hw)
  have h2 : (x + w * p) % w = x % w := Int.add_mul_emod_self_left x w p
  rw [h1, h2, per]

#print axioms obstruction
#print axioms no_transfer_001
#print axioms square_simulated
#print axioms columns_reach
#print axioms transfer_under
#print axioms transfer_pattern
#print axioms plane_finite
#print axioms plane_period

end CA.Transfer
