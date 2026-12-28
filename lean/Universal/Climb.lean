/-
The tower checker handles any elementary local rule. Theorem D uses Rule 110, and Rule54/Climb54 uses Rule 54.
Blocks are stacked in rows, one row for each generation. A block rests until the signals of its generation arrive; what happens then depends on a few nearby symbols, and it ends in a picture that stays, or alternates between two forms.
A symbol says whether, and in which form, a signal enters a block: 0 is no signal, any other symbol is a 1 (it may arrive a few steps earlier or later, or leave the wire changed in another way).
-/
import Universal.Blocks
import Universal.Rule110
namespace CA

/-- symbols entering a row of blocks -/
abbrev Row := Int → Nat

def Row.shift (c : Row) (j : Int) : Row := fun i => c (j + i)

/-- A choice that looks at finitely many symbols. -/
inductive Choice (α : Type) where
  | is (a : α)
  | ask (i : Int) (v : Nat) (yes no : Choice α)

def Choice.at {α : Type} : Choice α → Row → α
  | is a, _ => a
  | ask i v yes no, c => if c i = v then yes.at c else no.at c

def Choice.reads {α : Type} : Choice α → List Int
  | is _ => []
  | ask i _ yes no => i :: (yes.reads ++ no.reads)

theorem Choice.congr {α : Type} (d : Choice α) (c c' : Row) (h : ∀ i, i ∈ d.reads → c i = c' i) : d.at c = d.at c' := by
  induction d with
  | is a => rfl
  | ask i v yes no h1 h2 =>
    simp only [Choice.reads, List.mem_cons, List.mem_append] at h
    simp only [Choice.at]
    rw [h i (Or.inl rfl), h1 (fun j hj => h j (Or.inr (Or.inl hj))), h2 (fun j hj => h j (Or.inr (Or.inr hj)))]

/-- What a seam shows as time goes on: a search tree over the times of its changes. -/
inductive Film where
  | still (s : Nat)
  | cut (t : Nat) (before after : Film)

def Film.at : Film → Nat → Nat
  | still s, _ => s
  | cut t a b, k => if k < t then a.at k else b.at k

/-- nothing changes after time L -/
def Film.over (L : Nat) : Film → Bool
  | still _ => true
  | cut t a b => decide (t ≤ L) && a.over L && b.over L

theorem Film.at_over {L : Nat} (f : Film) (h : f.over L = true) (k : Nat) (hk : L ≤ k) : f.at k = f.at L := by
  induction f with
  | still s => rfl
  | cut t a b _ hb =>
    simp only [Film.over, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Film.at, show ¬ k < t by omega, show ¬ L < t by omega, ite_eq_right, not_false_iff]
    exact hb h.2

/-! ### Runs that settle -/

/-- n more steps, checking the seams; then two more, after which the picture must be back -/
def Shape.settles (b : Shape) (r : Rule) (q : Seams) : Nat → Nat → Nat → Bool
  | 0, t, s => b.seamsOk q t s && b.seamsOk q (t + 1) (b.next r q t s) && b.next r q (t + 1) (b.next r q t s) == s
  | n + 1, t, s => b.seamsOk q t s && b.settles r q n (t + 1) (b.next r q t s)

/-- the seams do not change after time L -/
def Seams.Over (q : Seams) (L : Nat) : Prop := ∀ k, L ≤ k → q.left k = q.left L ∧ q.right k = q.right L ∧ q.up k = q.up L ∧ q.down k = q.down L

theorem Shape.frame_over (b : Shape) {q : Seams} {L : Nat} (h : q.Over L) (k : Nat) (hk : L ≤ k) : b.frame q k = b.frame q L := by
  obtain ⟨a1, a2, a3, a4⟩ := h k hk; simp only [Shape.frame, a1, a2, a3, a4]

theorem Shape.seamsOk_over (b : Shape) {q : Seams} {L : Nat} (h : q.Over L) (k s : Nat) (hk : L ≤ k) : b.seamsOk q k s = b.seamsOk q L s := by
  obtain ⟨a1, a2, a3, a4⟩ := h k hk; simp only [Shape.seamsOk, a1, a2, a3, a4]

theorem Shape.settles_sound (b : Shape) (r : Rule) (q : Seams) (s0 : Nat) : ∀ n t, q.Over (t + n) → b.settles r q n t (b.state r q s0 t) = true →
    ∀ k, t ≤ k → b.seamsOk q k (b.state r q s0 k) = true := by
  intro n
  induction n with
  | zero =>
    intro t o h
    simp only [Shape.settles, Bool.and_eq_true, beq_iff_eq] at h
    rw [Nat.add_zero] at o
    have nx : ∀ j s, b.next r q (t + j) s = b.next r q t s := by
      intro j s; simp only [Shape.next]; rw [b.frame_over o (t + j + 1) (by omega), b.frame_over o (t + 1) (by omega)]
    have per : ∀ j, b.state r q s0 (t + j + 2) = b.state r q s0 (t + j) := by
      intro j
      induction j with
      | zero => exact h.2
      | succ j ih =>
        have e1 : b.state r q s0 (t + (j + 1) + 2) = b.next r q (t + (j + 2)) (b.state r q s0 (t + j + 2)) := rfl
        have e2 : b.state r q s0 (t + (j + 1)) = b.next r q (t + j) (b.state r q s0 (t + j)) := rfl
        rw [e1, e2, ih, nx, nx]
    have two : ∀ j, b.seamsOk q (t + j) (b.state r q s0 (t + j)) = true ∧ b.seamsOk q (t + j + 1) (b.state r q s0 (t + j + 1)) = true := by
      intro j
      induction j with
      | zero => exact ⟨h.1.1, h.1.2⟩
      | succ j ih =>
        refine ⟨ih.2, ?_⟩
        show b.seamsOk q (t + j + 2) (b.state r q s0 (t + j + 2)) = true
        rw [per, b.seamsOk_over o _ _ (by omega), ← b.seamsOk_over o (t + j) _ (by omega)]; exact ih.1
    intro k hk
    have := (two (k - t)).1
    rwa [show t + (k - t) = k by omega] at this
  | succ n ih =>
    intro t o h k hk
    simp only [Shape.settles, Bool.and_eq_true] at h
    by_cases e : k = t
    · subst e; exact h.1
    · exact ih (t + 1) (by rw [show t + 1 + n = t + (n + 1) by omega]; exact o) h.2 k (by omega)

/-- from the settling time on, the picture repeats every two steps -/
theorem Shape.settles_period (b : Shape) (r : Rule) (q : Seams) (s0 : Nat) : ∀ n t, q.Over (t + n) → b.settles r q n t (b.state r q s0 t) = true →
    ∀ j, b.state r q s0 (t + n + j + 2) = b.state r q s0 (t + n + j) := by
  intro n
  induction n with
  | zero =>
    intro t o h
    simp only [Shape.settles, Bool.and_eq_true, beq_iff_eq] at h
    rw [Nat.add_zero] at o ⊢
    have nx : ∀ j s, b.next r q (t + j) s = b.next r q t s := by
      intro j s; simp only [Shape.next]; rw [b.frame_over o (t + j + 1) (by omega), b.frame_over o (t + 1) (by omega)]
    intro j
    induction j with
    | zero => exact h.2
    | succ j ih =>
      have e1 : b.state r q s0 (t + (j + 1) + 2) = b.next r q (t + (j + 2)) (b.state r q s0 (t + j + 2)) := rfl
      have e2 : b.state r q s0 (t + (j + 1)) = b.next r q (t + j) (b.state r q s0 (t + j)) := rfl
      rw [e1, e2, ih, nx, nx]
  | succ n ih =>
    intro t o h
    simp only [Shape.settles, Bool.and_eq_true] at h
    have := ih (t + 1) (by rw [show t + 1 + n = t + (n + 1) by omega]; exact o) h.2
    rwa [show t + 1 + n = t + (n + 1) by omega] at this

/-! ### Towers -/

structure Tower where
  b : Shape
  /-- the block at rest -/
  rest : Nat
  /-- the end cap below a cell that starts as 0, as 1 -/
  cap : Bool → Nat
  /-- films of the left seam of a block, of its lower seam (rows H - 1 and H), of the left seam of an end cap -/
  V : Choice Film
  D : Choice Film
  C : Choice Film
  /-- the symbol entering the block above -/
  N : Choice Nat
  /-- steps per generation; steps until a block has settled -/
  G : Nat
  L : Nat
  /-- symbols in the first row; symbols in later rows; the nearby places that matter -/
  first : List Nat
  later : List Nat
  K : List Int
  /-- readout: time, column, value for 0 -/
  d : Nat
  px : Nat
  v : Bool
  /-- drift in columns per generation -/
  s : Int

def Tower.up (T : Tower) (c : Row) : Row := fun i => T.N.at (c.shift i)

def Tower.seams (T : Tower) (c : Row) : Seams :=
  ⟨(T.V.at c).at, (T.V.at (c.shift 1)).at, fun t => (T.D.at (T.up c)).at (t - T.G), (T.D.at c).at⟩

def Tower.capSeams (T : Tower) (c : Row) : Seams := ⟨(T.C.at c).at, (T.C.at (c.shift 1)).at, (T.D.at c).at, fun _ => 0⟩

def Tower.start (T : Tower) (c : Row) : Nat := T.rest &&& T.b.inner ||| T.b.frame (T.seams c) 0
def Tower.capStart (T : Tower) (c : Row) : Nat := T.cap (c 0 != 0) &&& T.b.inner ||| T.b.frame (T.capSeams c) 0

/-- The tower reverses the row and drifts by s columns at each generation. -/
def Tower.bitOf (T : Tower) (f : Elementary) (c : Row) : Bool :=
  f (c (1 - T.s) != 0) (c (-T.s) != 0) (c (-1 - T.s) != 0)

/-- the check of a block that sees the symbols c -/
def Tower.checkBlock (T : Tower) (f : Elementary) (r : Rule) (c : Row) : Bool :=
  (T.V.at c).over T.L && (T.V.at (c.shift 1)).over T.L && (T.D.at (T.up c)).over (T.L - T.G) && (T.D.at c).over T.L &&
  ((r.packedStep T.b.w T.b.full (T.start c) &&& T.b.inner) ||| T.b.frame (T.seams c) 0) == T.start c &&
  T.later.contains (T.N.at c) && (T.N.at c != 0) == T.bitOf f c && ((T.D.at c).at T.d).testBit (T.px + 1) == (T.v ^^ (c 0 != 0)) &&
  T.b.settles r (T.seams c) T.L 0 (T.start c)

/-- The check used by the Rule 110 certificates. -/
def Tower.blockOk (T : Tower) := T.checkBlock local110

/-- a block that has passed the check stays as it is after step L, or alternates between two pictures -/
theorem Tower.block_period (T : Tower) (r : Rule) (c : Row) (hGL : T.G ≤ T.L) (h : T.blockOk r c = true) (j : Nat) :
    T.b.state r (T.seams c) (T.start c) (T.L + j + 2) = T.b.state r (T.seams c) (T.start c) (T.L + j) := by
  simp only [Tower.blockOk, Tower.checkBlock, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, _⟩, _⟩, _⟩, _⟩, q5⟩ := h
  have := T.b.settles_period r (T.seams c) (T.start c) T.L 0 ?_ q5 j
  · rwa [Nat.zero_add] at this
  · intro k hk
    rw [Nat.zero_add] at hk ⊢
    exact ⟨Film.at_over _ o1 k hk, Film.at_over _ o2 k hk, Film.at_over _ o3 (k - T.G) (by omega), Film.at_over _ o4 k hk⟩

/-- the check of an end cap -/
def Tower.capOk (T : Tower) (r : Rule) (c : Row) : Bool :=
  (T.C.at c).over T.L && (T.C.at (c.shift 1)).over T.L && (T.D.at c).over T.L && T.b.settles r (T.capSeams c) T.L 0 (T.capStart c)

/-- the nearby places include all that is looked at -/
def Tower.near (T : Tower) : Bool :=
  T.K.contains 0 && T.K.contains (1 - T.s) && T.K.contains (-T.s) && T.K.contains (-1 - T.s) &&
  T.V.reads.all (fun i => T.K.contains i && T.K.contains (1 + i)) && T.C.reads.all (fun i => T.K.contains i && T.K.contains (1 + i)) &&
  T.N.reads.all (fun i => T.K.contains i) && T.D.reads.all (fun i => i == 0) && decide (T.G ≤ T.L) && decide (0 < T.G) && decide (T.px < T.b.W) && T.first.contains 0 && T.first.contains 1

/-- all rows of symbols from A on the places K -/
def rowsOver (A : List Nat) : List Int → List Row
  | [] => [fun _ => 0]
  | i :: K => (rowsOver A K).flatMap fun c => A.map fun v => fun j => if j = i then v else c j

theorem rows_over_all (A : List Nat) (c : Row) (h : ∀ i, c i ∈ A) (K : List Int) : ∃ c', c' ∈ rowsOver A K ∧ ∀ i, i ∈ K → c' i = c i := by
  induction K with
  | nil => exact ⟨fun _ => 0, by simp [rowsOver], by simp⟩
  | cons k K ih =>
    obtain ⟨c', h1, h2⟩ := ih
    refine ⟨fun j => if j = k then c k else c' j, ?_, ?_⟩
    · simp only [rowsOver, List.mem_flatMap, List.mem_map]; exact ⟨c', h1, c k, h k, rfl⟩
    · intro i hi
      by_cases e : i = k
      · subst e; simp
      · simp only [e, ite_eq_right, not_false_iff]
        rcases List.mem_cons.1 hi with q | q
        · exact absurd q e
        · exact h2 i q

/-- the runs may be checked one at a time (this keeps the memory needed small) -/
theorem all_of_getD (l : List Row) (f : Row → Bool) (h : ∀ i, i < l.length → f (l.getD i fun _ => 0) = true) : l.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
  have := h i hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, e] at this

theorem Row.shift_shift (c : Row) (i j : Int) : (c.shift i).shift j = c.shift (i + j) := by funext x; simp only [Row.shift, Int.add_assoc]
theorem Row.shift_zero (c : Row) : c.shift 0 = c := by funext x; simp only [Row.shift, Int.zero_add]
theorem Tower.up_shift (T : Tower) (c : Row) (j : Int) : T.up (c.shift j) = (T.up c).shift j := by
  funext i; simp only [Tower.up, Row.shift_shift]; rfl

/-- symbols entering generation k -/
def Tower.gen (T : Tower) (c : Row) : Nat → Row
  | 0 => c
  | k + 1 => T.up (T.gen c k)

theorem iter_succ' {α : Type} (f : α → α) (n : Nat) (a : α) : iter f (n + 1) a = f (iter f n a) := by rw [iter_add]; rfl

/-- the evolution of block (i, j): j ≤ 0 is generation -j, j = 1 the end cap, below that nothing -/
def Tower.ev (T : Tower) (r : Rule) (c : Row) (i j : Int) (t : Nat) (x y : Int) : Bool :=
  if j ≤ 0 then T.b.cell (T.b.state r (T.seams ((T.gen c (-j).toNat).shift i)) (T.start ((T.gen c (-j).toNat).shift i)) (t - T.G * (-j).toNat)) x y
  else if j = 1 then T.b.cell (T.b.state r (T.capSeams (c.shift i)) (T.capStart (c.shift i)) t) x y
  else false

/-- The finite hypotheses supplied by each rule certificate. -/
structure Tower.Valid (T : Tower) (r : Rule) (f : Elementary := local110) : Prop where
  quiet : r.born 0 = false
  shape : T.b.ok = true
  near : T.near = true
  caps : (rowsOver T.first T.K).all (T.capOk r) = true
  first : (rowsOver T.first T.K).all (T.checkBlock f r) = true
  later : (rowsOver T.later T.K).all (T.checkBlock f r) = true

/-- Each column repeats above the cap and is dead below it. -/
def Tower.picture (T : Tower) (u : Bool) (x y : Int) : Bool :=
  if y / (T.b.H : Int) ≤ 0 then T.b.cell T.rest x (y % T.b.H)
  else if y / (T.b.H : Int) = 1 then T.b.cell (T.cap u) x (y % T.b.H)
  else false

def Tower.plane (T : Tower) (a : Int → Bool) : Config Bool :=
  fun x y => T.picture (a (-(x / (T.b.W : Int)))) (x % T.b.W) y

namespace Tower.Valid
variable {T : Tower} {r : Rule} {f : Elementary} (v : T.Valid r f)
private theorem bottom_bit (hb : T.b.ok = true) : ∀ s f x y, y < 2 → x < T.b.W → (s >>> (T.b.H * T.b.w)) &&& T.b.umask = f → cellAt T.b.w s (x + 1) (y + T.b.H) = f.testBit (y * T.b.w + (x + 1)) := by
  intro s f x y hy hx e; rw [← e]; simp only [cellAt, Nat.testBit_and, Nat.testBit_shiftRight, T.b.ok_u hb x y hy hx, Bool.and_true]; congr 1; rw [Nat.add_mul]; omega

private theorem seam_masks : ∀ q t s, T.b.seamsOk q t s = true → s &&& T.b.vmask = q.left t ∧ (s >>> T.b.W) &&& T.b.vmask = q.right t ∧ s &&& T.b.umask = q.up t ∧ (s >>> (T.b.H * T.b.w)) &&& T.b.umask = q.down t := by
  intro q t s h
  simp only [Shape.seamsOk, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem nat_succ : ∀ n : Nat, ((n : Int) + 1).toNat = n + 1 := fun n => by omega

private theorem ev_block : ∀ c i j t x y, j ≤ 0 → T.ev r c i j t x y =
    T.b.cell (T.b.state r (T.seams ((T.gen c (-j).toNat).shift i)) (T.start ((T.gen c (-j).toNat).shift i)) (t - T.G * (-j).toNat)) x y := by
  intro c i j t x y h; simp only [Tower.ev, h, ite_eq_left]

private theorem ev_cap : ∀ c i t x y, T.ev r c i 1 t x y = T.b.cell (T.b.state r (T.capSeams (c.shift i)) (T.capStart (c.shift i)) t) x y := by
  intro c i t x y; simp [Tower.ev]

private theorem ev_dead : ∀ c i j t x y, 2 ≤ j → T.ev r c i j t x y = false := by
  intro c i j t x y h; simp only [Tower.ev, show ¬ j ≤ 0 by omega, show ¬ j = 1 by omega, ite_eq_right, not_false_iff]

private theorem row_cases : ∀ j : Int, j ≤ 0 ∨ j = 1 ∨ 2 ≤ j := by intro j; omega

include v

theorem parameters : T.G ≤ T.L ∧ 0 < T.G ∧ T.px < T.b.W ∧ 0 ∈ T.first ∧ 1 ∈ T.first := by
  have hn := v.near
  simp only [Tower.near, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hn
  exact ⟨hn.1.1.1.1.2, hn.1.1.1.2, hn.1.1.2, hn.1.2, hn.2⟩

/-- The seam films, next symbol and readout are correct for all local times. -/
theorem block_sound : ∀ c, T.checkBlock f r c = true → (∀ t, T.b.seamsOk (T.seams c) t (T.b.state r (T.seams c) (T.start c) t) = true) ∧
    ((r.packedStep T.b.w T.b.full (T.start c) &&& T.b.inner) ||| T.b.frame (T.seams c) 0) = T.start c ∧ T.N.at c ∈ T.later ∧ (T.N.at c != 0) = T.bitOf f c ∧
    ((T.D.at c).at T.d).testBit (T.px + 1) = (T.v ^^ (c 0 != 0)) := by
  have hGL := v.parameters.1
  intro c h
  simp only [Tower.checkBlock, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, q1⟩, q2⟩, q3⟩, q4⟩, q5⟩ := h
  refine ⟨fun t => T.b.settles_sound r _ _ T.L 0 ?_ q5 t (by omega), q1, q2, q3, q4⟩
  intro k hk
  rw [Nat.zero_add] at hk ⊢
  exact ⟨Film.at_over _ o1 k hk, Film.at_over _ o2 k hk, Film.at_over _ o3 (k - T.G) (by omega), Film.at_over _ o4 k hk⟩

omit v in
theorem cap_sound : ∀ c, T.capOk r c = true → ∀ t, T.b.seamsOk (T.capSeams c) t (T.b.state r (T.capSeams c) (T.capStart c) t) = true := by
  intro c h t
  simp only [Tower.capOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, q5⟩ := h
  refine T.b.settles_sound r _ _ T.L 0 ?_ q5 t (by omega)
  intro k hk
  rw [Nat.zero_add] at hk ⊢
  exact ⟨Film.at_over _ o1 k hk, Film.at_over _ o2 k hk, Film.at_over _ o3 k hk, rfl⟩

/-- Lift the enumerated windows to every cap and every generation. -/
theorem checked_rows :
    (∀ c : Row, (∀ i, c i ∈ T.first) → T.capOk r c = true) ∧
    (∀ c : Row, (∀ i, c i ∈ T.first) → ∀ k i, T.checkBlock f r ((T.gen c k).shift i) = true) := by
  have hn := v.near
  simp only [Tower.near, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, nV⟩, nC⟩, nN⟩, nD⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hn
  -- a check done for finitely many rows holds for all
  have transfer : ∀ c c' : Row, (∀ i, i ∈ T.K → c' i = c i) → T.V.at c' = T.V.at c ∧ T.V.at (c'.shift 1) = T.V.at (c.shift 1) ∧ T.C.at c' = T.C.at c ∧
      T.C.at (c'.shift 1) = T.C.at (c.shift 1) ∧ T.N.at c' = T.N.at c ∧ T.D.at c' = T.D.at c ∧ T.D.at (T.up c') = T.D.at (T.up c) ∧ c' 0 = c 0 ∧ T.bitOf f c' = T.bitOf f c := by
    intro c c' h
    have hN : T.N.at c' = T.N.at c := T.N.congr _ _ fun i hi => h i (nN i hi)
    refine ⟨T.V.congr _ _ fun i hi => h i (nV i hi).1, T.V.congr _ _ fun i hi => h _ (nV i hi).2, T.C.congr _ _ fun i hi => h i (nC i hi).1,
      T.C.congr _ _ fun i hi => h _ (nC i hi).2, hN, T.D.congr _ _ fun i hi => ?_, T.D.congr _ _ fun i hi => ?_, h 0 k0, ?_⟩
    · rw [nD i hi]; exact h 0 k0
    · rw [nD i hi]; simp only [Tower.up, Row.shift_zero]; exact hN
    · simp only [Tower.bitOf, h _ k1, h _ k2, h _ k3]
  have block : ∀ A, (rowsOver A T.K).all (T.checkBlock f r) = true → ∀ c : Row, (∀ i, c i ∈ A) → T.checkBlock f r c = true := by
    intro A hA c hc
    obtain ⟨c', m, e⟩ := rows_over_all A c hc T.K
    have := List.all_eq_true.1 hA c' m
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := transfer c c' e
    simpa only [Tower.checkBlock, Tower.start, Tower.seams, a1, a2, a3, a4, a5, a6, a7, a8, a9] using this
  have caps : ∀ c : Row, (∀ i, c i ∈ T.first) → T.capOk r c = true := by
    intro c hc
    obtain ⟨c', m, e⟩ := rows_over_all _ c hc T.K
    have := List.all_eq_true.1 v.caps c' m
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := transfer c c' e
    simpa only [Tower.capOk, Tower.capStart, Tower.capSeams, a1, a2, a3, a4, a5, a6, a7, a8, a9] using this
  refine ⟨caps, ?_⟩
  intro c hc k
  induction k with
  | zero => intro i; exact block _ v.first _ fun j => hc _
  | succ k ih => intro i; exact block _ v.later _ fun j => (v.block_sound _ (ih (i + j))).2.2.1

/-- Both blocks at every seam see the same two rows or columns at every time. -/
theorem tiling : ∀ c : Row, (∀ i, c i ∈ T.first) → ∀ t, Tiling r T.b.W T.b.H t (T.ev r c) := by
  have hb := v.shape
  obtain ⟨pW, pH⟩ := T.b.ok_pos hb
  obtain ⟨caps, genOk⟩ := v.checked_rows
  -- cells at a seam, from the seam's picture
  have cV : ∀ s f x y, x < 2 → y < T.b.H → s &&& T.b.vmask = f → cellAt T.b.w s x (y + 1) = f.testBit ((y + 1) * T.b.w + x) := by
    intro s f x y hx hy e; rw [← e]; simp only [cellAt, Nat.testBit_and, T.b.ok_v hb x y hx hy, Bool.and_true]
  have cV' : ∀ s f x y, x < 2 → y < T.b.H → (s >>> T.b.W) &&& T.b.vmask = f → cellAt T.b.w s (x + T.b.W) (y + 1) = f.testBit ((y + 1) * T.b.w + x) := by
    intro s f x y hx hy e; rw [← e]; simp only [cellAt, Nat.testBit_and, Nat.testBit_shiftRight, T.b.ok_v hb x y hx hy, Bool.and_true]; congr 1; omega
  have cU : ∀ s f x y, y < 2 → x < T.b.W → s &&& T.b.umask = f → cellAt T.b.w s (x + 1) y = f.testBit (y * T.b.w + (x + 1)) := by
    intro s f x y hy hx e; rw [← e]; simp only [cellAt, Nat.testBit_and, T.b.ok_u hb x y hy hx, Bool.and_true]
  intro c hc G'
  have B := fun k i => v.block_sound _ (genOk c hc k i)
  have C := fun i => cap_sound (T := T) (r := r) (c.shift i) (caps _ fun j => hc _)
  -- the two sides of the seams
  have vert : ∀ i j t (x y : Nat), x < 2 → y < T.b.H → T.ev r c i j t (((x + T.b.W : Nat) : Int) - 1) y = T.ev r c (i + 1) j t ((x : Int) - 1) y := by
    intro i j t x y hx hy
    have e1 : (((x + T.b.W : Nat) : Int) - 1 + 1).toNat = x + T.b.W := by omega
    have e2 : ((x : Int) - 1 + 1).toNat = x := by omega
    rcases row_cases j with h | h | h
    · rw [ev_block _ _ _ _ _ _ h, ev_block _ _ _ _ _ _ h]
      simp only [Shape.cell, e1, e2, nat_succ]
      rw [cV' _ _ x y hx hy (seam_masks _ _ _ ((B _ i).1 _)).2.1, cV _ _ x y hx hy (seam_masks _ _ _ ((B _ (i + 1)).1 _)).1]
      simp only [Tower.seams, Row.shift_shift]
    · subst h
      rw [ev_cap, ev_cap]
      simp only [Shape.cell, e1, e2, nat_succ]
      rw [cV' _ _ x y hx hy (seam_masks _ _ _ (C i _)).2.1, cV _ _ x y hx hy (seam_masks _ _ _ (C (i + 1) _)).1]
      simp only [Tower.capSeams, Row.shift_shift]
    · rw [ev_dead _ _ _ _ _ _ h, ev_dead _ _ _ _ _ _ h]
  have horiz : ∀ i j t (x y : Nat), x < T.b.W → y < 2 → T.ev r c i j t x (((y + T.b.H : Nat) : Int) - 1) = T.ev r c i (j + 1) t x ((y : Int) - 1) := by
    intro i j t x y hx hy
    have e1 : (((y + T.b.H : Nat) : Int) - 1 + 1).toNat = y + T.b.H := by omega
    have e2 : ((y : Int) - 1 + 1).toNat = y := by omega
    rcases (by omega : j + 1 ≤ 0 ∨ j = 0 ∨ j = 1 ∨ 2 ≤ j) with h | h | h | h
    · rw [ev_block _ _ _ _ _ _ (show j ≤ 0 by omega), ev_block _ _ _ _ _ _ h]
      simp only [Shape.cell, e1, e2, nat_succ]
      rw [bottom_bit hb _ _ x y hy hx (seam_masks _ _ _ ((B _ i).1 _)).2.2.2, cU _ _ x y hy hx (seam_masks _ _ _ ((B _ i).1 _)).2.2.1]
      obtain ⟨k, hk⟩ : ∃ k : Nat, (-(j + 1)).toNat = k := ⟨_, rfl⟩
      have hk' : (-j).toNat = k + 1 := by omega
      rw [hk, hk']
      simp only [Tower.seams, Tower.up_shift, Tower.gen]
      rw [show t - T.G * k - T.G = t - T.G * (k + 1) by rw [Nat.mul_succ]; omega]
    · subst h
      rw [ev_block _ _ _ _ _ _ (show (0 : Int) ≤ 0 by omega), show (0 : Int) + 1 = 1 from rfl, ev_cap]
      simp only [Shape.cell, e1, e2, nat_succ]
      rw [bottom_bit hb _ _ x y hy hx (seam_masks _ _ _ ((B _ i).1 _)).2.2.2, cU _ _ x y hy hx (seam_masks _ _ _ (C i _)).2.2.1]
      rfl
    · subst h
      rw [ev_cap, ev_dead _ _ _ _ _ _ (show (2 : Int) ≤ 1 + 1 by omega)]
      simp only [Shape.cell, e1, nat_succ]
      rw [bottom_bit hb _ _ x y hy hx (seam_masks _ _ _ (C i _)).2.2.2]
      simp only [Tower.capSeams, Nat.zero_testBit]
    · rw [ev_dead _ _ _ _ _ _ h, ev_dead _ _ _ _ _ _ (show 2 ≤ j + 1 by omega)]
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j t x y _ hx hx' hy hy'
    rcases row_cases j with h | h | h
    · simp only [ev_block _ _ _ _ _ _ h]
      by_cases ht : T.G * (-j).toNat ≤ t
      · rw [show t + 1 - T.G * (-j).toNat = (t - T.G * (-j).toNat) + 1 by omega]
        exact T.b.cell_next hb r _ _ _ x y hx hx' hy hy'
      · rw [show t + 1 - T.G * (-j).toNat = 0 by omega, show t - T.G * (-j).toNat = 0 by omega]
        have q1 := (B (-j).toNat i).2.1
        let q := T.seams ((T.gen c (-j).toNat).shift i)
        have := T.b.cell_next hb r ⟨fun _ => q.left 0, fun _ => q.right 0, fun _ => q.up 0, fun _ => q.down 0⟩ 0 (T.start ((T.gen c (-j).toNat).shift i)) x y hx hx' hy hy'
        have e : T.b.next r ⟨fun _ => q.left 0, fun _ => q.right 0, fun _ => q.up 0, fun _ => q.down 0⟩ 0 (T.start ((T.gen c (-j).toNat).shift i)) = T.start ((T.gen c (-j).toNat).shift i) := q1
        rw [e] at this; exact this
    · subst h
      simp only [ev_cap]
      exact T.b.cell_next hb r _ _ _ x y hx hx' hy hy'
    · simp only [ev_dead _ _ _ _ _ _ h]
      exact v.quiet.symm
  · intro i j t y _ hy hy'
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hy
    have := vert i j t 1 y (by omega) (by omega)
    rw [show ((1 + T.b.W : Nat) : Int) - 1 = T.b.W by omega, show ((1 : Nat) : Int) - 1 = 0 by omega] at this; exact this
  · intro i j t y _ hy hy'
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hy
    have := vert (i - 1) j t 0 y (by omega) (by omega)
    rw [show ((0 + T.b.W : Nat) : Int) - 1 = T.b.W - 1 by omega, show ((0 : Nat) : Int) - 1 = -1 by omega, show i - 1 + 1 = i by omega] at this; exact this.symm
  · intro i j t x _ hx hx'
    obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    have := horiz i j t x 1 (by omega) (by omega)
    rw [show ((1 + T.b.H : Nat) : Int) - 1 = T.b.H by omega, show ((1 : Nat) : Int) - 1 = 0 by omega] at this; exact this
  · intro i j t x _ hx hx'
    obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    have := horiz i (j - 1) t x 0 (by omega) (by omega)
    rw [show ((0 + T.b.H : Nat) : Int) - 1 = T.b.H - 1 by omega, show ((0 : Nat) : Int) - 1 = -1 by omega, show j - 1 + 1 = j by omega] at this; exact this.symm

/-- The nonzero symbols in the successive rows implement the drifting source orbit. -/
theorem bits : ∀ (a : Int → Bool) k i, (T.gen (fun j => (a (-j)).toNat) k i != 0) = iter (rowStep f) k a (T.s * k - i) := by
  obtain ⟨_, _, _, f0, f1⟩ := v.parameters
  intro a k
  have hc : ∀ i, (fun j => (a (-j)).toNat) i ∈ T.first := by intro i; show (a (-i)).toNat ∈ T.first; cases a (-i) <;> assumption
  induction k with
  | zero => intro i; simp only [Tower.gen, iter, Int.natCast_zero, Int.mul_zero, Int.zero_sub]; cases a (-i) <;> rfl
  | succ k ih =>
    intro i
    have := (v.block_sound _ (v.checked_rows.2 _ hc k i)).2.2.2.1
    rw [iter_succ']
    show (T.N.at ((T.gen _ k).shift i) != 0) = _
    rw [this]
    simp only [Tower.bitOf, Row.shift, ih, rowStep]
    have e : T.s * ((k + 1 : Nat) : Int) = T.s * k + T.s := by rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
    rw [e, show T.s * (k : Int) - (i + (1 - T.s)) = T.s * k + T.s - i - 1 by omega, show T.s * (k : Int) - (i + -T.s) = T.s * k + T.s - i by omega,
      show T.s * (k : Int) - (i + (-1 - T.s)) = T.s * k + T.s - i + 1 by omega]

/-- The packed evolutions assemble to the actual orbit of the initial plane. -/
theorem assembly (a : Int → Bool) (t : Nat) :
    iter r.ca.step t (T.plane a) =
      whole T.b.W T.b.H (T.ev r (fun j => (a (-j)).toNat)) t := by
  have hb := v.shape
  obtain ⟨pW, pH⟩ := T.b.ok_pos hb
  obtain ⟨_, _, _, f0, f1⟩ := v.parameters
  have hH : (0 : Int) < T.b.H := by omega
  have hW : (0 : Int) < T.b.W := by omega
  let c : Row := fun j => (a (-j)).toNat
  have hc : ∀ i, c i ∈ T.first := by intro i; show (a (-i)).toNat ∈ T.first; cases a (-i) <;> assumption
  have begins : (fun x y => T.picture (a (-(x / (T.b.W : Int)))) (x % T.b.W) y) = whole T.b.W T.b.H (T.ev r c) 0 := by
    funext x y
    have x0 := Int.emod_nonneg x (Int.ne_of_gt hW); have x1 := Int.emod_lt_of_pos x hW
    have y0 := Int.emod_nonneg y (Int.ne_of_gt hH); have y1 := Int.emod_lt_of_pos y hH
    simp only [whole, Tower.picture]
    generalize x % (T.b.W : Int) = p at *; generalize y % (T.b.H : Int) = q at *
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le x0; obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le y0
    have g1 := T.b.ok_inner hb p q (by omega) (by omega)
    rcases row_cases (y / (T.b.H : Int)) with h | h | h
    · rw [ev_block _ _ _ _ _ _ h, ite_eq_left h, Nat.zero_sub]
      have g2 := T.b.frame_inner hb (T.seams ((T.gen c (-(y / (T.b.H : Int))).toNat).shift (x / T.b.W))) 0 p q (by omega) (by omega)
      simp only [Shape.cell, Shape.state, Tower.start, cellAt, nat_succ, Nat.testBit_or, Nat.testBit_and, g1, g2, Bool.and_true, Bool.or_false]
    · rw [ite_eq_right (by omega), ite_eq_left h, h, ev_cap]
      have g2 := T.b.frame_inner hb (T.capSeams (c.shift (x / T.b.W))) 0 p q (by omega) (by omega)
      have g3 : (c.shift (x / (T.b.W : Int)) 0 != 0) = a (-(x / (T.b.W : Int))) := by
        simp only [Row.shift, Int.add_zero, c]; cases a (-(x / (T.b.W : Int))) <;> rfl
      simp only [Shape.cell, Shape.state, Tower.capStart, cellAt, nat_succ, Nat.testBit_or, Nat.testBit_and, g1, g2, g3, Bool.and_true, Bool.or_false]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ev_dead _ _ _ _ _ _ h]
  unfold Tower.plane
  rw [begins]
  exact (v.tiling c hc t).whole_eq t (Nat.le_refl _)

/-- Read the designated bottom cell of the active block in the assembled plane. -/
theorem decode (a : Int → Bool) (k : Nat) (i : Int) :
    iter r.ca.step (T.G * k + T.d) (T.plane a)
      (T.b.W * (T.s * k - i) + T.px) (T.b.H - 1 - T.b.H * k) =
      (T.v ^^ iter (rowStep f) k a i) := by
  have hb := v.shape
  obtain ⟨pW, pH⟩ := T.b.ok_pos hb
  obtain ⟨_, _, hpx, f0, f1⟩ := v.parameters
  have hH : (0 : Int) < T.b.H := by omega
  have hW : (0 : Int) < T.b.W := by omega
  have natH' : ((T.b.H : Int) - 1 + 1).toNat = 0 + T.b.H := by omega
  rw [v.assembly]
  let c : Row := fun j => (a (-j)).toNat
  have hc : ∀ i, c i ∈ T.first := by intro i; show (a (-i)).toNat ∈ T.first; cases a (-i) <;> assumption
  have ex := (Int.ediv_emod_unique (a := (T.b.W : Int) * (T.s * k - i) + T.px) (r := T.px) (q := T.s * k - i) hW).2 ⟨by omega, by omega, by omega⟩
  have ey := (Int.ediv_emod_unique (a := (T.b.H : Int) - 1 - T.b.H * k) (r := T.b.H - 1) (q := -(k : Int)) hH).2 ⟨by rw [Int.mul_neg]; omega, by omega, by omega⟩
  simp only [whole, ex.1, ex.2, ey.1, ey.2]
  rw [ev_block _ _ _ _ _ _ (by omega), show (- -(k : Int)).toNat = k by omega, show T.G * k + T.d - T.G * k = T.d by omega]
  have q := v.block_sound _ (v.checked_rows.2 c hc k (T.s * k - i))
  have q1 := bottom_bit hb _ _ T.px 0 (by omega) hpx (seam_masks _ _ _ (q.1 T.d)).2.2.2
  simp only [Shape.cell, nat_succ, natH']
  rw [q1]
  have q2 := q.2.2.2.2
  simp only [Tower.seams, Nat.zero_mul, Nat.zero_add]
  rw [q2]
  have q3 := v.bits a k (T.s * k - i)
  rw [show T.s * (k : Int) - (T.s * k - i) = i by omega] at q3
  rw [← q3]; simp only [Row.shift, Int.add_zero]; rfl

/-- A finite certificate fixes the column pictures and the readout for all time. -/
theorem runs : RunsRowWith (rowStep f) r T.b.W T.b.H T.G T.d T.s T.px T.v := by
  obtain ⟨pW, pH⟩ := T.b.ok_pos v.shape
  obtain ⟨_, hG, hpx, _, _⟩ := v.parameters
  have hH : (0 : Int) < T.b.H := by omega
  refine ⟨pW, pH, hG, hpx, false, T.picture, ?_, ?_, v.decode⟩
  · intro x y hy
    have h : y / (T.b.H : Int) ≤ 0 := by have := Int.ediv_lt_of_lt_mul hH (show y < 1 * (T.b.H : Int) by omega); omega
    have e1 : (y - T.b.H) / (T.b.H : Int) = y / T.b.H - 1 := by
      have := Int.add_mul_ediv_left y (-1) (Int.ne_of_gt hH); rw [show y - (T.b.H : Int) = y + T.b.H * -1 by omega, this]; rfl
    have e2 : (y - T.b.H) % (T.b.H : Int) = y % T.b.H := by rw [show y - (T.b.H : Int) = y + T.b.H * -1 by omega, Int.add_mul_emod_self_left]
    simp only [Tower.picture, e1, e2, h, show y / (T.b.H : Int) - 1 ≤ 0 by omega, ite_eq_left, and_self]
  · intro u x y hy
    have h : 2 ≤ y / (T.b.H : Int) := Int.le_ediv_of_mul_le hH (by omega)
    simp only [Tower.picture, show ¬ y / (T.b.H : Int) ≤ 0 by omega, show ¬ y / (T.b.H : Int) = 1 by omega, ite_eq_right, not_false_iff]

end Tower.Valid

/-- **The checker for Theorem D.** -/
theorem runs110_of_tower (r : Rule) (T : Tower) (r0 : r.born 0 = false) (hb : T.b.ok = true) (hn : T.near = true)
    (h1 : (rowsOver T.first T.K).all (T.capOk r) = true) (h2 : (rowsOver T.first T.K).all (T.blockOk r) = true) (h3 : (rowsOver T.later T.K).all (T.blockOk r) = true) :
    RunsRule110With r T.b.W T.b.H T.G T.d T.s T.px T.v :=
  Tower.Valid.runs (f := local110) ⟨r0, hb, hn, h1, h2, h3⟩

#print axioms runs110_of_tower
end CA
