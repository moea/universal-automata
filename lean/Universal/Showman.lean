/-
Halting, and an encoding under which no finite set of patterns detects it.

Part 1. A Turing machine M on a one-way infinite tape runs on a track: a row
whose cells are a wall, a halting symbol, or a tape symbol with or without a
head. A state of the source automaton is a pair of track cells, and
  turn (A, B) = (B, one step of A),   both = turn ∘ turn,
so that both runs the two tracks independently.

Part 2. The start for an input x and a size n has the run of M on x on the
first track, to the right of a wall at site 0. On the second track, to the
left of site 0, it has a gallery of n rooms. Room q lies between two walls
and contains a start of M on word number q with q further free cells. In the
list of words every word recurs for ever.

Part 3. Under turn the two tracks change places at every step. What a narrow
window shows of the run on x is therefore also shown, with the tracks in the
same order, by a room of every sufficiently large gallery. So for each finite
set of windows the answer to "is one of them ever shown?" is the same for all
inputs and all large n.

Universal.ShowmanPatterns takes this to planar automata: one state of the
source occurs exactly if M halts on x, but under a suitable encoding each
finite set of patterns of the host occurs for all inputs and all large n, or
for no input and no large n.
-/
import Universal.Obstruction
import Universal.Blocks
namespace CA.Showman
open CA.Transfer

/-! ### Part 1. Machines, tracks and the two source automata -/

/-- A deterministic Turing machine on a one-way infinite tape. The table gives
the symbol to write, the direction (true is right) and the next state. The
machine halts when the table has no entry. -/
structure Machine (Γ Q : Type) where
  blank : Γ
  start : Q
  table : Q → Γ → Option (Γ × Bool × Q)

variable {Γ Q : Type}

def write (u : Nat → Γ) (p : Nat) (a : Γ) : Nat → Γ := fun i => if i = p then a else u i

/-- The machine halts from state q with the head on cell p of the tape u. No
clause applies to a left move from cell 0: such a run does not halt. -/
inductive Machine.HaltsFrom (M : Machine Γ Q) : Q → Nat → (Nat → Γ) → Prop
  | stop {q p u} (e : M.table q (u p) = none) : M.HaltsFrom q p u
  | right {q p u a r} (e : M.table q (u p) = some (a, true, r))
      (next : M.HaltsFrom r (p+1) (write u p a)) : M.HaltsFrom q p u
  | left {q p u a r} (e : M.table q (u (p+1)) = some (a, false, r))
      (next : M.HaltsFrom r p (write u (p+1) a)) : M.HaltsFrom q (p+1) u

/-- The tape with the word x on its first cells and blanks elsewhere. -/
def Machine.tape (M : Machine Γ Q) (x : List Γ) : Nat → Γ := fun i => x[i]?.getD M.blank

/-- The machine halts on the input x, started on the first cell. -/
def Machine.Halts (M : Machine Γ Q) (x : List Γ) : Prop := M.HaltsFrom M.start 0 (M.tape x)

/-- A cell of a track: a wall, the halting symbol, or a tape symbol with or without a head. -/
inductive Cell (Γ Q : Type)
  | wall
  | halted
  | tape (a : Γ) (q : Option Q)

abbrev Track (Γ Q : Type) := Int → Cell Γ Q

/-- The blank cell: the blank symbol without a head. -/
def Machine.empty (M : Machine Γ Q) : Cell Γ Q := .tape M.blank none

/-- The state that a cell sends to its right (d = true) or left neighbour. -/
def Machine.sends (M : Machine Γ Q) (d : Bool) : Cell Γ Q → Option Q
  | .tape a (some q) =>
    match M.table q a with
    | some (_, d', r) => if d' = d then some r else none
    | none => none
  | _ => none

/-- The state that arrives in a cell with the neighbours l and r. -/
def Machine.arrives (M : Machine Γ Q) (l r : Cell Γ Q) : Option Q :=
  match M.sends true l with
  | some q => some q
  | none => M.sends false r

/-- The local rule of a track. Walls and halting symbols stay, and a head that
would enter one of them disappears. A head without an entry in the table turns
its cell into the halting symbol. -/
def Machine.next (M : Machine Γ Q) (l o r : Cell Γ Q) : Cell Γ Q :=
  match o with
  | .wall => .wall
  | .halted => .halted
  | .tape a none => .tape a (M.arrives l r)
  | .tape a (some q) =>
    match M.table q a with
    | none => .halted
    | some (b, _, _) => .tape b (M.arrives l r)

/-- One step of a track: one step of M at every head. -/
def Machine.st (M : Machine Γ Q) (a : Track Γ Q) : Track Γ Q :=
  fun x => M.next (a (x-1)) (a x) (a (x+1))

/-- The states of the source: a cell of each of two tracks. -/
abbrev Pair (Γ Q : Type) := Cell Γ Q × Cell Γ Q

/-- The two tracks change places, and the first makes a step. -/
def Machine.turn (M : Machine Γ Q) (l o r : Pair Γ Q) : Pair Γ Q := (o.2, M.next l.1 o.1 r.1)

/-- Both tracks make a step. -/
def Machine.both (M : Machine Γ Q) (l o r : Pair Γ Q) : Pair Γ Q :=
  (M.next l.1 o.1 r.1, M.next l.2 o.2 r.2)

variable {S : Type}

/-- The one-dimensional automaton of a rule for the left, own and right letter. -/
def near (u : S → S → S → S) : Line S :=
  ⟨[-1,0,1], fun v => u (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) (v ⟨2, by decide⟩)⟩

/-- The planar automaton that applies the same rule on every line of the plane. -/
def lines (u : S → S → S → S) : Automaton S :=
  ⟨[(-1,0),(0,0),(1,0)], fun v => u (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) (v ⟨2, by decide⟩)⟩

theorem near_step (u : S → S → S → S) (a : Int → S) (x : Int) :
    (near u).step a x = u (a (x-1)) (a x) (a (x+1)) := by
  show u (a (x + -1)) (a (x + 0)) (a (x + 1)) = _
  simp only [Int.add_zero, Int.sub_eq_add_neg]

theorem lines_step (u : S → S → S → S) (c : Config S) (x y : Int) :
    (lines u).step c x y = u (c (x-1) y) (c x y) (c (x+1) y) := by
  show u (c (x + -1) (y + 0)) (c (x + 0) (y + 0)) (c (x + 1) (y + 0)) = _
  simp only [Int.add_zero, Int.sub_eq_add_neg]

/-- **both = turn ∘ turn** on every line of the plane, for every configuration. -/
theorem two_turns (M : Machine Γ Q) (c : Config (Pair Γ Q)) :
    (lines M.turn).step ((lines M.turn).step c) = (lines M.both).step c := by
  funext x y
  simp only [lines_step, Machine.turn, Machine.both]

/-- The row with the two given tracks. -/
def pair (a b : Track Γ Q) : Int → Pair Γ Q := fun x => (a x, b x)

theorem turn_pair (M : Machine Γ Q) (a b : Track Γ Q) :
    (near M.turn).step (pair a b) = pair b (M.st a) := by
  funext x
  rw [near_step]
  rfl

theorem both_pair (M : Machine Γ Q) (a b : Track Γ Q) :
    (near M.both).step (pair a b) = pair (M.st a) (M.st b) := by
  funext x
  rw [near_step]
  rfl

theorem both_orbit (M : Machine Γ Q) (i : Nat) (a b : Track Γ Q) :
    iter (near M.both).step i (pair a b) = pair (iter M.st i a) (iter M.st i b) := by
  induction i generalizing a b with
  | zero => rfl
  | succ i ih =>
    show iter (near M.both).step i ((near M.both).step (pair a b)) = _
    rw [both_pair, ih]
    rfl

/-- After an even number of turns both tracks are in their places. -/
theorem turn_even (M : Machine Γ Q) (i : Nat) (a b : Track Γ Q) :
    iter (near M.turn).step (2*i) (pair a b) = pair (iter M.st i a) (iter M.st i b) := by
  induction i generalizing a b with
  | zero => rfl
  | succ i ih =>
    show iter (near M.turn).step (2*i)
      ((near M.turn).step ((near M.turn).step (pair a b))) = _
    rw [turn_pair, turn_pair, ih]
    rfl

/-- After an odd number of turns they are exchanged, and the run that began on
the first track is one step ahead. -/
theorem turn_odd (M : Machine Γ Q) (i : Nat) (a b : Track Γ Q) :
    iter (near M.turn).step (2*i+1) (pair a b) = pair (iter M.st i b) (iter M.st (i+1) a) := by
  show iter (near M.turn).step (2*i) ((near M.turn).step (pair a b)) = _
  rw [turn_pair, turn_even]
  rfl

/-! Three facts about tracks. -/

theorem next_wall (M : Machine Γ Q) (l r : Cell Γ Q) : M.next l .wall r = .wall := rfl

theorem next_empty (M : Machine Γ Q) {l r : Cell Γ Q} (hl : l = .wall ∨ l = M.empty)
    (hr : r = .wall ∨ r = M.empty) : M.next l M.empty r = M.empty := by
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;> rfl

/-- Walls stay, and so do blank cells that only see walls and blank cells. -/
theorem still (M : Machine Γ Q) (Z : Int → Prop) (a : Track Γ Q)
    (h : ∀ x, Z x → a x = .wall ∨ (a x = M.empty ∧ Z (x-1) ∧ Z (x+1))) (i : Nat) :
    ∀ x, Z x → iter M.st i a x = a x := by
  have plain (x : Int) (hx : Z x) : a x = .wall ∨ a x = M.empty := (h x hx).imp id And.left
  induction i with
  | zero => intro x _; rfl
  | succ i ih =>
    intro x hx
    rw [iter_add _ i 1]
    show M.next (iter M.st i a (x-1)) (iter M.st i a x) (iter M.st i a (x+1)) = a x
    rcases h x hx with e | ⟨e, l, r⟩
    · rw [ih x hx, e, next_wall]
    · rw [ih x hx, ih _ l, ih _ r, e, next_empty M (plain _ l) (plain _ r)]

/-- What happens between two walls does not depend on the rest of the track. -/
theorem between (M : Machine Γ Q) {lo hi v : Int} (i : Nat) {a b : Track Γ Q}
    (left : a lo = .wall) (right : a hi = .wall)
    (same : ∀ z, lo ≤ z → z ≤ hi → a z = b (z+v)) :
    ∀ z, lo ≤ z → z ≤ hi → iter M.st i a z = iter M.st i b (z+v) := by
  induction i generalizing a b with
  | zero => exact same
  | succ i ih =>
    apply ih (a := M.st a) (b := M.st b)
    · show M.next _ (a lo) _ = _
      rw [left, next_wall]
    · show M.next _ (a hi) _ = _
      rw [right, next_wall]
    · intro z h1 h2
      show M.next (a (z-1)) (a z) (a (z+1)) = M.next (b (z+v-1)) (b (z+v)) (b (z+v+1))
      rw [← same z h1 h2]
      by_cases e : z = lo
      · rw [e, left]; rfl
      · by_cases e' : z = hi
        · rw [e', right]; rfl
        · rw [same (z-1) (by omega) (by omega), same (z+1) (by omega) (by omega),
            show z - 1 + v = z + v - 1 by omega, show z + 1 + v = z + v + 1 by omega]

/-- Information moves by one site per step. -/
theorem cone (M : Machine Γ Q) {a b : Track Γ Q} {m : Int} (same : ∀ x, x ≤ m → a x = b x)
    (i : Nat) : ∀ x, x + i ≤ m → iter M.st i a x = iter M.st i b x := by
  induction i with
  | zero => intro x h; exact same x (by omega)
  | succ i ih =>
    intro x h
    rw [iter_add _ i 1, iter_add _ i 1]
    show M.next _ _ _ = M.next _ _ _
    rw [ih (x-1) (by omega), ih x (by omega), ih (x+1) (by omega)]

/-! A single head on a track, to the right of a wall at site 0, runs M. -/

/-- The head of a track at cell i of the tape. -/
def headAt (o : Option (Q × Nat)) (i : Nat) : Option Q :=
  match o with
  | none => none
  | some (q, p) => if i = p then some q else none

/-- The track of a tape u with a wall at site 0. Cell i of the tape is at site
i + 1. The head, if there is one, has the given state and is on the given cell. -/
def Machine.track (M : Machine Γ Q) (o : Option (Q × Nat)) (u : Nat → Γ) : Track Γ Q := fun x =>
  if x < 0 then M.empty else if x = 0 then .wall else .tape (u (x-1).toNat) (headAt o (x-1).toNat)

theorem track_west (M : Machine Γ Q) (o : Option (Q × Nat)) (u : Nat → Γ) {x : Int} (h : x < 0) :
    M.track o u x = M.empty := by
  simp only [Machine.track, h, ↓reduceIte]

theorem track_cell (M : Machine Γ Q) (o : Option (Q × Nat)) (u : Nat → Γ) (i : Nat) :
    M.track o u (i+1) = .tape (u i) (headAt o i) := by
  have h0 : ¬((i:Int) + 1 < 0) := by omega
  have h1 : ¬((i:Int) + 1 = 0) := by omega
  simp only [Machine.track, h0, h1, ↓reduceIte, Int.add_sub_cancel, Int.toNat_natCast]

/-- The sites up to the wall never change. -/
theorem track_still (M : Machine Γ Q) (o : Option (Q × Nat)) (u : Nat → Γ) (i : Nat) {x : Int}
    (h : x ≤ 0) : iter M.st i (M.track o u) x = M.track o u x := by
  apply still M (· ≤ 0) _ _ i x h
  intro x hx
  by_cases e : x = 0
  · left; rw [e]; rfl
  · right; exact ⟨track_west M o u (by omega), by omega, by omega⟩

/-- One step of a track with at most one head is the track of the new tape and
head, if the cells of the tape say so. -/
theorem step_track (M : Machine Γ Q) (o o' : Option (Q × Nat)) (u u' : Nat → Γ)
    (first : M.next .wall (.tape (u 0) (headAt o 0)) (.tape (u 1) (headAt o 1))
      = .tape (u' 0) (headAt o' 0))
    (rest : ∀ i, M.next (.tape (u i) (headAt o i)) (.tape (u (i+1)) (headAt o (i+1)))
      (.tape (u (i+2)) (headAt o (i+2))) = .tape (u' (i+1)) (headAt o' (i+1))) :
    M.st (M.track o u) = M.track o' u' := by
  funext x
  by_cases h : x ≤ 0
  · have := track_still M o u 1 h
    rw [show M.st (M.track o u) x = M.track o u x from this]
    by_cases e : x = 0
    · rw [e]; rfl
    · rw [track_west M _ _ (by omega), track_west M _ _ (by omega)]
  · show M.next (M.track o u (x-1)) (M.track o u x) (M.track o u (x+1)) = _
    by_cases e : x = 1
    · subst e
      exact first
    · obtain ⟨i, rfl⟩ : ∃ i : Nat, x = ((i+1 : Nat):Int) + 1 := ⟨(x-2).toNat, by omega⟩
      rw [show ((i+1 : Nat):Int) + 1 - 1 = (i:Int) + 1 by omega,
        show ((i+1 : Nat):Int) + 1 + 1 = ((i+2 : Nat):Int) + 1 by omega,
        track_cell, track_cell, track_cell, track_cell]
      exact rest i

/-- A track without a head is at rest. -/
theorem step_none (M : Machine Γ Q) (u : Nat → Γ) : M.st (M.track none u) = M.track none u :=
  step_track M none none u u rfl fun _ => rfl

theorem step_right (M : Machine Γ Q) {q r : Q} {p : Nat} {u : Nat → Γ} {a : Γ}
    (e : M.table q (u p) = some (a, true, r)) :
    M.st (M.track (some (q, p)) u) = M.track (some (r, p+1)) (write u p a) := by
  apply step_track
  · by_cases h : 0 = p
    · subst h; simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, e]
    · by_cases h1 : 1 = p
      · subst h1; simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, e]
      · simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, h, h1]
  · intro i
    by_cases h0 : i = p
    · subst h0; simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, e]
    · by_cases h1 : i + 1 = p
      · subst h1; simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, e]
      · by_cases h2 : i + 2 = p
        · subst h2; simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, e]
        · simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, h0, h1, h2]

/-- A left move from cell 0 takes the head off the track. -/
theorem step_off (M : Machine Γ Q) {q r : Q} {u : Nat → Γ} {a : Γ}
    (e : M.table q (u 0) = some (a, false, r)) :
    M.st (M.track (some (q, 0)) u) = M.track none (write u 0 a) := by
  apply step_track
  · simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, e]
  · intro i
    by_cases h0 : i = 0
    · subst h0; simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, e]
    · simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, h0]

theorem step_left (M : Machine Γ Q) {q r : Q} {p : Nat} {u : Nat → Γ} {a : Γ}
    (e : M.table q (u (p+1)) = some (a, false, r)) :
    M.st (M.track (some (q, p+1)) u) = M.track (some (r, p)) (write u (p+1) a) := by
  apply step_track
  · by_cases h : 0 = p
    · subst h; simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, e]
    · have h' : ¬p = 0 := fun k => h k.symm
      simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, h, h']
  · intro i
    by_cases h0 : i = p + 1
    · subst h0
      have k : ¬p + 1 + 1 = p := by omega
      simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, e, k]
    · by_cases h1 : i = p
      · subst h1; simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, e]
      · by_cases h2 : i + 1 = p
        · subst h2
          have k : ¬i = i + 1 + 1 := by omega
          simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, e, k]
        · simp [Machine.next, Machine.arrives, Machine.sends, headAt, write, h0, h1, h2]

theorem step_halt (M : Machine Γ Q) {q : Q} {p : Nat} {u : Nat → Γ} (e : M.table q (u p) = none) :
    M.st (M.track (some (q, p)) u) (p+1) = .halted := by
  show M.next _ (M.track (some (q, p)) u (p+1)) _ = _
  rw [track_cell]
  simp [Machine.next, headAt, e]

/-- If M halts, the halting symbol appears, to the right of the wall. -/
theorem halted_of_halts (M : Machine Γ Q) {q : Q} {p : Nat} {u : Nat → Γ} (h : M.HaltsFrom q p u) :
    ∃ (i : Nat) (z : Int), 0 < z ∧ iter M.st i (M.track (some (q, p)) u) z = .halted := by
  induction h with
  | @stop q p u e => exact ⟨1, p+1, by omega, step_halt M e⟩
  | @right q p u a r e _ ih =>
    obtain ⟨i, z, hz, h⟩ := ih
    refine ⟨i+1, z, hz, ?_⟩
    show iter M.st i (M.st (M.track (some (q, p)) u)) z = _
    rw [step_right M e]
    exact h
  | @left q p u a r e _ ih =>
    obtain ⟨i, z, hz, h⟩ := ih
    refine ⟨i+1, z, hz, ?_⟩
    show iter M.st i (M.st (M.track (some (q, p+1)) u)) z = _
    rw [step_left M e]
    exact h

theorem track_not_halted (M : Machine Γ Q) (o : Option (Q × Nat)) (u : Nat → Γ) (x : Int) :
    M.track o u x ≠ .halted := by
  unfold Machine.track Machine.empty
  split
  · intro h; cases h
  · split <;> intro h <;> cases h

theorem rest_none (M : Machine Γ Q) (u : Nat → Γ) (i : Nat) :
    iter M.st i (M.track none u) = M.track none u := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show iter M.st i (M.st (M.track none u)) = _
    rw [step_none, ih]

/-- The halting symbol appears only if M halts. -/
theorem halts_of_halted (M : Machine Γ Q) (i : Nat) :
    ∀ {q : Q} {p : Nat} {u : Nat → Γ} {z : Int},
      iter M.st i (M.track (some (q, p)) u) z = .halted → M.HaltsFrom q p u := by
  induction i with
  | zero => intro q p u z h; exact (track_not_halted M _ _ _ h).elim
  | succ i ih =>
    intro q p u z h
    change iter M.st i (M.st (M.track (some (q, p)) u)) z = _ at h
    cases e : M.table q (u p) with
    | none => exact .stop e
    | some t =>
      obtain ⟨a, d, r⟩ := t
      cases d with
      | true =>
        rw [step_right M e] at h
        exact .right e (ih h)
      | false =>
        cases p with
        | succ p =>
          rw [step_left M e] at h
          exact .left e (ih h)
        | zero =>
          rw [step_off M e, rest_none] at h
          exact (track_not_halted M _ _ _ h).elim

/-! ### Part 2. The starts -/

/-- The track of the input x: a wall at site 0, x from site 1 on with the head
on its first cell, and blanks elsewhere. -/
def Machine.own (M : Machine Γ Q) (x : List Γ) : Track Γ Q := M.track (some (M.start, 0)) (M.tape x)

/-- A list of words in which word q has at most q letters and every word recurs for ever. -/
structure Lists (word : Nat → List Γ) : Prop where
  short : ∀ q, (word q).length ≤ q
  recurs : ∀ (x : List Γ) (m : Nat), ∃ q, m ≤ q ∧ word q = x

/-- The digits of q in base m + 1, lowest first, as letters, up to the first
digit m or the end of the number. The first argument bounds their number. -/
def digits (c : Coded Γ) : Nat → Nat → List Γ
  | 0, _ => []
  | f+1, q =>
    if h : 0 < q ∧ q % (c.m+1) < c.m then c.dec ⟨q % (c.m+1), h.2⟩ :: digits c f (q / (c.m+1))
    else []

/-- **The list of words** that is used below. Word q is read off the digits of q
in base m + 1, where m is the number of letters. -/
def listed (c : Coded Γ) (q : Nat) : List Γ := digits c q q

/-- The number with the digits of x, then the digit m, then those of r. -/
def number (c : Coded Γ) (r : Nat) : List Γ → Nat
  | [] => c.m + (c.m+1) * r
  | a :: x => (c.enc a).val + (c.m+1) * number c r x

theorem digits_short (c : Coded Γ) : ∀ f q, (digits c f q).length ≤ f
  | 0, _ => Nat.le_refl 0
  | f+1, q => by
    unfold digits
    split
    · exact Nat.succ_le_succ (digits_short c f _)
    · exact Nat.zero_le _

theorem number_large (c : Coded Γ) (pos : 0 < c.m) (r : Nat) :
    ∀ x : List Γ, r < number c r x ∧ x.length < number c r x
  | [] => by
    have := Nat.mul_le_mul_right r (show 1 ≤ c.m+1 by omega)
    simp only [number, List.length_nil]
    omega
  | a :: x => by
    have ih := number_large c pos r x
    have := Nat.mul_le_mul_right (number c r x) (show 2 ≤ c.m+1 by omega)
    simp only [number, List.length_cons]
    omega

theorem digits_number (c : Coded Γ) (pos : 0 < c.m) (r : Nat) :
    ∀ (x : List Γ) (f : Nat), x.length < f → digits c f (number c r x) = x
  | [], f+1, _ => by
    have : ¬(0 < number c r [] ∧ number c r [] % (c.m+1) < c.m) := by
      simp only [number, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_self c.m)]
      omega
    unfold digits
    rw [dite_eq_right this]
  | a :: x, f+1, h => by
    have lt := (c.enc a).isLt
    have large := number_large c pos r (a :: x)
    have e1 : number c r (a :: x) % (c.m+1) = (c.enc a).val := by
      simp only [number, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have e2 : number c r (a :: x) / (c.m+1) = number c r x := by
      simp only [number]
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    unfold digits
    have d : (⟨number c r (a :: x) % (c.m+1), by rw [e1]; exact lt⟩ : Fin c.m) = c.enc a :=
      Fin.ext e1
    rw [dite_eq_left ⟨by omega, by rw [e1]; exact lt⟩, e2,
      digits_number c pos r x f (by simpa using h), d, c.dec_enc]
  | _, 0, h => by omega

/-- Word q of this list has at most q letters, and every word recurs for ever. -/
theorem listed_lists (c : Coded Γ) (a : Γ) : Lists (listed c) := by
  have pos : 0 < c.m := Nat.lt_of_le_of_lt (Nat.zero_le _) (c.enc a).isLt
  refine ⟨fun q => digits_short c q q, fun x m => ⟨number c m x, ?_, ?_⟩⟩
  · exact Nat.le_of_lt (number_large c pos m x).1
  · exact digits_number c pos m x _ (number_large c pos m x).2

/-- The site of the second wall of room q. Between the walls there are word q
and q + 1 blank cells. -/
def edge (word : Nat → List Γ) (q : Nat) : Int := (word q).length + q + 2

/-- Room q: the track of word q with a second wall, and blanks beyond. -/
def Machine.room (M : Machine Γ Q) (word : Nat → List Γ) (q : Nat) : Track Γ Q := fun z =>
  if z < edge word q then M.own (word q) z else if z = edge word q then .wall else M.empty

/-- The distance of the first walls of neighbouring rooms in a gallery of n rooms. -/
def pitch (n : Nat) : Int := 3*n + 3

/-- The site of the first wall of room q. -/
def door (n q : Nat) : Int := -((q+1) * pitch n)

/-- The gallery of the rooms 0, …, n-1. The sites 0, …, 3n+2 of room q are
the sites from -(q+1)(3n+3) on. All other sites are blank. -/
def Machine.gallery (M : Machine Γ Q) (word : Nat → List Γ) (n : Nat) : Track Γ Q := fun x =>
  if 0 ≤ x ∨ x < -(n * pitch n) then M.empty
  else M.room word (-(x / pitch n) - 1).toNat (x % pitch n)

/-- The start of the source for the input x and the size n. Only finitely many
sites are not blank on both tracks. -/
def Machine.opening (M : Machine Γ Q) (word : Nat → List Γ) (n : Nat) (x : List Γ) :
    Int → Pair Γ Q := pair (M.own x) (M.gallery word n)

/-- Room q alone, on the second track. It serves only for comparison. -/
def Machine.solo (M : Machine Γ Q) (word : Nat → List Γ) (q : Nat) : Int → Pair Γ Q :=
  pair (fun _ => M.empty) (M.room word q)

theorem pitch_pos (n : Nat) : 0 < pitch n := by unfold pitch; omega

theorem door_step (n q : Nat) : door n (q+1) + pitch n = door n q := by
  unfold door
  rw [show ((q+1 : Nat):Int) + 1 = ((q:Int) + 1) + 1 by omega, Int.add_mul ((q:Int)+1) 1 (pitch n),
    Int.one_mul]
  omega

theorem door_zero (n : Nat) : door n 0 = -pitch n := by
  simp [door]

/-- Different rooms are at least one pitch apart. -/
theorem door_apart (n : Nat) {q r : Nat} (h : q < r) : door n r + pitch n ≤ door n q := by
  induction r with
  | zero => omega
  | succ r ih =>
    have := door_step n r
    have := pitch_pos n
    by_cases e : q = r
    · subst e; omega
    · have := ih (by omega); omega

theorem door_neg (n q : Nat) : door n q + pitch n ≤ 0 := by
  have := door_zero n
  by_cases e : q = 0
  · subst e; omega
  · have := door_apart n (show 0 < q by omega)
    have := pitch_pos n
    omega

section rooms
variable (M : Machine Γ Q) {word : Nat → List Γ}

theorem edge_bound (short : ∀ q, (word q).length ≤ q) {n q : Nat} (h : q < n) :
    edge word q ≤ 2*n := by
  have := short q
  unfold edge
  omega

theorem edge_pos (q : Nat) : 0 < edge word q := by unfold edge; omega

theorem room_zero (q : Nat) : M.room word q 0 = .wall := by
  simp only [Machine.room, edge_pos, ↓reduceIte]
  rfl

theorem room_edge (q : Nat) : M.room word q (edge word q) = .wall := by
  simp only [Machine.room, Int.lt_irrefl, ↓reduceIte]

theorem room_out (q : Nat) {z : Int} (h : z < 0 ∨ edge word q < z) : M.room word q z = M.empty := by
  have := edge_pos (word := word) q
  unfold Machine.room
  rcases h with h | h
  · rw [ite_eq_left (by omega)]; exact track_west M _ _ h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A room stays blank outside its walls. -/
theorem room_still (q i : Nat) {z : Int} (h : z < 0 ∨ edge word q < z) :
    iter M.st i (M.room word q) z = M.empty := by
  rw [still M (fun z => z ≤ 0 ∨ edge word q ≤ z) _ _ i z (by omega), room_out M q h]
  intro z hz
  by_cases h0 : z = 0
  · left; rw [h0]; exact room_zero M q
  · by_cases h1 : z = edge word q
    · left; rw [h1]; exact room_edge M q
    · right; exact ⟨room_out M q (by omega), by omega, by omega⟩

/-- The gallery at the sites of room q. -/
theorem gallery_at {n q : Nat} (h : q < n) {z : Int} (h0 : 0 ≤ z) (h1 : z < pitch n) :
    M.gallery word n (door n q + z) = M.room word q z := by
  have neg := door_neg n q
  have low : -(n * pitch n) ≤ door n q := by
    have e : door n (n-1) = -(n * pitch n) := by
      unfold door
      rw [show ((n-1 : Nat):Int) + 1 = n by omega]
    by_cases k : q = n-1
    · subst k; omega
    · have := door_apart n (show q < n-1 by omega)
      have := pitch_pos n
      omega
  have split := (Int.ediv_emod_unique (a := door n q + z) (r := z) (q := -((q:Int)+1)) (pitch_pos n)).2
    ⟨by unfold door; rw [Int.mul_neg, Int.mul_comm (pitch n)]; omega, h0, h1⟩
  unfold Machine.gallery
  rw [ite_eq_right (by omega), split.1, split.2]
  congr 1
  omega

/-- Every site is a site of a room, as in gallery_at, or blank. -/
theorem gallery_cases (n : Nat) (x : Int) :
    (∃ q z, q < n ∧ 0 ≤ z ∧ z < pitch n ∧ x = door n q + z) ∨
    ((∀ q, q < n → x < door n q ∨ door n q + pitch n ≤ x) ∧ M.gallery word n x = M.empty) := by
  by_cases h : ∃ q z, q < n ∧ 0 ≤ z ∧ z < pitch n ∧ x = door n q + z
  · exact .inl h
  · right
    refine ⟨fun q hq => ?_, ?_⟩
    · apply Classical.byContradiction
      intro k
      exact h ⟨q, x - door n q, hq, by omega, by omega, by omega⟩
    · unfold Machine.gallery
      split
      · rfl
      · next k =>
        exfalso
        have pos := pitch_pos n
        have d := Int.emod_add_mul_ediv x (pitch n)
        have r0 := Int.emod_nonneg x (Int.ne_of_gt pos)
        have r1 := Int.emod_lt_of_pos x pos
        have up : x / pitch n < 0 := Int.ediv_neg_of_neg_of_pos (by omega) pos
        have lo : -(n:Int) ≤ x / pitch n := by
          apply Int.le_ediv_of_mul_le pos
          rw [Int.neg_mul]
          omega
        refine h ⟨(-(x / pitch n) - 1).toNat, x % pitch n, by omega, r0, r1, ?_⟩
        unfold door
        rw [show (((-(x / pitch n) - 1).toNat : Nat):Int) + 1 = -(x / pitch n) by omega,
          Int.neg_mul, Int.neg_neg, Int.mul_comm]
        omega

/-- Outside the rooms the gallery stays blank. -/
theorem gallery_gap (short : ∀ q, (word q).length ≤ q) (n i : Nat) {x : Int}
    (h : ∀ q, q < n → x < door n q ∨ door n q + edge word q < x) :
    iter M.st i (M.gallery word n) x = M.empty := by
  have eb (q : Nat) (hq : q < n) : edge word q < pitch n := by
    have := edge_bound short hq
    unfold pitch; omega
  rw [still M (fun x => ∀ q, q < n → x ≤ door n q ∨ door n q + edge word q ≤ x) _ _ i x
    (fun q hq => by have := h q hq; omega)]
  · rcases gallery_cases M (word := word) n x with ⟨q, z, hq, h0, h1, rfl⟩ | ⟨_, e⟩
    · rw [gallery_at M hq h0 h1]
      apply room_out
      have := h q hq
      omega
    · exact e
  · intro x hx
    rcases gallery_cases M (word := word) n x with ⟨q, z, hq, h0, h1, rfl⟩ | ⟨out, e⟩
    · rw [gallery_at M hq h0 h1]
      by_cases z0 : z = 0
      · left; rw [z0]; exact room_zero M q
      · by_cases z1 : z = edge word q
        · left; rw [z1]; exact room_edge M q
        · right
          have far := hx q hq
          refine ⟨room_out M q (by omega), ?_, ?_⟩ <;>
          · intro r hr
            have := eb r hr
            rcases Nat.lt_trichotomy q r with k | k | k
            · have := door_apart n k; omega
            · subst k; omega
            · have := door_apart n k; omega
    · right
      refine ⟨e, ?_, ?_⟩ <;>
      · intro r hr
        have := eb r hr
        have := out r hr
        omega

/-- **The rooms do not interact.** Near room q the gallery shows, at all
times, what the room shows on its own. -/
theorem gallery_room (short : ∀ q, (word q).length ≤ q) {n q : Nat} (h : q < n) (i : Nat) {z : Int}
    (h0 : -(n:Int) ≤ z) (h1 : z < pitch n) :
    iter M.st i (M.gallery word n) (door n q + z) = iter M.st i (M.room word q) z := by
  have eb := edge_bound short h
  have pn : pitch n = 3*n + 3 := rfl
  by_cases k : 0 ≤ z ∧ z ≤ edge word q
  · rw [between M (a := M.room word q) (b := M.gallery word n) (v := door n q) i
      (room_zero M q) (room_edge M q) _ z k.1 k.2, Int.add_comm]
    intro z h0 h1
    rw [Int.add_comm, gallery_at M h h0 (by omega)]
  · rw [room_still M q i (by omega), gallery_gap M short n i]
    intro r hr
    have := edge_bound short hr
    rcases Nat.lt_trichotomy q r with k | k | k
    · have := door_apart n k; omega
    · subst k; omega
    · have := door_apart n k; omega

/-- To the right of site -n the gallery is blank. -/
theorem gallery_right (short : ∀ q, (word q).length ≤ q) (n i : Nat) {x : Int} (h : -(n:Int) ≤ x) :
    iter M.st i (M.gallery word n) x = M.empty := by
  apply gallery_gap M short
  intro q hq
  have := edge_bound short hq
  have := door_neg n q
  have pn : pitch n = 3*n + 3 := rfl
  omega

/-- Up to its second wall, a room with the word x shows the run of M on x for
as long as the wall is out of reach. -/
theorem own_room {x : List Γ} {q : Nat} (e : word q = x) (i : Nat) {z : Int}
    (h : z + i < edge word q) : iter M.st i (M.own x) z = iter M.st i (M.room word q) z := by
  apply cone M (m := edge word q - 1) _ i z (by omega)
  intro z hz
  unfold Machine.room
  rw [ite_eq_left (by omega), e]

theorem empty_still (i : Nat) (z : Int) : iter M.st i (fun _ => M.empty) z = M.empty :=
  still M (fun _ => True) _ (fun _ _ => .inr ⟨rfl, trivial, trivial⟩) i z trivial

/-- West of its wall the track of the input stays blank. -/
theorem own_west (x : List Γ) (i : Nat) {z : Int} (h : z < 0) :
    iter M.st i (M.own x) z = M.empty := by
  rw [Machine.own, track_still M _ _ i (by omega), track_west M _ _ h]

/-- The start is blank outside a finite interval. -/
theorem opening_finite (n : Nat) (x : List Γ) {z : Int}
    (h : z < -(n * pitch n) ∨ (x.length:Int) + 1 < z) :
    M.opening word n x z = (M.empty, M.empty) := by
  have pos := Int.mul_nonneg (show (0:Int) ≤ n by omega) (Int.le_of_lt (pitch_pos n))
  have g : M.gallery word n z = M.empty := by
    unfold Machine.gallery
    rw [ite_eq_left (by omega)]
  have o : M.own x z = M.empty := by
    rcases h with h | h
    · exact track_west M _ _ (by omega)
    · obtain ⟨i, rfl⟩ : ∃ i : Nat, z = (i:Int) + 1 := ⟨(z-1).toNat, by omega⟩
      rw [Machine.own, track_cell]
      have h0 : ¬i = 0 := by omega
      have h1 : x.length ≤ i := by omega
      simp [headAt, h0, Machine.tape, List.getElem?_eq_none h1, Machine.empty]
  show (_, _) = _
  rw [o, g]

/-! ### Part 3. Windows -/

/-- **Everything is shown in a room.** Let n ≥ K. What a window of K sites
shows in any generation of turn from the start of any input is shown by a
window of a single room, in some generation. -/
theorem window_in_room (list : Lists word) {n K : Nat} (hK : K ≤ n) (x : List Γ)
    (j : Nat) (l : Int) :
    ∃ (q j' : Nat) (z : Int), ∀ d : Int, 0 ≤ d → d < K →
      iter (near M.turn).step j (M.opening word n x) (l+d) =
        iter (near M.turn).step j' (M.solo word q) (z+d) := by
  have parity : ∃ i, j = 2*i ∨ j = 2*i+1 := ⟨j/2, by omega⟩
  obtain ⟨i, hi⟩ := parity
  by_cases east : 0 ≤ l + K - 1
  · -- the window meets the region of the input: the gallery is blank there
    obtain ⟨q, hq, e⟩ := list.recurs x (l + K + i + 1).toNat
    have far : ∀ d : Int, d < K → l + d + (i+1 : Nat) < edge word q := by
      intro d hd
      unfold edge
      omega
    rcases hi with rfl | rfl
    · refine ⟨q, 2*i+1, l, fun d h0 h1 => ?_⟩
      have := far d h1
      rw [Machine.opening, Machine.solo, turn_even, turn_odd]
      simp only [pair]
      rw [gallery_right M list.short n i (by omega), empty_still, own_room M e i (by omega)]
    · refine ⟨q, 2*(i+1), l, fun d h0 h1 => ?_⟩
      have := far d h1
      rw [Machine.opening, Machine.solo, turn_odd, turn_even]
      simp only [pair]
      rw [gallery_right M list.short n i (by omega), empty_still, own_room M e (i+1) (by omega)]
  · -- the window lies in the region of the gallery
    have track : ∃ (q : Nat) (z : Int), ∀ (i : Nat) (d : Int), 0 ≤ d → d < K →
        iter M.st i (M.gallery word n) (l+d) = iter M.st i (M.room word q) (z+d) := by
      by_cases meets : ∃ (q : Nat) (d : Int), q < n ∧ 0 ≤ d ∧ d < K ∧
          door n q ≤ l+d ∧ l+d ≤ door n q + edge word q
      · obtain ⟨q, d, hq, d0, d1, lo, hi⟩ := meets
        have := edge_bound list.short hq
        refine ⟨q, l - door n q, fun i d' h0 h1 => ?_⟩
        rw [← gallery_room M list.short hq i (by omega) (by unfold pitch; omega),
          show door n q + (l - door n q + d') = l + d' by omega]
      · refine ⟨0, edge word 0 + 1, fun i d h0 h1 => ?_⟩
        rw [room_still M 0 i (by omega), gallery_gap M list.short n i]
        intro q hq
        apply Classical.byContradiction
        intro k
        exact meets ⟨q, d, hq, h0, h1, by omega, by omega⟩
    obtain ⟨q, z, same⟩ := track
    refine ⟨q, j, z, fun d h0 h1 => ?_⟩
    have west (i : Nat) : iter M.st i (M.own x) (l+d) = M.empty := own_west M x i (by omega)
    rcases hi with rfl | rfl
    · rw [Machine.opening, Machine.solo, turn_even, turn_even]
      simp only [pair]
      rw [west, empty_still, same i d h0 h1]
    · rw [Machine.opening, Machine.solo, turn_odd, turn_odd]
      simp only [pair]
      rw [west, empty_still, same i d h0 h1]

/-- **Every room is shown from every start.** What a window shows in a
generation of a single room is shown in the same generation from the start of
every input in every sufficiently large size. -/
theorem room_in_opening (list : Lists word) (q j K : Nat) (z : Int) :
    ∃ N : Nat, ∀ n, N ≤ n → ∀ x : List Γ, ∃ l : Int, ∀ d : Int, 0 ≤ d → d < K →
      iter (near M.turn).step j (M.solo word q) (z+d) =
        iter (near M.turn).step j (M.opening word n x) (l+d) := by
  refine ⟨q + 1 + z.natAbs + K, fun n hn x => ⟨door n q + z, fun d h0 h1 => ?_⟩⟩
  have pn : pitch n = 3*n + 3 := rfl
  have neg := door_neg n q
  have same (i : Nat) : iter M.st i (M.room word q) (z+d)
      = iter M.st i (M.gallery word n) (door n q + z + d) := by
    rw [Int.add_assoc, gallery_room M list.short (by omega) i (by omega) (by omega)]
  have west (i : Nat) : iter M.st i (M.own x) (door n q + z + d) = M.empty :=
    own_west M x i (by omega)
  have parity : ∃ i, j = 2*i ∨ j = 2*i+1 := ⟨j/2, by omega⟩
  obtain ⟨i, rfl | rfl⟩ := parity
  · rw [Machine.opening, Machine.solo, turn_even, turn_even]
    simp only [pair]
    rw [west, empty_still, same]
  · rw [Machine.opening, Machine.solo, turn_odd, turn_odd]
    simp only [pair]
    rw [west, empty_still, same]

/-- **All or nothing for words.** Let W be any set of words of length K over the
states of turn. There is N such that either words of W occur in the orbit under
turn from the starts of all inputs in all sizes n ≥ N, or none occurs from the
start of any input in any size n ≥ N. -/
theorem words_all_or_nothing (list : Lists word) (K : Nat) (W : (Fin K → Pair Γ Q) → Prop) :
    ∃ N : Nat,
      (∀ n, N ≤ n → ∀ x, ∃ (j : Nat) (z : Int),
        W fun d => iter (near M.turn).step j (M.opening word n x) (z + d.val)) ∨
      (∀ n, N ≤ n → ∀ (x : List Γ) (j : Nat) (z : Int),
        ¬W fun d => iter (near M.turn).step j (M.opening word n x) (z + d.val)) := by
  by_cases ever : ∃ n, K ≤ n ∧ ∃ (x : List Γ) (j : Nat) (z : Int),
      W fun d => iter (near M.turn).step j (M.opening word n x) (z + d.val)
  · obtain ⟨n, hn, x, j, l, shown⟩ := ever
    obtain ⟨q, j', z, same⟩ := window_in_room M list hn x j l
    obtain ⟨N, every⟩ := room_in_opening M list q j' K z
    refine ⟨N, .inl fun n' hn' x' => ?_⟩
    obtain ⟨l', same'⟩ := every n' hn' x'
    refine ⟨j', l', ?_⟩
    have e : (fun d : Fin K => iter (near M.turn).step j' (M.opening word n' x') (l' + d.val)) =
        fun d : Fin K => iter (near M.turn).step j (M.opening word n x) (l + d.val) := by
      funext d
      rw [same d.val (by omega) (by omega), same' d.val (by omega) (by omega)]
    rw [e]
    exact shown
  · exact ⟨K, .inr fun n hn x j z shown => ever ⟨n, hn, x, j, z, shown⟩⟩

/-- The state σ that shows a halt: the halting symbol beside a blank. -/
def Machine.sign (M : Machine Γ Q) : Pair Γ Q := (.halted, M.empty)

/-- **One state detects halting in the source**, for every size n: it occurs in
the orbit under both of the start for x exactly if M halts on x. -/
theorem sign_iff (short : ∀ q, (word q).length ≤ q) (n : Nat) (x : List Γ) :
    SourceOccurs (near M.both).step (Present [(0, M.sign)]) (M.opening word n x) ↔ M.Halts x := by
  constructor
  · rintro ⟨i, z, h⟩
    have h := h _ List.mem_cons_self
    rw [Machine.opening, both_orbit] at h
    exact halts_of_halted M i (congrArg Prod.fst h)
  · intro h
    obtain ⟨i, z, pos, h⟩ := halted_of_halts M h
    refine ⟨i, z, fun p hp => ?_⟩
    rw [List.mem_singleton.mp hp, Machine.opening, both_orbit]
    show (iter M.st i (M.own x) (z+0), iter M.st i (M.gallery word n) (z+0)) = _
    rw [Int.add_zero, gallery_right M short n i (by omega)]
    exact congrArg (·, M.empty) h

/-- After one turn the gallery is on the first track, and a halt in one of its
rooms shows the same state. -/
theorem sign_turned (list : Lists word) {y : List Γ} (h : M.Halts y) :
    ∃ N : Nat, ∀ n, N ≤ n → ∀ x : List Γ,
      SourceOccurs (near M.both).step (Present [(0, M.sign)])
        ((near M.turn).step (M.opening word n x)) := by
  obtain ⟨i, z, pos, h⟩ := halted_of_halts M h
  obtain ⟨q, hq, e⟩ := list.recurs y (z + i).toNat
  refine ⟨q + 1 + z.natAbs, fun n hn x => ⟨i, door n q + z, fun p hp => ?_⟩⟩
  have pn : pitch n = 3*n + 3 := rfl
  have neg := door_neg n q
  rw [List.mem_singleton.mp hp, Machine.opening, turn_pair, both_orbit]
  show (iter M.st i (M.gallery word n) (door n q + z + 0),
    iter M.st (i+1) (M.own x) (door n q + z + 0)) = _
  rw [Int.add_zero, gallery_room M list.short (by omega) i (by omega) (by omega),
    ← own_room M e i (by unfold edge; omega), own_west M x (i+1) (by omega)]
  exact congrArg (·, M.empty) h

end rooms

end CA.Showman
