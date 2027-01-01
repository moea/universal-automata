import Universal.Plane

/-! A conveyor automaton, fixed before the target.

Each cell stores one bit of a target symbol. A stream of commands moves east through
every row, one cell per tick, and every cell obeys the command that is passing over it.
A column therefore runs the same program in all its rows, one tick later than the column
to its west. The program is the rule table of the target: for each entry it compares the
five symbols around a target cell with the entry's arguments, bit by bit, and writes the
entry's value where they agree.

This file defines the automaton and proves the part of its behaviour that does not
depend on what the program says: in `3 * W` ticks every column runs the `W - 1` commands
of the stream once and then replaces its bits by the bits the program wrote. -/
namespace CA.Conveyor

/-- The commands of the stream. -/
inductive Cmd where
  | idle
  | mark
  | load
  | cmp (c : Bool) (w e s : Option Bool)
  | inj (b : Bool)
  | latch
  deriving DecidableEq

/-- The stationary part of a cell: a marker for the last bit of a symbol, the current
bit, the bit being written, four shifting copies, a comparison flag and a result. -/
structure Row where
  bot : Bool
  cur : Bool
  nxt : Bool
  D : Bool
  DW : Bool
  DE : Bool
  U : Bool
  m : Bool
  R : Option Bool

structure Cell where
  row : Row
  p : Fin 3
  cmd : Cmd

def agrees : Option Bool → Bool → Bool
  | none, _ => true
  | some b, x => x == b

/-- A row at rest. -/
def canon (bot cur : Bool) : Row := ⟨bot, cur, false, false, false, false, false, false, none⟩

def clear (c : Row) : Row := { c with D := false, DW := false, DE := false, U := false, m := false, R := none }

/-- One command, applied to a row of a running column. The copies `D`, `DW`, `DE` move
down and `U` and the result `R` move up. -/
def rowStep (cmd : Cmd) (c : Row) (wcur ecur : Bool) (n s : Row) : Row :=
  match cmd with
  | .load => { c with D := c.cur, DW := wcur, DE := ecur, U := c.cur, m := true, R := none }
  | .cmp cb wb eb sb =>
    { c with D := n.D, DW := n.DW, DE := n.DE, U := s.U,
             m := c.m && (c.D == cb) && agrees wb c.DW && agrees eb c.DE && agrees sb c.U,
             R := none }
  | .inj b =>
    { c with D := false, DW := false, DE := false, U := false,
             R := if c.bot then (if c.m then some b else none) else s.R }
  | .latch =>
    { clear c with nxt := match c.R with
                          | some b => b
                          | none => c.nxt }
  | .idle => clear c
  | .mark => clear c

/-- The local rule. The phase advances when the mark passes: a column rests, runs the
stream once, waits for one more passage, and then replaces its bits. -/
def rule (c w _e n s : Cell) : Cell :=
  { cmd := w.cmd,
    p := if c.cmd = .mark then (if c.p = 0 then 1 else if c.p = 1 then 2 else 0) else c.p,
    row := if c.p = 1 then rowStep c.cmd c.row w.row.cur _e.row.cur n.row s.row
           else if c.cmd = .mark ∧ c.p = 2 then { c.row with cur := c.row.nxt, nxt := false }
           else c.row }

/-- The conveyor automaton. Its states and rule do not depend on the target. -/
def conv : Automaton Cell := VN rule

theorem rowStep_bot (cmd : Cmd) (c : Row) (a b : Bool) (n s : Row) :
    (rowStep cmd c a b n s).bot = c.bot := by
  cases cmd <;> rfl

theorem rowStep_cur (cmd : Cmd) (c : Row) (a b : Bool) (n s : Row) :
    (rowStep cmd c a b n s).cur = c.cur := by
  cases cmd <;> rfl

section dynamics
variable (prog : Nat → Cmd) (W : Nat) (bot0 : Int → Bool) (cur0 : Int → Int → Bool)

/-- The stream: the mark at position `0`, and step `s` of the program at `W - 1 - s`. -/
def strm (pos : Int) : Cmd := if pos = 0 then .mark else prog ((W : Int) - 1 - pos).toNat

/-- The column at `x` after `s` steps of the program. -/
def exec (x : Int) : Nat → Int → Row
  | 0, y => canon (bot0 y) (cur0 x y)
  | s + 1, y => rowStep (prog s) (exec x s y) (cur0 (x - 1) y) (cur0 (x + 1) y)
      (exec x s (y - 1)) (exec x s (y + 1))

theorem exec_bot (x : Int) (s : Nat) (y : Int) : (exec prog bot0 cur0 x s y).bot = bot0 y := by
  induction s with
  | zero => rfl
  | succ s ih => rw [exec, rowStep_bot, ih]

theorem exec_cur (x : Int) (s : Nat) (y : Int) : (exec prog bot0 cur0 x s y).cur = cur0 x y := by
  induction s with
  | zero => rfl
  | succ s ih => rw [exec, rowStep_cur, ih]

/-- The bit the program has written in a column when the stream has passed. -/
def written (x y : Int) : Bool := (exec prog bot0 cur0 x (W - 1) y).nxt

def predP (x : Int) (t : Nat) : Fin 3 :=
  if (t : Int) ≤ x % W then 0 else if (t : Int) ≤ x % W + W then 1
  else if (t : Int) ≤ x % W + 2 * W then 2 else 0

def predRow (x y : Int) (t : Nat) : Row :=
  if (t : Int) ≤ x % W then canon (bot0 y) (cur0 x y)
  else if (t : Int) ≤ x % W + W then exec prog bot0 cur0 x ((t : Int) - x % W - 1).toNat y
  else if (t : Int) ≤ x % W + 2 * W then
    { canon (bot0 y) (cur0 x y) with nxt := written prog W bot0 cur0 x y }
  else canon (bot0 y) (written prog W bot0 cur0 x y)

/-- The configuration after `t ≤ 3 * W` ticks. -/
def pred (t : Nat) : Config Cell :=
  fun x y => ⟨predRow prog W bot0 cur0 x y t, predP W x t, strm prog W ((x - t) % W)⟩

/-- The configuration at rest. -/
def start : Config Cell := fun x y => ⟨canon (bot0 y) (cur0 x y), 0, strm prog W (x % W)⟩

theorem ifp {α : Type} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

theorem ifn {α : Type} {c : Prop} [Decidable c] (h : ¬c) {a b : α} :
    (if c then a else b) = b := by simp [h]

private theorem strm_zero (prog : Nat → Cmd) (W : Nat) {pos : Int} (h : pos = 0) :
    strm prog W pos = .mark := by simp [strm, h]

private theorem pos_eq (x t n : Int) (h0 : 0 ≤ x % W - t + W * n) (h1 : x % W - t + W * n < W) :
    (x - t) % W = x % W - t + W * n := by
  have e : x - t = (x % W - t + W * n) + W * (x / W - n) := by
    have := Int.mul_ediv_add_emod x W
    rw [Int.mul_sub]
    omega
  rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

theorem pred_cur (hW : 0 < W) (x y : Int) (t : Nat) (ht : t ≤ 2 * W) :
    (pred prog W bot0 cur0 t x y).row.cur = cur0 x y := by
  show (predRow prog W bot0 cur0 x y t).cur = _
  unfold predRow
  split
  · rfl
  split
  · exact exec_cur ..
  split
  · rfl
  · have := Int.emod_nonneg x (show (W : Int) ≠ 0 by omega)
    omega

private theorem rule_rest {c w e n s : Cell} (hp : c.p ≠ 1) (hc : c.cmd ≠ .mark) :
    rule c w e n s = ⟨c.row, c.p, w.cmd⟩ := by
  simp [rule, hp, hc]

private theorem rule_mark0 {c w e n s : Cell} (hp : c.p = 0) (hc : c.cmd = .mark) :
    rule c w e n s = ⟨c.row, 1, w.cmd⟩ := by
  simp [rule, hp, hc]

private theorem rule_run {c w e n s : Cell} (hp : c.p = 1) (hc : c.cmd ≠ .mark) :
    rule c w e n s = ⟨rowStep c.cmd c.row w.row.cur e.row.cur n.row s.row, 1, w.cmd⟩ := by
  simp [rule, hp, hc]

private theorem rule_mark1 {c w e n s : Cell} (hp : c.p = 1) (hc : c.cmd = .mark) :
    rule c w e n s = ⟨clear c.row, 2, w.cmd⟩ := by
  simp [rule, hp, hc, rowStep]

private theorem rule_mark2 {c w e n s : Cell} (hp : c.p = 2) (hc : c.cmd = .mark) :
    rule c w e n s = ⟨{ c.row with cur := c.row.nxt, nxt := false }, 0, w.cmd⟩ := by
  simp [rule, hp, hc]

private theorem iter_succ' {α : Type} (f : α → α) (n : Nat) (a : α) :
    iter f (n + 1) a = f (iter f n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (f a)

/-- One tick of the predicted configuration. -/
theorem step_pred (hW : 0 < W) (nomark : ∀ s, prog s ≠ .mark) (t : Nat) (ht : t < 3 * W) :
    conv.step (pred prog W bot0 cur0 t) = pred prog W bot0 cur0 (t + 1) := by
  funext x y
  show (VN rule).step _ x y = _
  rw [VN_step]
  have i0 := Int.emod_nonneg x (show (W : Int) ≠ 0 by omega)
  have i1 := Int.emod_lt_of_pos x (show (0 : Int) < W by omega)
  have wcmd : (pred prog W bot0 cur0 t (x - 1) y).cmd = strm prog W ((x - (t + 1 : Nat)) % W) := by
    show strm prog W ((x - 1 - t) % W) = _
    congr 2
    omega
  have ccmd : (pred prog W bot0 cur0 t x y).cmd = strm prog W ((x - t) % W) := rfl
  have cp : (pred prog W bot0 cur0 t x y).p = predP W x t := rfl
  have crow : (pred prog W bot0 cur0 t x y).row = predRow prog W bot0 cur0 x y t := rfl
  show _ = (⟨predRow prog W bot0 cur0 x y (t + 1), predP W x (t + 1),
    strm prog W ((x - (t + 1 : Nat)) % W)⟩ : Cell)
  have nm : ∀ pos : Int, 0 < pos → pos < W → strm prog W pos ≠ .mark := by
    intro pos h0 h1
    unfold strm
    rw [ifn (by omega)]
    exact nomark _
  by_cases hA : (t : Int) < x % W
  · -- at rest, before the mark
    have pos := pos_eq W x t 0 (by omega) (by omega)
    rw [Int.mul_zero, Int.add_zero] at pos
    have hp : predP W x t = 0 := by simp only [predP]; rw [ifp (by omega)]
    rw [rule_rest (by rw [cp, hp]; decide) (by rw [ccmd, pos]; exact nm _ (by omega) (by omega)),
      wcmd, cp, crow]
    congr 1
    · simp only [predRow]; rw [ifp (by omega), ifp (by omega)]
    · simp only [predP]; rw [ifp (by omega), ifp (by omega)]
  by_cases hB : (t : Int) = x % W
  · -- the mark arrives: start running
    have pos := pos_eq W x t 0 (by omega) (by omega)
    rw [Int.mul_zero, Int.add_zero] at pos
    have hp : predP W x t = 0 := by simp only [predP]; rw [ifp (by omega)]
    rw [rule_mark0 (by rw [cp, hp]) (by rw [ccmd, pos]; exact strm_zero prog W (by omega)), wcmd, crow]
    congr 1
    · simp only [predRow]
      rw [ifp (by omega), ifn (by omega), ifp (by omega)]
      have : ((t + 1 : Nat) : Int) - x % W - 1 = 0 := by omega
      rw [this]
      rfl
    · simp only [predP]; rw [ifn (by omega), ifp (by omega)]
  by_cases hC : (t : Int) < x % W + W
  · -- running
    have pos := pos_eq W x t 1 (by omega) (by omega)
    rw [Int.mul_one] at pos
    have hp : predP W x t = 1 := by simp only [predP]; rw [ifn (by omega), ifp (by omega)]
    have cmd : strm prog W ((x - t) % W) = prog ((t : Int) - x % W - 1).toNat := by
      rw [pos]
      unfold strm
      rw [ifn (by omega)]
      congr 2
      omega
    rw [rule_run (by rw [cp, hp]) (by rw [ccmd, pos]; exact nm _ (by omega) (by omega)),
      wcmd, crow, ccmd, cmd, pred_cur prog W bot0 cur0 hW (x - 1) y t (by omega),
      pred_cur prog W bot0 cur0 hW (x + 1) y t (by omega)]
    congr 1
    · have north : (pred prog W bot0 cur0 t x (y - 1)).row =
          exec prog bot0 cur0 x ((t : Int) - x % W - 1).toNat (y - 1) := by
        show predRow prog W bot0 cur0 x (y - 1) t = _
        simp only [predRow]; rw [ifn (by omega), ifp (by omega)]
      have south : (pred prog W bot0 cur0 t x (y + 1)).row =
          exec prog bot0 cur0 x ((t : Int) - x % W - 1).toNat (y + 1) := by
        show predRow prog W bot0 cur0 x (y + 1) t = _
        simp only [predRow]; rw [ifn (by omega), ifp (by omega)]
      have here : predRow prog W bot0 cur0 x y t =
          exec prog bot0 cur0 x ((t : Int) - x % W - 1).toNat y := by
        simp only [predRow]; rw [ifn (by omega), ifp (by omega)]
      rw [north, south, here]
      simp only [predRow]
      rw [ifn (by omega), ifp (by omega)]
      have : (((t + 1 : Nat) : Int) - x % W - 1).toNat = ((t : Int) - x % W - 1).toNat + 1 := by
        omega
      rw [this]
      rfl
    · simp only [predP]; rw [ifn (by omega), ifp (by omega)]
  by_cases hD : (t : Int) = x % W + W
  · -- the mark returns: stop and wait
    have pos := pos_eq W x t 1 (by omega) (by omega)
    rw [Int.mul_one] at pos
    have hp : predP W x t = 1 := by simp only [predP]; rw [ifn (by omega), ifp (by omega)]
    rw [rule_mark1 (by rw [cp, hp]) (by rw [ccmd, pos]; exact strm_zero prog W (by omega)), wcmd, crow]
    congr 1
    · simp only [predRow]
      rw [ifn (by omega), ifp (by omega), ifn (by omega), ifn (by omega),
        ifp (by omega)]
      have : ((t : Int) - x % W - 1).toNat = W - 1 := by omega
      rw [this]
      simp only [clear, canon, written, exec_bot, exec_cur]
    · simp only [predP]; rw [ifn (by omega), ifn (by omega), ifp (by omega)]
  by_cases hE : (t : Int) < x % W + 2 * W
  · -- waiting
    have pos := pos_eq W x t 2 (by omega) (by omega)
    have hp : predP W x t = 2 := by
      simp only [predP]; rw [ifn (by omega), ifn (by omega), ifp (by omega)]
    rw [rule_rest (by rw [cp, hp]; decide) (by rw [ccmd, pos]; exact nm _ (by omega) (by omega)),
      wcmd, cp, crow]
    congr 1
    · simp only [predRow]
      rw [ifn (by omega), ifn (by omega), ifp (by omega), ifn (by omega),
        ifn (by omega), ifp (by omega)]
    · simp only [predP]
      rw [ifn (by omega), ifn (by omega), ifp (by omega), ifn (by omega),
        ifn (by omega), ifp (by omega)]
  by_cases hF : (t : Int) = x % W + 2 * W
  · -- the third passage: replace the bits
    have pos := pos_eq W x t 2 (by omega) (by omega)
    have hp : predP W x t = 2 := by
      simp only [predP]; rw [ifn (by omega), ifn (by omega), ifp (by omega)]
    rw [rule_mark2 (by rw [cp, hp]) (by rw [ccmd, pos]; exact strm_zero prog W (by omega)), wcmd, crow]
    congr 1
    · simp only [predRow]
      rw [ifn (by omega), ifn (by omega), ifp (by omega), ifn (by omega),
        ifn (by omega), ifn (by omega)]
      rfl
    · simp only [predP]; rw [ifn (by omega), ifn (by omega), ifn (by omega)]
  · -- at rest again
    have pos := pos_eq W x t 3 (by omega) (by omega)
    have hp : predP W x t = 0 := by
      simp only [predP]; rw [ifn (by omega), ifn (by omega), ifn (by omega)]
    rw [rule_rest (by rw [cp, hp]; decide) (by rw [ccmd, pos]; exact nm _ (by omega) (by omega)),
      wcmd, cp, crow]
    congr 1
    · simp only [predRow]
      rw [ifn (by omega), ifn (by omega), ifn (by omega), ifn (by omega),
        ifn (by omega), ifn (by omega)]
    · simp only [predP]
      rw [ifn (by omega), ifn (by omega), ifn (by omega), ifn (by omega),
        ifn (by omega), ifn (by omega)]

/-- **One round.** After `3 * W` ticks the configuration is at rest again, and each
column's bits are the bits its program wrote. -/
theorem round (hW : 0 < W) (nomark : ∀ s, prog s ≠ .mark) :
    iter conv.step (3 * W) (start prog W bot0 cur0) =
      start prog W bot0 (written prog W bot0 cur0) := by
  have run : ∀ t, t ≤ 3 * W → iter conv.step t (start prog W bot0 cur0) = pred prog W bot0 cur0 t := by
    intro t
    induction t with
    | zero =>
      intro _
      funext x y
      have i0 := Int.emod_nonneg x (show (W : Int) ≠ 0 by omega)
      show start prog W bot0 cur0 x y = ⟨predRow prog W bot0 cur0 x y 0, predP W x 0,
        strm prog W ((x - (0 : Nat)) % W)⟩
      simp only [start, predRow, predP]
      rw [ifp (by omega), ifp (by omega)]
      congr 3
      omega
    | succ t ih =>
      intro h
      rw [iter_succ', ih (by omega), step_pred prog W bot0 cur0 hW nomark t (by omega)]
  rw [run _ (Nat.le_refl _)]
  funext x y
  have i0 := Int.emod_nonneg x (show (W : Int) ≠ 0 by omega)
  have i1 := Int.emod_lt_of_pos x (show (0 : Int) < W by omega)
  show (⟨predRow prog W bot0 cur0 x y (3 * W), predP W x (3 * W),
    strm prog W ((x - (3 * W : Nat)) % W)⟩ : Cell) = _
  have pos := pos_eq W x (3 * W : Nat) 3 (by omega) (by omega)
  simp only [start, predRow, predP]
  rw [ifn (by omega), ifn (by omega), ifn (by omega), ifn (by omega),
    ifn (by omega), ifn (by omega), pos]
  congr 2
  omega

#print axioms round

end dynamics
end CA.Conveyor
