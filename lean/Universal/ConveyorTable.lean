import Universal.Conveyor
import Universal.TargetGrouping

/-! The program of the conveyor automaton for a labelled cross rule.

A target symbol is written in `k` bits, one above the other. For each entry of the table
the program loads three copies of the column and one of each neighbouring column,
shifts them past the last bit of every symbol for `2k` ticks while comparing them with
the arguments of the entry, sends the value of the entry up the symbol for `k` ticks
where the comparison succeeded, and latches it. -/
namespace CA.Conveyor
open BlockLower TargetGrouping

/-- The bits an entry is compared with at comparison `j`: the symbol itself and its west
and east neighbours during the first `k` ticks, the north neighbour during the next `k`,
the south neighbour during ticks `1` to `k`. -/
def cbit (k o n : Nat) (j : Nat) : Bool :=
  if j < k then o.testBit (k - 1 - j) else n.testBit (2 * k - 1 - j)

def wbit (k w : Nat) (j : Nat) : Option Bool :=
  if j < k then some (w.testBit (k - 1 - j)) else none

def sbit (k s : Nat) (j : Nat) : Option Bool :=
  if 1 ≤ j ∧ j ≤ k then some (s.testBit (j - 1)) else none

def cmpCmd (k o w e n s : Nat) (j : Nat) : Cmd :=
  .cmp (cbit k o n j) (wbit k w j) (wbit k e j) (sbit k s j)

/-- Step `j` of the `3k + 2` steps of an entry with arguments `o w e n s` and value `v`. -/
def recCmd (k o w e n s v : Nat) (j : Nat) : Cmd :=
  if j = 0 then .load
  else if j ≤ 2 * k then cmpCmd k o w e n s (j - 1)
  else if j ≤ 3 * k then .inj (v.testBit (j - 2 * k - 1))
  else if j = 3 * k + 1 then .latch
  else .idle

theorem recCmd_ne_mark (k o w e n s v j : Nat) : recCmd k o w e n s v j ≠ .mark := by
  unfold recCmd cmpCmd
  repeat' split
  all_goals exact Cmd.noConfusion

/-- The conjunction of the first `j` comparisons at row `y`. -/
def matched (c cw ce : Int → Bool) (cb : Nat → Bool) (wb eb sb : Nat → Option Bool) :
    Nat → Int → Bool
  | 0, _ => true
  | j + 1, y => matched c cw ce cb wb eb sb j y && (c (y - j) == cb j) &&
      agrees (wb j) (cw (y - j)) && agrees (eb j) (ce (y - j)) && agrees (sb j) (c (y + j))

/-- The result travelling up after `i` injections. -/
def rising (bot : Int → Bool) (mf : Int → Bool) (vb : Nat → Bool) : Nat → Int → Option Bool
  | 0, _ => none
  | i + 1, y => if bot y then (if mf y then some (vb i) else none) else rising bot mf vb i (y + 1)

theorem matched_iff (c cw ce : Int → Bool) (cb : Nat → Bool) (wb eb sb : Nat → Option Bool)
    (j : Nat) (y : Int) :
    matched c cw ce cb wb eb sb j y = true ↔ ∀ i, i < j →
      (c (y - i) == cb i) = true ∧ agrees (wb i) (cw (y - i)) = true ∧
      agrees (eb i) (ce (y - i)) = true ∧ agrees (sb i) (c (y + i)) = true := by
  induction j with
  | zero => simp [matched]
  | succ j ih =>
    simp only [matched, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨⟨⟨⟨h, a⟩, b⟩, c'⟩, d⟩ i hi
      by_cases e : i = j
      · subst e; exact ⟨a, b, c', d⟩
      · exact h i (by omega)
    · intro h
      exact ⟨⟨⟨⟨fun i hi => h i (by omega), (h j (by omega)).1⟩, (h j (by omega)).2.1⟩,
        (h j (by omega)).2.2.1⟩, (h j (by omega)).2.2.2⟩

theorem eq_of_bits {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ r, r < k → a.testBit r = b.testBit r) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact h i hi
  · have le : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb le)]

/-- The result reaches bit `r` of a symbol after `k` injections. -/
theorem rising_at {k : Nat} (bot mf : Int → Bool) (vb : Nat → Bool) (b : Int)
    (hb : ∀ r : Nat, r < k → bot (b + r) = decide (r + 1 = k)) :
    ∀ i, i ≤ k → ∀ r : Nat, r < k → rising bot mf vb i (b + r) =
      if k - 1 - r < i then
        (if mf (b + ((k - 1 : Nat) : Int)) then some (vb (i - 1 - (k - 1 - r))) else none)
      else none := by
  intro i
  induction i with
  | zero => intro _ r _; simp [rising]
  | succ i ih =>
    intro hi r hr
    rw [rising, hb r hr]
    by_cases last : r + 1 = k
    · have e : (b + (r : Int)) = b + ((k - 1 : Nat) : Int) := by omega
      rw [e, ifp (by simpa using last), ifp (show k - 1 - r < i + 1 by omega),
        show i + 1 - 1 - (k - 1 - r) = i by omega]
    · have e : b + (r : Int) + 1 = b + ((r + 1 : Nat) : Int) := by omega
      rw [ifn (by simpa using last), e, ih (by omega) (r + 1) (by omega)]
      by_cases c : k - 1 - r < i + 1
      · rw [ifp (show k - 1 - (r + 1) < i by omega), ifp c,
          show i - 1 - (k - 1 - (r + 1)) = i + 1 - 1 - (k - 1 - r) by omega]
      · rw [ifn (show ¬ k - 1 - (r + 1) < i by omega), ifn c]

/-- At the last bit of a symbol the `2k` comparisons succeed exactly when the arguments
of the entry are the five symbols around it. -/
theorem matched_at {k : Nat} (c cw ce : Int → Bool) (b : Int)
    {vC vW vE vN vS o w e n s : Nat}
    (hC : ∀ r : Nat, r < k → c (b + r) = vC.testBit r)
    (hN : ∀ r : Nat, r < k → c (b - k + r) = vN.testBit r)
    (hS : ∀ r : Nat, r < k → c (b + k + r) = vS.testBit r)
    (hW : ∀ r : Nat, r < k → cw (b + r) = vW.testBit r)
    (hE : ∀ r : Nat, r < k → ce (b + r) = vE.testBit r)
    (bC : vC < 2 ^ k) (bW : vW < 2 ^ k) (bE : vE < 2 ^ k) (bN : vN < 2 ^ k) (bS : vS < 2 ^ k)
    (bo : o < 2 ^ k) (bw : w < 2 ^ k) (be : e < 2 ^ k) (bn : n < 2 ^ k) (bs : s < 2 ^ k) :
    matched c cw ce (cbit k o n) (wbit k w) (wbit k e) (sbit k s) (2 * k)
        (b + ((k - 1 : Nat) : Int)) = true ↔
      (vC = o ∧ vW = w ∧ vE = e ∧ vN = n ∧ vS = s) := by
  rw [matched_iff]
  constructor
  · intro h
    refine ⟨eq_of_bits bC bo ?_, eq_of_bits bW bw ?_, eq_of_bits bE be ?_,
      eq_of_bits bN bn ?_, eq_of_bits bS bs ?_⟩
    · intro r hr
      have g := (h (k - 1 - r) (by omega)).1
      have row : b + ((k - 1 : Nat) : Int) - ((k - 1 - r : Nat) : Int) = b + (r : Int) := by omega
      rw [row, hC r hr, cbit, ifp (show k - 1 - r < k by omega),
        show k - 1 - (k - 1 - r) = r by omega] at g
      simpa using g
    · intro r hr
      have g := (h (k - 1 - r) (by omega)).2.1
      have row : b + ((k - 1 : Nat) : Int) - ((k - 1 - r : Nat) : Int) = b + (r : Int) := by omega
      rw [row, hW r hr, wbit, ifp (show k - 1 - r < k by omega),
        show k - 1 - (k - 1 - r) = r by omega] at g
      simpa [agrees] using g
    · intro r hr
      have g := (h (k - 1 - r) (by omega)).2.2.1
      have row : b + ((k - 1 : Nat) : Int) - ((k - 1 - r : Nat) : Int) = b + (r : Int) := by omega
      rw [row, hE r hr, wbit, ifp (show k - 1 - r < k by omega),
        show k - 1 - (k - 1 - r) = r by omega] at g
      simpa [agrees] using g
    · intro r hr
      have g := (h (2 * k - 1 - r) (by omega)).1
      have row : b + ((k - 1 : Nat) : Int) - ((2 * k - 1 - r : Nat) : Int) = b - k + (r : Int) := by
        omega
      rw [row, hN r hr, cbit, ifn (show ¬ 2 * k - 1 - r < k by omega),
        show 2 * k - 1 - (2 * k - 1 - r) = r by omega] at g
      simpa using g
    · intro r hr
      have g := (h (r + 1) (by omega)).2.2.2
      have row : b + ((k - 1 : Nat) : Int) + ((r + 1 : Nat) : Int) = b + k + (r : Int) := by omega
      rw [row, hS r hr, sbit, ifp (show 1 ≤ r + 1 ∧ r + 1 ≤ k by omega), Nat.add_sub_cancel] at g
      simpa [agrees] using g
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩ i hi
    by_cases hik : i < k
    · have row : b + ((k - 1 : Nat) : Int) - (i : Int) = b + ((k - 1 - i : Nat) : Int) := by omega
      rw [row, hC _ (by omega), hW _ (by omega), hE _ (by omega), cbit, wbit, wbit, ifp hik,
        ifp hik, ifp hik]
      refine ⟨by simp, by simp [agrees], by simp [agrees], ?_⟩
      by_cases i0 : 1 ≤ i
      · have rowS : b + ((k - 1 : Nat) : Int) + (i : Int) = b + k + ((i - 1 : Nat) : Int) := by
          omega
        rw [rowS, hS _ (by omega), sbit, ifp (show 1 ≤ i ∧ i ≤ k by omega)]
        simp [agrees]
      · rw [sbit, ifn (show ¬ (1 ≤ i ∧ i ≤ k) by omega)]
        rfl
    · have row : b + ((k - 1 : Nat) : Int) - (i : Int) = b - k + ((2 * k - 1 - i : Nat) : Int) := by
        omega
      rw [row, hN _ (by omega), cbit, wbit, wbit, ifn hik, ifn hik, ifn hik]
      refine ⟨by simp, rfl, rfl, ?_⟩
      by_cases ik : i = k
      · have rowS : b + ((k - 1 : Nat) : Int) + (i : Int) = b + k + ((k - 1 : Nat) : Int) := by
          omega
        rw [rowS, hS _ (by omega), sbit, ifp (show 1 ≤ i ∧ i ≤ k by omega), ik]
        simp [agrees]
      · rw [sbit, ifn (show ¬ (1 ≤ i ∧ i ≤ k) by omega)]
        rfl

section column
variable (prog : Nat → Cmd) (bot0 : Int → Bool) (cur0 : Int → Int → Bool) (x : Int)

local notation "E" => exec prog bot0 cur0 x

theorem after_load {s0 : Nat} (h : prog s0 = .load) (y : Int) :
    E (s0 + 1) y = ⟨bot0 y, cur0 x y, (E s0 y).nxt, cur0 x y, cur0 (x - 1) y, cur0 (x + 1) y,
      cur0 x y, true, none⟩ := by
  rw [exec, h]
  simp only [rowStep, exec_bot, exec_cur]

theorem after_cmps {s0 J : Nat} (cb : Nat → Bool) (wb eb sb : Nat → Option Bool)
    (hl : prog s0 = .load) (hp : ∀ j, j < J → prog (s0 + 1 + j) = .cmp (cb j) (wb j) (eb j) (sb j)) :
    ∀ j, j ≤ J → ∀ y, E (s0 + 1 + j) y = ⟨bot0 y, cur0 x y, (E s0 y).nxt, cur0 x (y - j),
      cur0 (x - 1) (y - j), cur0 (x + 1) (y - j), cur0 x (y + j),
      matched (cur0 x) (cur0 (x - 1)) (cur0 (x + 1)) cb wb eb sb j y, none⟩ := by
  intro j
  induction j with
  | zero =>
    intro _ y
    rw [Nat.add_zero, after_load prog bot0 cur0 x hl]
    simp [matched]
  | succ j ih =>
    intro hj y
    have e1 : y - 1 - (j : Int) = y - ((j + 1 : Nat) : Int) := by omega
    have e2 : y + 1 + (j : Int) = y + ((j + 1 : Nat) : Int) := by omega
    show exec prog bot0 cur0 x ((s0 + 1 + j) + 1) y = _
    rw [exec, hp j (by omega), ih (by omega) y, ih (by omega) (y - 1), ih (by omega) (y + 1)]
    simp only [rowStep, matched, e1, e2]

theorem after_injs {s1 I : Nat} (mf : Int → Bool) (nx0 : Int → Bool) (vb : Nat → Bool)
    (h0 : ∀ y, (E s1 y).nxt = nx0 y ∧ (E s1 y).m = mf y ∧ (E s1 y).R = none)
    (hp : ∀ i, i < I → prog (s1 + i) = .inj (vb i)) :
    ∀ i, i ≤ I → ∀ y, (E (s1 + i) y).nxt = nx0 y ∧ (E (s1 + i) y).m = mf y ∧
      (E (s1 + i) y).R = rising bot0 mf vb i y := by
  intro i
  induction i with
  | zero => intro _ y; exact h0 y
  | succ i ih =>
    intro hi y
    obtain ⟨a1, a2, _⟩ := ih (by omega) y
    obtain ⟨_, _, b3⟩ := ih (by omega) (y + 1)
    have step : E (s1 + (i + 1)) y = rowStep (.inj (vb i)) (E (s1 + i) y) (cur0 (x - 1) y)
        (cur0 (x + 1) y) (E (s1 + i) (y - 1)) (E (s1 + i) (y + 1)) := by
      show exec prog bot0 cur0 x ((s1 + i) + 1) y = _
      rw [exec, hp i (by omega)]
    rw [step]
    simp only [rowStep, rising, a1, a2, b3, exec_bot, and_self]

theorem after_latch {s2 : Nat} (h : prog s2 = .latch) (y : Int) :
    (E (s2 + 1) y).nxt = match (E s2 y).R with
      | some b => b
      | none => (E s2 y).nxt := by
  rw [exec, h]
  rfl

theorem after_idle {s : Nat} (h : prog s = .idle) (y : Int) : (E (s + 1) y).nxt = (E s y).nxt := by
  rw [exec, h]
  rfl

/-- One entry of the table: the value is written where the comparison succeeded. -/
theorem entry {k s0 : Nat} (o w e n s v : Nat)
    (hp : ∀ j, j < 3 * k + 2 → prog (s0 + j) = recCmd k o w e n s v j) (y : Int) :
    (E (s0 + (3 * k + 2)) y).nxt =
      match rising bot0 (matched (cur0 x) (cur0 (x - 1)) (cur0 (x + 1)) (cbit k o n) (wbit k w)
          (wbit k e) (sbit k s) (2 * k)) (fun i => v.testBit i) k y with
      | some b => b
      | none => (E s0 y).nxt := by
  have hl : prog s0 = .load := by
    have := hp 0 (by omega)
    simpa [recCmd] using this
  have hc : ∀ j, j < 2 * k → prog (s0 + 1 + j) =
      .cmp (cbit k o n j) (wbit k w j) (wbit k e j) (sbit k s j) := by
    intro j hj
    have := hp (1 + j) (by omega)
    rw [← Nat.add_assoc] at this
    rw [this, recCmd, ifn (by omega), ifp (by omega), Nat.add_sub_cancel_left]
    rfl
  have A := after_cmps prog bot0 cur0 x _ _ _ _ hl hc (2 * k) (Nat.le_refl _)
  have hi : ∀ i, i < k → prog (s0 + 1 + 2 * k + i) = .inj (v.testBit i) := by
    intro i hi
    have := hp (1 + 2 * k + i) (by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at this
    rw [this, recCmd, ifn (by omega), ifn (by omega), ifp (by omega)]
    congr 2
    omega
  have B := after_injs prog bot0 cur0 x _ (fun y => (E s0 y).nxt) (fun i => v.testBit i)
    (fun y => by rw [A y]; exact ⟨rfl, rfl, rfl⟩) hi k (Nat.le_refl _) y
  have hlatch : prog (s0 + 1 + 2 * k + k) = .latch := by
    have := hp (1 + 2 * k + k) (by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at this
    rw [this, recCmd, ifn (by omega), ifn (by omega), ifn (by omega), ifp (by omega)]
  have C := after_latch prog bot0 cur0 x hlatch y
  have e : s0 + (3 * k + 2) = s0 + 1 + 2 * k + k + 1 := by omega
  rw [e, C, B.2.2, B.1]

end column
/-! The table of a labelled cross rule as a program. -/
section table
variable {q : Nat}

/-- All five-tuples of target symbols, numbered. -/
def tuples (q : Nat) : Coded (Fin q × Fin q × Fin q × Fin q × Fin q) :=
  (Coded.fin q).prod ((Coded.fin q).prod ((Coded.fin q).prod ((Coded.fin q).prod (Coded.fin q))))

theorem tuples_size (q : Nat) : (tuples q).m = q ^ 5 := by
  simp only [tuples, Coded.prod, Coded.fin, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  ac_rfl

/-- The steps of the entry with arguments `t`. -/
def entryCmd (k : Nat) (f : Table q q) (t : Fin q × Fin q × Fin q × Fin q × Fin q) (j : Nat) : Cmd :=
  recCmd k t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val t.2.2.2.2.val
    (f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).val j

/-- The program of a table: its `q^5` entries, each of `3k + 2` steps. -/
def tprog (k : Nat) (f : Table q q) (s : Nat) : Cmd :=
  if h : s / (3 * k + 2) < (tuples q).m then
    entryCmd k f ((tuples q).dec ⟨s / (3 * k + 2), h⟩) (s % (3 * k + 2))
  else .idle

theorem tprog_ne_mark (k : Nat) (f : Table q q) (s : Nat) : tprog k f s ≠ .mark := by
  unfold tprog
  split
  · exact recCmd_ne_mark _ _ _ _ _ _ _ _
  · exact Cmd.noConfusion

theorem tprog_entry (k : Nat) (f : Table q q) (a : Fin (tuples q).m) {j : Nat}
    (hj : j < 3 * k + 2) :
    tprog k f ((3 * k + 2) * a.val + j) = entryCmd k f ((tuples q).dec a) j := by
  have d : ((3 * k + 2) * a.val + j) / (3 * k + 2) = a.val := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  have r : ((3 * k + 2) * a.val + j) % (3 * k + 2) = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  unfold tprog
  simp only [d, r, a.isLt, dite_true, Fin.eta]

theorem tprog_idle (k : Nat) (f : Table q q) (d : Nat) :
    tprog k f ((3 * k + 2) * (tuples q).m + d) = .idle := by
  unfold tprog
  have : ¬ ((3 * k + 2) * (tuples q).m + d) / (3 * k + 2) < (tuples q).m := by
    rw [Nat.mul_add_div (by omega)]
    exact Nat.not_lt.mpr (Nat.le_add_right _ _)
  simp only [this, dite_false]

/-- Bit `y mod k` of the symbol at `(x, y / k)`. -/
def cur0 (k : Nat) (c : Config (Fin q)) (x y : Int) : Bool :=
  (c x (y / k)).val.testBit (y % k).toNat

/-- The last bit of each symbol. -/
def bot0 (k : Nat) (y : Int) : Bool := decide ((y % k).toNat + 1 = k)

theorem row_div {k : Nat} (β : Int) {r : Nat} (hr : r < k) :
    ((k : Int) * β + r) / k = β ∧ ((k : Int) * β + r) % k = r := by
  have hk : (k : Int) ≠ 0 := by omega
  constructor
  · rw [Int.add_comm, Int.add_mul_ediv_left _ _ hk, Int.ediv_eq_zero_of_lt (by omega) (by omega),
      Int.zero_add]
  · rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

theorem cur0_at (k : Nat) (c : Config (Fin q)) (x β : Int) {r : Nat} (hr : r < k) :
    cur0 k c x (k * β + r) = (c x β).val.testBit r := by
  simp only [cur0, (row_div β hr).1, (row_div β hr).2, Int.toNat_natCast]

theorem bot0_at (k : Nat) (β : Int) {r : Nat} (hr : r < k) :
    bot0 k (k * β + r) = decide (r + 1 = k) := by
  simp only [bot0, (row_div β hr).2, Int.toNat_natCast]

/-- **What the program writes.** After the stream has passed, each column holds the bits
of the next configuration of the target. -/
theorem written_eq {k W : Nat} (hk : 0 < k) (hq : q ≤ 2 ^ k) (f : Table q q)
    (hW : (tuples q).m * (3 * k + 2) + 1 ≤ W) (c : Config (Fin q)) (x y : Int) :
    written (tprog k f) W (bot0 k) (cur0 k c) x y = cur0 k ((VN f).step c) x y := by
  have k0 : (k : Int) ≠ 0 := by omega
  have r0 := Int.emod_nonneg y k0
  have r1 := Int.emod_lt_of_pos y (show (0 : Int) < k by omega)
  generalize hβ : y / (k : Int) = β
  generalize hr' : (y % (k : Int)).toNat = r
  have hr : r < k := by omega
  have hy : y = k * β + r := by
    have := Int.mul_ediv_add_emod y k
    rw [hβ] at this
    omega
  have small : ∀ v : Fin q, v.val < 2 ^ k := fun v => Nat.lt_of_lt_of_le v.isLt hq
  let actual : Fin q × Fin q × Fin q × Fin q × Fin q :=
    (c x β, c (x - 1) β, c (x + 1) β, c x (β - 1), c x (β + 1))
  let F : Fin q := f (c x β) (c (x - 1) β) (c (x + 1) β) (c x (β - 1)) (c x (β + 1))
  have goal : cur0 k ((VN f).step c) x y = F.val.testBit r := by
    simp only [cur0, hβ, hr', VN_step]
    rfl
  rw [goal]
  -- the bits around the symbol
  have hN : ∀ i : Nat, i < k → cur0 k c x (k * β - k + i) = (c x (β - 1)).val.testBit i := by
    intro i hi
    have := cur0_at k c x (β - 1) hi
    rwa [Int.mul_sub, Int.mul_one] at this
  have hS : ∀ i : Nat, i < k → cur0 k c x (k * β + k + i) = (c x (β + 1)).val.testBit i := by
    intro i hi
    have := cur0_at k c x (β + 1) hi
    rwa [Int.mul_add, Int.mul_one] at this
  -- the entries, one after another
  have inv : ∀ a, a ≤ (tuples q).m →
      (exec (tprog k f) (bot0 k) (cur0 k c) x ((3 * k + 2) * a) y).nxt = F.val.testBit r ∨
      ((exec (tprog k f) (bot0 k) (cur0 k c) x ((3 * k + 2) * a) y).nxt = false ∧
        ∀ a' (h : a' < (tuples q).m), a' < a → (tuples q).dec ⟨a', h⟩ ≠ actual) := by
    intro a
    induction a with
    | zero => intro _; exact Or.inr ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ a ih =>
      intro ha
      have ha' : a < (tuples q).m := by omega
      generalize ht : (tuples q).dec ⟨a, ha'⟩ = t
      have en := entry (tprog k f) (bot0 k) (cur0 k c) x (k := k) (s0 := (3 * k + 2) * a)
        t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val t.2.2.2.2.val
        (f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).val
        (fun j hj => by rw [tprog_entry k f ⟨a, ha'⟩ hj, ht]; rfl) y
      rw [Nat.mul_succ, en]
      have rise := rising_at (k := k) (bot0 k)
        (matched (cur0 k c x) (cur0 k c (x - 1)) (cur0 k c (x + 1)) (cbit k t.1.val t.2.2.2.1.val)
          (wbit k t.2.1.val) (wbit k t.2.2.1.val) (sbit k t.2.2.2.2.val) (2 * k))
        (fun i => (f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).val.testBit i) (k * β)
        (fun i hi => bot0_at k β hi) k (Nat.le_refl _) r hr
      rw [← hy, ifp (show k - 1 - r < k by omega), show k - 1 - (k - 1 - r) = r by omega] at rise
      have iff := matched_at (k := k) (cur0 k c x) (cur0 k c (x - 1)) (cur0 k c (x + 1)) (k * β)
        (o := t.1.val) (w := t.2.1.val) (e := t.2.2.1.val) (n := t.2.2.2.1.val) (s := t.2.2.2.2.val)
        (fun i hi => cur0_at k c x β hi) hN hS
        (fun i hi => cur0_at k c (x - 1) β hi) (fun i hi => cur0_at k c (x + 1) β hi)
        (small _) (small _) (small _) (small _) (small _)
        (small _) (small _) (small _) (small _) (small _)
      rw [rise]
      by_cases hit : matched (cur0 k c x) (cur0 k c (x - 1)) (cur0 k c (x + 1))
          (cbit k t.1.val t.2.2.2.1.val) (wbit k t.2.1.val) (wbit k t.2.2.1.val)
          (sbit k t.2.2.2.2.val) (2 * k) (k * β + ((k - 1 : Nat) : Int)) = true
      · rw [ifp hit]
        obtain ⟨e1, e2, e3, e4, e5⟩ := iff.mp hit
        left
        show (f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).val.testBit r = F.val.testBit r
        rw [← Fin.ext e1, ← Fin.ext e2, ← Fin.ext e3, ← Fin.ext e4, ← Fin.ext e5]
      · rw [ifn hit]
        rcases ih (by omega) with done | ⟨zero, none⟩
        · exact Or.inl done
        · refine Or.inr ⟨zero, fun a' h lt => ?_⟩
          by_cases last : a' = a
          · subst last
            rw [ht]
            intro same
            apply hit
            apply iff.mpr
            rw [same]
            exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · exact none a' h (by omega)
  have all : (exec (tprog k f) (bot0 k) (cur0 k c) x ((3 * k + 2) * (tuples q).m) y).nxt =
      F.val.testBit r := by
    rcases inv _ (Nat.le_refl _) with done | ⟨_, none⟩
    · exact done
    · exact absurd ((tuples q).dec_enc actual)
        (none ((tuples q).enc actual).val ((tuples q).enc actual).isLt ((tuples q).enc actual).isLt)
  have tail : ∀ d, (exec (tprog k f) (bot0 k) (cur0 k c) x ((3 * k + 2) * (tuples q).m + d) y).nxt =
      F.val.testBit r := by
    intro d
    induction d with
    | zero => exact all
    | succ d ih =>
      show (exec (tprog k f) (bot0 k) (cur0 k c) x (((3 * k + 2) * (tuples q).m + d) + 1) y).nxt = _
      rw [after_idle _ _ _ _ (tprog_idle k f d), ih]
  have e : W - 1 = (3 * k + 2) * (tuples q).m + (W - 1 - (3 * k + 2) * (tuples q).m) := by
    have := Nat.mul_comm (tuples q).m (3 * k + 2)
    omega
  unfold written
  rw [e]
  exact tail _

#print axioms written_eq
end table

/-! The simulation. A group is `k * m` target cells wide and `m` high, and its block is a
square of side `k * m`: `k` cells of the conveyor for each target cell. -/
section runs
variable {q : Nat}

theorem difp {α : Type} {c : Prop} [Decidable c] (h : c) {a : c → α} {b : ¬c → α} :
    dite c a b = a h := by simp [h]

/-- The conveyor at rest on a target configuration. -/
def host (k W : Nat) (f : Table q q) (c : Config (Fin q)) : Config Cell :=
  start (tprog k f) W (bot0 k) (cur0 k c)

/-- The block of a group. -/
def block (k m : Nat) (f : Table q q) (s : Fin (k * m) → Fin m → Fin q) (u v : Int) : Cell :=
  ⟨canon (bot0 k v)
      (if h : u.toNat < k * m ∧ (v / k).toNat < m then
        (s ⟨u.toNat, h.1⟩ ⟨(v / k).toNat, h.2⟩).val.testBit (v % k).toNat
      else false),
    0, strm (tprog k f) (k * m) u⟩

theorem enc_block {k m : Nat} (hk : 0 < k) (hm : 0 < m) (f : Table q q) (c : Config (Fin q)) :
    enc ((k * m : Nat) : Int) (block k m f) (pack (k * m) m c) = host k (k * m) f c := by
  funext x y
  have Wpos : (0 : Int) < ((k * m : Nat) : Int) := by
    have := Nat.mul_pos hk hm
    omega
  have x0 := Int.emod_nonneg x (Int.ne_of_gt Wpos)
  have x1 := Int.emod_lt_of_pos x Wpos
  have cast : ((k * m : Nat) : Int) = (k : Int) * (m : Int) := Int.natCast_mul k m
  have ymod : y % ((k * m : Nat) : Int) % (k : Int) = y % k := by
    rw [cast]
    exact emod_block y k m
  have ydiv : y % ((k * m : Nat) : Int) / (k : Int) = y / k % m := by
    rw [cast]
    exact emod_ediv_block y k m (by omega) (by omega)
  have q0 := Int.emod_nonneg (y / k) (show (m : Int) ≠ 0 by omega)
  have q1 := Int.emod_lt_of_pos (y / k) (show (0 : Int) < m by omega)
  have hx : ((k * m : Nat) : Int) * (x / ((k * m : Nat) : Int)) +
      ((x % ((k * m : Nat) : Int)).toNat : Int) = x := by
    rw [Int.toNat_of_nonneg x0]
    exact Int.mul_ediv_add_emod x _
  have hy : (m : Int) * (y / ((k * m : Nat) : Int)) + ((y / k % m).toNat : Int) = y / k := by
    rw [Int.toNat_of_nonneg q0, cast, ediv_block y k m (by omega) (by omega)]
    exact Int.mul_ediv_add_emod _ _
  show block k m f (pack (k * m) m c (x / _) (y / _)) (x % _) (y % _) = _
  simp only [block, host, start, bot0, ymod, ydiv]
  rw [difp ⟨by omega, by omega⟩]
  simp only [pack, hx, hy, cur0]

theorem block_injective {k m : Nat} (hq : q ≤ 2 ^ k) (f : Table q q) :
    BlockInjective ((k * m : Nat) : Int) (block k m f) := by
  intro s t h
  funext a b
  apply Fin.ext
  apply eq_of_bits (Nat.lt_of_lt_of_le (s a b).isLt hq) (Nat.lt_of_lt_of_le (t a b).isLt hq)
  intro r hr
  have ha := a.isLt
  have hb := b.isLt
  have lt : k * b.val + r < k * m := by
    have := Nat.mul_le_mul_left k (show b.val + 1 ≤ m by omega)
    rw [Nat.mul_succ] at this
    omega
  have jn : ((k * b.val + r : Nat) : Int) = (k : Int) * (b.val : Int) + (r : Int) := by
    rw [Int.natCast_add, Int.natCast_mul]
  have e := h (a.val : Int) ((k * b.val + r : Nat) : Int) (by omega) (by omega) (by omega) (by omega)
  have e' := congrArg (fun c : Cell => c.row.cur) e
  simp only [block, canon, jn, (row_div (b.val : Int) hr).1, (row_div (b.val : Int) hr).2,
    Int.toNat_natCast] at e'
  rw [difp ⟨ha, hb⟩, difp ⟨ha, hb⟩] at e'
  exact e'

/-- **The conveyor automaton simulates a grouping of every labelled cross rule.**
For `q ≤ 2^k` and `q^5 (3k + 2) < k m`, the automaton `conv` simulates the grouping of
any `q`-state cross rule into rectangles of `k m` by `m` cells, by blocks of side `k m`
and with delay `3 k m`: exactly `k` cells for each target cell. -/
theorem conveyor_runs {k m : Nat} (hk : 0 < k) (hm : 0 < m) (hq : q ≤ 2 ^ k)
    (room : q ^ 5 * (3 * k + 2) + 1 ≤ k * m) (f : Table q q) :
    Runs conv.step (grouped (Nat.mul_pos hk hm) hm (VN f).step)
      ((k * m : Nat) : Int) (3 * (k * m)) := by
  have pos := Nat.mul_pos hk hm
  rw [runs_grouped_iff]
  refine ⟨block k m f, by omega, by omega, block_injective hq f, fun c => ?_⟩
  rw [enc_block hk hm, enc_block hk hm]
  unfold host
  rw [round (tprog k f) (k * m) (bot0 k) (cur0 k c) pos (tprog_ne_mark k f)]
  congr 1
  funext x y
  exact written_eq hk hq f (by rw [tuples_size]; exact room) c x y

#print axioms conveyor_runs
end runs

/-! The states of the conveyor automaton, numbered: `2^8 · 3` stationary parts, three
phases and `60` commands, `138240` states in all. -/
section states

/-- Transport a numbering along a bijection. -/
def codedOf {S T : Type} (a : Coded T) (to : S → T) (back : T → S) (h : ∀ s, back (to s) = s) :
    Coded S :=
  ⟨a.m, fun s => a.enc (to s), fun i => back (a.dec i), fun s => by rw [a.dec_enc, h]⟩

theorem codedOf_full {S T : Type} {a : Coded T} (ha : BlockLower.Full a) (to : S → T)
    (back : T → S) (h : ∀ s, back (to s) = s) (h' : ∀ t, to (back t) = t) :
    BlockLower.Full (codedOf a to back h) := by
  intro i
  show a.enc (to (back (a.dec i))) = i
  rw [h']
  exact ha i

private def bn (b : Bool) : Nat := if b then 1 else 0

private def on : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

private def nb (n : Nat) : Bool := n == 1

private def no (n : Nat) : Option Bool := if n = 0 then none else if n = 1 then some false else some true

private theorem bn_lt (b : Bool) : bn b < 2 := by cases b <;> decide

private theorem on_lt (o : Option Bool) : on o < 3 := by
  rcases o with _ | _ | _ <;> decide

def boolCode : Coded Bool :=
  ⟨2, fun v => ⟨bn v, bn_lt v⟩, fun i => nb i.val, fun v => by cases v <;> rfl⟩

theorem boolCode_full : BlockLower.Full boolCode := by
  have all : ∀ n (h : n < 2), (boolCode.enc (boolCode.dec ⟨n, h⟩)).val = n := by decide
  exact fun i => Fin.ext (all i.val i.isLt)

def optCode : Coded (Option Bool) :=
  ⟨3, fun v => ⟨on v, on_lt v⟩, fun i => no i.val, fun v => by rcases v with _ | _ | _ <;> rfl⟩

theorem optCode_full : BlockLower.Full optCode := by
  have all : ∀ n (h : n < 3), (optCode.enc (optCode.dec ⟨n, h⟩)).val = n := by decide
  exact fun i => Fin.ext (all i.val i.isLt)

/-- The sixty commands. -/
def cmdCode : Coded Cmd :=
  ⟨60, fun c => match c with
      | .idle => 0
      | .mark => 1
      | .load => 2
      | .latch => 3
      | .inj b => ⟨4 + bn b, by have := bn_lt b; omega⟩
      | .cmp c w e s => ⟨6 + (bn c + 2 * (on w + 3 * (on e + 3 * on s))), by
          have := bn_lt c
          have := on_lt w
          have := on_lt e
          have := on_lt s
          omega⟩,
    fun i =>
      if i.val = 0 then .idle else if i.val = 1 then .mark else if i.val = 2 then .load
      else if i.val = 3 then .latch
      else if i.val < 6 then .inj (nb (i.val - 4))
      else .cmp (nb ((i.val - 6) % 2)) (no ((i.val - 6) / 2 % 3)) (no ((i.val - 6) / 6 % 3))
        (no ((i.val - 6) / 18 % 3)),
    fun c => by
      cases c with
      | idle => rfl
      | mark => rfl
      | load => rfl
      | latch => rfl
      | inj b => cases b <;> rfl
      | cmp c w e s =>
        cases c <;> rcases w with _ | _ | _ <;> rcases e with _ | _ | _ <;>
          rcases s with _ | _ | _ <;> rfl⟩

theorem cmdCode_full : BlockLower.Full cmdCode := by
  have all : ∀ n (h : n < 60), (cmdCode.enc (cmdCode.dec ⟨n, h⟩)).val = n := by decide
  exact fun i => Fin.ext (all i.val i.isLt)

def rowCode : Coded Row :=
  codedOf (boolCode.prod (boolCode.prod (boolCode.prod (boolCode.prod (boolCode.prod
      (boolCode.prod (boolCode.prod (boolCode.prod optCode))))))))
    (fun r => (r.bot, r.cur, r.nxt, r.D, r.DW, r.DE, r.U, r.m, r.R))
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2⟩)
    (fun _ => rfl)

/-- The states of the conveyor automaton, numbered. -/
def cellCode : Coded Cell :=
  codedOf (rowCode.prod ((Coded.fin 3).prod cmdCode)) (fun c => (c.row, c.p, c.cmd))
    (fun t => ⟨t.1, t.2.1, t.2.2⟩) (fun _ => rfl)

/-- The conveyor automaton has exactly `138240 = 2^8 · 3 · 3 · 60` states. -/
theorem cell_count : cellCode.m = 2 ^ 8 * 3 * 3 * 60 ∧ cellCode.m = 138240 := ⟨rfl, rfl⟩

theorem cellCode_full : BlockLower.Full cellCode := by
  refine codedOf_full (full_prod ?_ (full_prod (fun _ => rfl) cmdCode_full)) _ _ _ (fun _ => rfl)
  refine codedOf_full ?_ _ _ _ (fun _ => rfl)
  have b := boolCode_full
  exact full_prod b (full_prod b (full_prod b (full_prod b (full_prod b (full_prod b
    (full_prod b (full_prod b optCode_full)))))))

#print axioms cell_count
#print axioms cellCode_full
end states

end CA.Conveyor
