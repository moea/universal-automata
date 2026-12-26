/-
The block checker: a finite computation that proves "this rule simulates that automaton".
1. If every block of the plane has its own evolution, obeying the rule inside and agreeing with its four neighbours along the seams, then together they are the true evolution (whole_eq).
2. The evolutions come from the packed simulator of Grid.lean, one run for each pattern of nearby cells (simulates_of_runs).
-/
import Universal.Grid
namespace CA

/-- The plane cut into W × H blocks; block (i, j) shows ev i j. Local coordinates run from -1 to W and from -1 to H: the block and a frame one cell wide. -/
def whole (W H : Int) (ev : Int → Int → Nat → Int → Int → Bool) (t : Nat) : Config Bool :=
  fun x y => ev (x / W) (y / H) t (x % W) (y % H)

structure Tiling (r : Rule) (W H : Int) (G : Nat) (ev : Int → Int → Nat → Int → Int → Bool) : Prop where
  hW : 0 < W
  hH : 0 < H
  step : ∀ i j t x y, t < G → 0 ≤ x → x < W → 0 ≤ y → y < H →
    ev i j (t + 1) x y = r.next (ev i j t x y) (ev i j t x (y - 1)) (ev i j t (x + 1) y) (ev i j t x (y + 1)) (ev i j t (x - 1) y)
  right : ∀ i j t y, t < G → 0 ≤ y → y < H → ev i j t W y = ev (i + 1) j t 0 y
  left : ∀ i j t y, t < G → 0 ≤ y → y < H → ev i j t (-1) y = ev (i - 1) j t (W - 1) y
  down : ∀ i j t x, t < G → 0 ≤ x → x < W → ev i j t x H = ev i (j + 1) t x 0
  up : ∀ i j t x, t < G → 0 ≤ x → x < W → ev i j t x (-1) = ev i (j - 1) t x (H - 1)

theorem split_succ (x W : Int) (h : 0 < W) :
    (x % W + 1 < W ∧ (x + 1) / W = x / W ∧ (x + 1) % W = x % W + 1) ∨ (x % W + 1 = W ∧ (x + 1) / W = x / W + 1 ∧ (x + 1) % W = 0) := by
  have h0 := Int.emod_nonneg x (Int.ne_of_gt h)
  have h1 := Int.emod_lt_of_pos x h
  have h2 : x % W + W * (x / W) = x := Int.emod_add_mul_ediv x W
  by_cases k : x % W + 1 < W
  · left
    have := (Int.ediv_emod_unique (a := x + 1) (r := x % W + 1) (q := x / W) h).2 ⟨by omega, by omega, k⟩
    exact ⟨k, this.1, this.2⟩
  · right
    have e : W * (x / W + 1) = W * (x / W) + W := by rw [Int.mul_add, Int.mul_one]
    have := (Int.ediv_emod_unique (a := x + 1) (r := 0) (q := x / W + 1) h).2 ⟨by omega, by omega, h⟩
    exact ⟨by omega, this.1, this.2⟩

theorem split_pred (x W : Int) (h : 0 < W) :
    (1 ≤ x % W ∧ (x - 1) / W = x / W ∧ (x - 1) % W = x % W - 1) ∨ (x % W = 0 ∧ (x - 1) / W = x / W - 1 ∧ (x - 1) % W = W - 1) := by
  have h0 := Int.emod_nonneg x (Int.ne_of_gt h)
  have h1 := Int.emod_lt_of_pos x h
  have h2 : x % W + W * (x / W) = x := Int.emod_add_mul_ediv x W
  by_cases k : 1 ≤ x % W
  · left
    have := (Int.ediv_emod_unique (a := x - 1) (r := x % W - 1) (q := x / W) h).2 ⟨by omega, by omega, by omega⟩
    exact ⟨k, this.1, this.2⟩
  · right
    have e : W * (x / W - 1) = W * (x / W) - W := by rw [Int.mul_sub, Int.mul_one]
    have := (Int.ediv_emod_unique (a := x - 1) (r := W - 1) (q := x / W - 1) h).2 ⟨by omega, by omega, by omega⟩
    exact ⟨by omega, this.1, this.2⟩

theorem Tiling.step_whole {r : Rule} {W H : Int} {G : Nat} {ev : Int → Int → Nat → Int → Int → Bool} (p : Tiling r W H G ev) (t : Nat) (ht : t < G) :
    r.ca.step (whole W H ev t) = whole W H ev (t + 1) := by
  funext x y
  have x0 := Int.emod_nonneg x (Int.ne_of_gt p.hW)
  have x1 := Int.emod_lt_of_pos x p.hW
  have y0 := Int.emod_nonneg y (Int.ne_of_gt p.hH)
  have y1 := Int.emod_lt_of_pos y p.hH
  have eR : whole W H ev t (x + 1) y = ev (x / W) (y / H) t (x % W + 1) (y % H) := by
    rcases split_succ x W p.hW with ⟨_, a, b⟩ | ⟨k, a, b⟩ <;> simp only [whole, a, b]
    rw [k, p.right _ _ _ _ ht y0 y1]
  have eL : whole W H ev t (x - 1) y = ev (x / W) (y / H) t (x % W - 1) (y % H) := by
    rcases split_pred x W p.hW with ⟨_, a, b⟩ | ⟨k, a, b⟩ <;> simp only [whole, a, b]
    rw [k, show (0 : Int) - 1 = -1 from rfl, p.left _ _ _ _ ht y0 y1]
  have eD : whole W H ev t x (y + 1) = ev (x / W) (y / H) t (x % W) (y % H + 1) := by
    rcases split_succ y H p.hH with ⟨_, a, b⟩ | ⟨k, a, b⟩ <;> simp only [whole, a, b]
    rw [k, p.down _ _ _ _ ht x0 x1]
  have eU : whole W H ev t x (y - 1) = ev (x / W) (y / H) t (x % W) (y % H - 1) := by
    rcases split_pred y H p.hH with ⟨_, a, b⟩ | ⟨k, a, b⟩ <;> simp only [whole, a, b]
    rw [k, show (0 : Int) - 1 = -1 from rfl, p.up _ _ _ _ ht x0 x1]
  rw [r.step_eq, eR, eL, eD, eU]
  exact (p.step _ _ _ _ _ ht x0 x1 y0 y1).symm

/-- Blocks that agree along their seams evolve together exactly as they do separately. -/
theorem Tiling.whole_eq {r : Rule} {W H : Int} {G : Nat} {ev : Int → Int → Nat → Int → Int → Bool} (p : Tiling r W H G ev) :
    ∀ t, t ≤ G → iter r.ca.step t (whole W H ev 0) = whole W H ev t := by
  have h : ∀ t s, s + t ≤ G → iter r.ca.step t (whole W H ev s) = whole W H ev (s + t) := by
    intro t
    induction t with
    | zero => intro s _; rfl
    | succ t ih =>
      intro s hs
      show iter r.ca.step t (r.ca.step (whole W H ev s)) = _
      rw [p.step_whole s (by omega), ih (s + 1) (by omega)]; congr 1; omega
  intro t ht
  simpa using h t 0 (by omega)

/-! ### Packed runs

A block and its frame are one number: bit (y + 1) * (W + 2) + (x + 1) is the cell in local column x, row y.
A seam is described by what is seen on its two sides: V gives columns -1 and 0 (the seam with the left neighbour), U gives rows -1 and 0 (the seam with the upper one). -/

structure Shape where
  W : Nat
  H : Nat
  /-- the cells of the block, without the frame -/
  inner : Nat
  /-- local columns -1 and 0, rows 0 to H - 1 -/
  vmask : Nat
  /-- local rows -1 and 0, columns 0 to W - 1 -/
  umask : Nat

def Shape.w (b : Shape) : Nat := b.W + 2
def Shape.full (b : Shape) : Nat := 2 ^ (b.w * (b.H + 2)) - 1

/-- the masks contain the cells they should -/
def Shape.ok (b : Shape) : Bool :=
  decide (0 < b.W) && decide (0 < b.H) &&
  (List.range b.H).all (fun y => (List.range b.W).all fun x => b.inner.testBit ((y + 1) * b.w + (x + 1))) &&
  (List.range b.H).all (fun y => b.vmask.testBit ((y + 1) * b.w + 0) && b.vmask.testBit ((y + 1) * b.w + 1)) &&
  (List.range b.W).all (fun x => b.umask.testBit (0 * b.w + (x + 1)) && b.umask.testBit (1 * b.w + (x + 1)))

/-- What the four neighbours show along the seams, at each time. -/
structure Seams where
  left : Nat → Nat
  right : Nat → Nat
  up : Nat → Nat
  down : Nat → Nat

def Shape.frame (b : Shape) (q : Seams) (t : Nat) : Nat :=
  (q.left t ||| q.right t <<< b.W ||| q.up t ||| q.down t <<< (b.H * b.w)) &&& (b.full ^^^ b.inner)

def Shape.next (b : Shape) (r : Rule) (q : Seams) (t s : Nat) : Nat := (r.packedStep b.w b.full s &&& b.inner) ||| b.frame q (t + 1)

/-- both sides of all four seams are as announced -/
def Shape.seamsOk (b : Shape) (q : Seams) (t s : Nat) : Bool :=
  s &&& b.vmask == q.left t && (s >>> b.W) &&& b.vmask == q.right t && s &&& b.umask == q.up t && (s >>> (b.H * b.w)) &&& b.umask == q.down t

/-- n more steps from state s at time t, checking the seams at every time and the final picture at the end -/
def Shape.check (b : Shape) (r : Rule) (q : Seams) (final : Nat) : Nat → Nat → Nat → Bool
  | 0, t, s => b.seamsOk q t s && (s &&& b.inner == final)
  | n + 1, t, s => b.seamsOk q t s && b.check r q final n (t + 1) (b.next r q t s)

def Shape.state (b : Shape) (r : Rule) (q : Seams) (s0 : Nat) : Nat → Nat
  | 0 => s0
  | t + 1 => b.next r q t (b.state r q s0 t)

theorem Shape.check_sound (b : Shape) (r : Rule) (q : Seams) (final s0 : Nat) : ∀ n t, b.check r q final n t (b.state r q s0 t) = true →
    (∀ k, t ≤ k → k ≤ t + n → b.seamsOk q k (b.state r q s0 k) = true) ∧ b.state r q s0 (t + n) &&& b.inner = final := by
  intro n
  induction n with
  | zero =>
    intro t h
    simp only [Shape.check, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨fun k h1 h2 => ?_, h.2⟩
    have : k = t := by omega
    subst this; exact h.1
  | succ n ih =>
    intro t h
    simp only [Shape.check, Bool.and_eq_true] at h
    obtain ⟨g1, g2⟩ := ih (t + 1) h.2
    refine ⟨fun k h1 h2 => ?_, ?_⟩
    · by_cases e : k = t
      · subst e; exact h.1
      · exact g1 k (by omega) (by omega)
    · rw [show t + (n + 1) = t + 1 + n by omega]; exact g2

/-- the cell in local column x, row y -/
def Shape.cell (b : Shape) (s : Nat) (x y : Int) : Bool := cellAt b.w s (x + 1).toNat (y + 1).toNat

/-- p, repeated n times at distance w -/
def rep (p w : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rep p w n ||| p <<< (n * w)

theorem testBit_rep (p w x y : Nat) (h : p.testBit x = true) : ∀ n, y < n → (rep p w n).testBit (y * w + x) = true := by
  intro n
  induction n with
  | zero => intro hy; omega
  | succ n ih =>
    intro hy
    simp only [rep, Nat.testBit_or, Bool.or_eq_true]
    by_cases e : y = n
    · right; subst e; simp only [Nat.testBit_shiftLeft, Nat.le_add_right, decide_true, Bool.true_and, Nat.add_sub_cancel_left]; exact h
    · left; exact ih (by omega)

/-- the block of size W × H, with its masks -/
def Shape.box (W H : Nat) : Shape := ⟨W, H, rep ((2 ^ W - 1) <<< 1) (W + 2) H <<< (W + 2), rep 3 (W + 2) H <<< (W + 2), rep ((2 ^ W - 1) <<< 1) (W + 2) 2⟩

theorem Shape.box_ok (W H : Nat) (hW : 0 < W) (hH : 0 < H) : (Shape.box W H).ok = true := by
  have bit : ∀ x, x < W → ((2 ^ W - 1) <<< 1).testBit (x + 1) = true := by
    intro x hx; simp [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hx]
  have up : ∀ s y x, ((s <<< (W + 2)).testBit ((y + 1) * (W + 2) + x)) = s.testBit (y * (W + 2) + x) := by
    intro s y x
    have : (y + 1) * (W + 2) = y * (W + 2) + (W + 2) := Nat.succ_mul _ _
    simp only [Nat.testBit_shiftLeft, show (y + 1) * (W + 2) + x ≥ W + 2 by omega, decide_true, Bool.true_and]; congr 1; omega
  simp only [Shape.ok, Shape.box, Shape.w, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨decide_eq_true hW, decide_eq_true hH⟩, fun y hy x hx => ?_⟩, fun y hy => ⟨?_, ?_⟩⟩, fun x hx => ⟨?_, ?_⟩⟩
  · rw [up]; exact testBit_rep _ _ _ _ (bit x hx) _ hy
  · rw [up]; exact testBit_rep _ _ _ _ (by decide) _ hy
  · rw [up]; exact testBit_rep _ _ _ _ (by decide) _ hy
  · exact testBit_rep _ _ _ 0 (bit x hx) _ (by omega)
  · exact testBit_rep _ _ _ 1 (bit x hx) _ (by omega)

theorem Shape.ok_inner {b : Shape} (h : b.ok = true) (x y : Nat) (hx : x < b.W) (hy : y < b.H) : b.inner.testBit ((y + 1) * b.w + (x + 1)) = true := by
  simp only [Shape.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.1.1.2 y hy x hx

theorem Shape.ok_v {b : Shape} (h : b.ok = true) (x y : Nat) (hx : x < 2) (hy : y < b.H) : b.vmask.testBit ((y + 1) * b.w + x) = true := by
  simp only [Shape.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.1.2 y hy
  rcases (by omega : x = 0 ∨ x = 1) with e | e <;> subst e
  · exact this.1
  · exact this.2

theorem Shape.ok_u {b : Shape} (h : b.ok = true) (x y : Nat) (hy : y < 2) (hx : x < b.W) : b.umask.testBit (y * b.w + (x + 1)) = true := by
  simp only [Shape.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 x hx
  rcases (by omega : y = 0 ∨ y = 1) with e | e <;> subst e
  · exact this.1
  · exact this.2

theorem Shape.ok_pos {b : Shape} (h : b.ok = true) : 0 < b.W ∧ 0 < b.H := by
  simp only [Shape.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem Shape.lt_full (b : Shape) (x y : Nat) (hx : x < b.w) (hy : y < b.H + 2) : b.full.testBit (y * b.w + x) = true := by
  have h1 : (y + 1) * b.w ≤ (b.H + 2) * b.w := Nat.mul_le_mul_right _ hy
  have h2 : (y + 1) * b.w = y * b.w + b.w := Nat.succ_mul _ _
  have h3 : (b.H + 2) * b.w = b.w * (b.H + 2) := Nat.mul_comm _ _
  simp only [Shape.full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; omega

theorem Shape.frame_inner {b : Shape} (h : b.ok = true) (q : Seams) (t x y : Nat) (hx : x < b.W) (hy : y < b.H) :
    (b.frame q t).testBit ((y + 1) * b.w + (x + 1)) = false := by
  simp only [Shape.frame, Nat.testBit_and, Nat.testBit_xor, b.ok_inner h x y hx hy, b.lt_full (x + 1) (y + 1) (by unfold Shape.w; omega) (by omega)]
  simp

theorem Shape.cell_next {b : Shape} (h : b.ok = true) (r : Rule) (q : Seams) (t s : Nat) (x y : Int) (hx : 0 ≤ x) (hx' : x < b.W) (hy : 0 ≤ y) (hy' : y < b.H) :
    b.cell (b.next r q t s) x y = r.next (b.cell s x y) (b.cell s x (y - 1)) (b.cell s (x + 1) y) (b.cell s x (y + 1)) (b.cell s (x - 1) y) := by
  obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hy
  have hx2 : x < b.W := by omega
  have hy2 : y < b.H := by omega
  have key := r.cellAt_packedStep b.w (b.H + 2) s (x + 1) (y + 1) (by omega) (by unfold Shape.w; omega) (by omega) (by omega)
  have e0 : ((x : Int) + 1).toNat = x + 1 := by omega
  have e1 : ((y : Int) + 1).toNat = y + 1 := by omega
  have e2 : ((y : Int) - 1 + 1).toNat = y + 1 - 1 := by omega
  have e3 : ((x : Int) + 1 + 1).toNat = x + 1 + 1 := by omega
  have e4 : ((y : Int) + 1 + 1).toNat = y + 1 + 1 := by omega
  have e5 : ((x : Int) - 1 + 1).toNat = x + 1 - 1 := by omega
  simp only [Shape.cell, e0, e1, e2, e3, e4, e5]
  rw [← key]
  simp only [cellAt, Shape.next, Nat.testBit_or, Nat.testBit_and, b.ok_inner h x y hx2 hy2, b.frame_inner h q _ x y hx2 hy2, Bool.and_true, Bool.or_false, Shape.full]

/-! ### From runs to a simulation -/

/-- the world as seen from block (i, j) -/
def seen {T : Type} (c : Config T) (i j : Int) : Config T := fun x y => c (i + x) (j + y)

theorem seen_seen {T : Type} (c : Config T) (i j k l : Int) : seen (seen c i j) k l = seen c (i + k) (j + l) := by
  funext x y; simp only [seen, Int.add_assoc]

/-- V c t: the two columns at the left seam of the block that sees c; U c t: the two rows at its upper seam -/
def seams (V U : Config Bool → Nat → Nat) (c : Config Bool) : Seams := ⟨V c, V (seen c 1 0), U c, U (seen c 0 1)⟩

/-- a configuration given by finitely many cells -/
def cfgOf (K : List (Int × Int)) (n : Nat) : Config Bool := fun x y => n.testBit (K.idxOf (x, y))

theorem exists_key (K : List (Int × Int)) (c : Config Bool) : ∃ n, n < 2 ^ K.length ∧ ∀ i j, (i, j) ∈ K → cfgOf K n i j = c i j := by
  induction K with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons p K ih =>
    obtain ⟨n, hn, h⟩ := ih
    refine ⟨2 * n + (c p.1 p.2).toNat, ?_, ?_⟩
    · have : (c p.1 p.2).toNat ≤ 1 := by cases c p.1 p.2 <;> simp
      rw [List.length_cons, Nat.pow_succ]; omega
    · intro i j hij
      by_cases e : p = (i, j)
      · subst e
        simp only [cfgOf, List.idxOf_cons, beq_self_eq_true]
        cases c i j <;> simp [Nat.testBit_zero]
      · have m : (i, j) ∈ K := by
          rcases List.mem_cons.1 hij with q | q
          · exact absurd q.symm e
          · exact q
        have e' : (p == (i, j)) = false := by simpa using e
        rw [← h i j m]
        simp only [cfgOf, List.idxOf_cons, e', Bool.false_eq_true, ite_false]
        rw [Nat.testBit_succ]; congr 1
        cases c p.1 p.2 <;> simp <;> omega

/-- the check for one pattern c of nearby cells -/
def Shape.job (b : Shape) (r : Rule) (P : Bool → Nat) (V U : Config Bool → Nat → Nat) (G : Nat) (now new : Bool) (c : Config Bool) : Bool :=
  b.check r (seams V U c) (P new) G 0 (P now &&& b.inner ||| b.frame (seams V U c) 0)

/-- **The block checker.** P gives the picture of a dead and of a live cell, K the nearby cells that matter.
If every one of the 2 ^ K.length runs passes, the rule simulates the automaton B. -/
theorem simulates_of_runs (r : Rule) (B : Automaton Bool) (b : Shape) (G : Nat) (P : Bool → Nat) (V U : Config Bool → Nat → Nat) (K : List (Int × Int))
    (hb : b.ok = true) (hG : 0 < G) (sq : b.H = b.W)
    (differ : ∃ x y, x < b.W ∧ y < b.H ∧ cellAt b.w (P false) (x + 1) (y + 1) ≠ cellAt b.w (P true) (x + 1) (y + 1))
    (near : ∀ c c' : Config Bool, (∀ i j, (i, j) ∈ K → c i j = c' i j) →
      c 0 0 = c' 0 0 ∧ B.step c 0 0 = B.step c' 0 0 ∧ V c = V c' ∧ V (seen c 1 0) = V (seen c' 1 0) ∧ U c = U c' ∧ U (seen c 0 1) = U (seen c' 0 1))
    (runs : ∀ n, n < 2 ^ K.length → b.job r P V U G (cfgOf K n 0 0) (B.step (cfgOf K n) 0 0) (cfgOf K n) = true) : Simulates r.ca B := by
  obtain ⟨pW, pH⟩ := b.ok_pos hb
  have all : ∀ c : Config Bool, b.job r P V U G (c 0 0) (B.step c 0 0) c = true := by
    intro c
    obtain ⟨n, hn, h⟩ := exists_key K c
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := near _ _ h
    have := runs n hn
    simpa only [Shape.job, seams, a1, a2, a3, a4, a5, a6] using this
  let st : Config Bool → Nat → Nat := fun c => b.state r (seams V U c) (P (c 0 0) &&& b.inner ||| b.frame (seams V U c) 0)
  have good : ∀ c, (∀ t, t ≤ G → b.seamsOk (seams V U c) t (st c t) = true) ∧ st c G &&& b.inner = P (B.step c 0 0) := by
    intro c
    have := b.check_sound r (seams V U c) (P (B.step c 0 0)) (P (c 0 0) &&& b.inner ||| b.frame (seams V U c) 0) G 0 (all c)
    refine ⟨fun t ht => this.1 t (by omega) (by omega), by simpa using this.2⟩
  let ev : Config Bool → Int → Int → Nat → Int → Int → Bool := fun c i j t x y => b.cell (st (seen c i j) t) x y
  -- the two sides of a seam
  have vert : ∀ c t (x y : Nat), t ≤ G → x < 2 → y < b.H → cellAt b.w (st c t) (x + b.W) (y + 1) = cellAt b.w (st (seen c 1 0) t) x (y + 1) := by
    intro c t x y ht hx hy
    have h1 := (good c).1 t ht
    have h2 := (good (seen c 1 0)).1 t ht
    simp only [Shape.seamsOk, Bool.and_eq_true, beq_iff_eq, seams] at h1 h2
    have e := h1.1.1.2.trans h2.1.1.1.symm
    have := congrArg (fun s => s.testBit ((y + 1) * b.w + x)) e
    simp only [Nat.testBit_and, b.ok_v hb x y hx hy, Bool.and_true, Nat.testBit_shiftRight] at this
    unfold cellAt; rw [← this]; congr 1; omega
  have horiz : ∀ c t (x y : Nat), t ≤ G → x < b.W → y < 2 → cellAt b.w (st c t) (x + 1) (y + b.H) = cellAt b.w (st (seen c 0 1) t) (x + 1) y := by
    intro c t x y ht hx hy
    have h1 := (good c).1 t ht
    have h2 := (good (seen c 0 1)).1 t ht
    simp only [Shape.seamsOk, Bool.and_eq_true, beq_iff_eq, seams] at h1 h2
    have e := h1.2.trans h2.1.2.symm
    have := congrArg (fun s => s.testBit (y * b.w + (x + 1))) e
    simp only [Nat.testBit_and, b.ok_u hb x y hy hx, Bool.and_true, Nat.testBit_shiftRight] at this
    unfold cellAt; rw [← this]; congr 1; rw [Nat.add_mul]; omega
  have tiling : ∀ c, Tiling r b.W b.H G (ev c) := by
    intro c
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j t x y _ hx hx' hy hy'
      exact b.cell_next hb r _ t _ x y hx hx' hy hy'
    · intro i j t y ht hy hy'
      obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hy
      have := vert (seen c i j) t 1 y (by omega) (by omega) (by omega)
      rw [seen_seen, Int.add_zero] at this
      simp only [ev, Shape.cell]
      rw [show ((b.W : Int) + 1).toNat = 1 + b.W by omega, show ((y : Int) + 1).toNat = y + 1 by omega, show ((0 : Int) + 1).toNat = 1 by rfl]; exact this
    · intro i j t y ht hy hy'
      obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hy
      have := vert (seen c (i - 1) j) t 0 y (by omega) (by omega) (by omega)
      rw [seen_seen, Int.add_zero, show i - 1 + 1 = i by omega] at this
      simp only [ev, Shape.cell]
      rw [show ((b.W : Int) - 1 + 1).toNat = 0 + b.W by omega, show ((y : Int) + 1).toNat = y + 1 by omega, show ((-1 : Int) + 1).toNat = 0 by rfl]; exact this.symm
    · intro i j t x ht hx hx'
      obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      have := horiz (seen c i j) t x 1 (by omega) (by omega) (by omega)
      rw [seen_seen, Int.add_zero] at this
      simp only [ev, Shape.cell]
      rw [show ((b.H : Int) + 1).toNat = 1 + b.H by omega, show ((x : Int) + 1).toNat = x + 1 by omega, show ((0 : Int) + 1).toNat = 1 by rfl]; exact this
    · intro i j t x ht hx hx'
      obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      have := horiz (seen c i (j - 1)) t x 0 (by omega) (by omega) (by omega)
      rw [seen_seen, Int.add_zero, show j - 1 + 1 = j by omega] at this
      simp only [ev, Shape.cell]
      rw [show ((b.H : Int) - 1 + 1).toNat = 0 + b.H by omega, show ((x : Int) + 1).toNat = x + 1 by omega, show ((-1 : Int) + 1).toNat = 0 by rfl]; exact this.symm
  let φ : Bool → Int → Int → Bool := fun v x y => b.cell (P v) x y
  have inner : ∀ x y : Nat, x < b.W → y < b.H → b.inner.testBit ((y + 1) * b.w + (x + 1)) = true := fun x y hx hy => b.ok_inner hb x y hx hy
  have begins : ∀ c : Config Bool, whole b.W b.H (ev c) 0 = enc b.W φ c := by
    intro c; funext x y
    have x0 := Int.emod_nonneg x (b := b.W) (by omega); have x1 := Int.emod_lt_of_pos x (b := b.W) (by omega)
    have y0 := Int.emod_nonneg y (b := b.H) (by omega); have y1 := Int.emod_lt_of_pos y (b := b.H) (by omega)
    rw [sq] at y0 y1
    simp only [whole, enc, ev, φ, sq]
    generalize x % (b.W : Int) = a at *; generalize y % (b.W : Int) = d at *
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le x0; obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le y0
    have h1 := inner a d (by omega) (by omega)
    have h2 := b.frame_inner hb (seams V U (seen c (x / b.W) (y / b.W))) 0 a d (by omega) (by omega)
    simp only [Shape.cell, st, Shape.state, cellAt, show ((a : Int) + 1).toNat = a + 1 by omega, show ((d : Int) + 1).toNat = d + 1 by omega,
      Nat.testBit_or, Nat.testBit_and, h1, h2, Bool.and_true, Bool.or_false, seen, Int.add_zero]
  have ends : ∀ c : Config Bool, whole b.W b.H (ev c) G = enc b.W φ (B.step c) := by
    intro c; funext x y
    have x0 := Int.emod_nonneg x (b := b.W) (by omega); have x1 := Int.emod_lt_of_pos x (b := b.W) (by omega)
    have y0 := Int.emod_nonneg y (b := b.H) (by omega); have y1 := Int.emod_lt_of_pos y (b := b.H) (by omega)
    rw [sq] at y0 y1
    simp only [whole, enc, ev, φ, sq]
    generalize x % (b.W : Int) = a at *; generalize y % (b.W : Int) = d at *
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le x0; obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le y0
    have h1 := inner a d (by omega) (by omega)
    have h2 := (good (seen c (x / b.W) (y / b.W))).2
    have h3 : B.step (seen c (x / b.W) (y / b.W)) 0 0 = B.step c (x / b.W) (y / b.W) := by simp only [Automaton.step, seen, Int.zero_add]
    rw [h3] at h2
    rw [← h2]
    simp only [Shape.cell, cellAt, show ((a : Int) + 1).toNat = a + 1 by omega, show ((d : Int) + 1).toNat = d + 1 by omega, Nat.testBit_and, h1, Bool.and_true]
  refine ⟨b.W, G, φ, by omega, hG, ?_, ?_⟩
  · intro s t h
    obtain ⟨x, y, hx, hy, ne⟩ := differ
    have := h x y (by omega) (by omega) (by omega) (by omega)
    simp only [φ, Shape.cell, show ((x : Int) + 1).toNat = x + 1 by omega, show ((y : Int) + 1).toNat = y + 1 by omega] at this
    cases s <;> cases t <;> first | rfl | exact absurd this ne | exact absurd this.symm ne
  · intro c
    rw [← begins, (tiling c).whole_eq G (Nat.le_refl _), ends]

#print axioms simulates_of_runs
end CA
