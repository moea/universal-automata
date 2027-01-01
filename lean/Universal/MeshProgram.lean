import Universal.MeshRecord

/-! Programs of the mesh automaton, block by block.

`Trace` is the recursion for the registers of one block in program order. From it follow
the shifts of the two copies, one round of each sort, and then the phases: a program `Does`
a transformation of the array of records. The permutations are row or column sorts by a
stored destination, which is written into the tag and cleared afterwards. -/
namespace CA.Mesh

/-- The dimensions: `k` bits for a state, `τ` rows for the tag, `α` for the address, slots of
`H` rows, `s * s` columns and `R` slots in a column of the block. -/
structure Geo where
  k : Nat
  τ : Nat
  α : Nat
  H : Nat
  s : Nat
  R : Nat

namespace Geo
def W (g : Geo) : Nat := g.s * g.s
def Y (g : Geo) : Nat := g.R * g.H
def kq (g : Geo) : Nat := g.τ + 5 * g.k
def kk (g : Geo) : Nat := g.kq + g.α

structure Ok (g : Geo) : Prop where
  k : 0 < g.k
  s : 0 < g.s
  even : g.s % 2 = 0
  bands : ∃ ρ, g.R = ρ * g.s
  rows : g.R % 2 = 0
  R : 0 < g.R
  room : g.kk + 5 * g.k ≤ g.H
  tagW : g.W ≤ 2 ^ g.τ
  tagR : g.R ≤ 2 ^ g.τ
  addr : g.R * g.W ≤ 2 ^ g.α

theorem Ok.H {g : Geo} (h : g.Ok) : 0 < g.H := by have := h.k; have := h.room; omega
theorem Ok.W {g : Geo} (h : g.Ok) : 0 < g.W := Nat.mul_pos h.s h.s
theorem Ok.Weven {g : Geo} (h : g.Ok) : g.W % 2 = 0 := by show g.s * g.s % 2 = 0; rw [Nat.mul_mod, h.even]
theorem Ok.kkH {g : Geo} (h : g.Ok) : g.kk ≤ g.H := by have := h.room; omega
theorem qk (g : Geo) : g.kq ≤ g.kk := Nat.le_add_right _ _
theorem tq (g : Geo) : g.τ ≤ g.kq := Nat.le_add_right _ _
theorem row_lt {g : Geo} {r i : Nat} (hr : r < g.R) (hi : i < g.H) : r * g.H + i < g.Y := join_lt hr hi
end Geo

/-- The places to which the three permutations send the records. -/
def d1 (s r x : Nat) : Nat := x / s * s + (x % s + r % s) % s
def d2 (s r x : Nat) : Nat := (x / s + r % s) % s * s + x % s
def d3 (s r x : Nat) : Nat := r / s * s + (r % s + x % s) % s

/-- The stationary layer at row `i` of slot `r` in column `x`. `tk` and `tv` are the key and
the value of a table entry. -/
def statOf (g : Geo) (tk tv : Arr Rec) (x r i : Nat) : Stat where
  top := decide (i = 0)
  fT := decide (i < g.τ)
  fK := decide (g.τ ≤ i ∧ i < g.kq)
  fA := decide (g.kq ≤ i ∧ i < g.kk)
  g0 := decide ((i - g.τ) / g.k = 0)
  g1 := decide ((i - g.τ) / g.k = 1)
  g2 := decide ((i - g.τ) / g.k = 2)
  g3 := decide ((i - g.τ) / g.k = 3)
  g4 := decide ((i - g.τ) / g.k = 4)
  isQ := decide (r % 2 = 0)
  xodd := decide (x % 2 = 1)
  xfst := decide (x = 0)
  xlst := decide (x + 1 = g.W)
  rodd := decide (r % 2 = 1)
  rfst := decide (r = 0)
  rlst := decide (r + 1 = g.R)
  t0 := bits g.τ (d1 g.s r x) i
  t1 := bits g.τ (d2 g.s r x) i
  t2 := bits g.τ (d3 g.s r x) i
  ad := bits g.α (rank g.W r x) (i - g.kq)
  tk := tk r x (i - g.τ)
  tv := tv r x (i - g.kk)

theorem statOf_spec (g : Geo) (tk tv : Arr Rec) (x r i : Nat) : RowSpec g.kq g.kk (statOf g tk tv x r i) g.τ i :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The registers of one block in program order. Nothing is assumed of the cells above the
first row and below the last. -/
structure Trace (g : Geo) (tk tv : Arr Rec) (P : Nat → Cmd) (x0 : Int) (σ : Nat → Int → Nat → Dyn) : Prop where
  step : ∀ c (x : Int) y, y < g.Y → ∃ S n s,
    (∀ r x' i, r < g.R → x' < g.W → i < g.H → x = x0 + x' → y = r * g.H + i → S = statOf g tk tv x' r i) ∧
    (0 < y → n = σ (c + 1) x (y - 1)) ∧ (y + 1 < g.Y → s = σ (c - 1) x (y + 1)) ∧
    σ (c + 1) x y = exec (P c) S (σ c x y) (σ c (x - 1) y) (σ c (x + 1) y) n s

/-- The program contains `l` from command `c` on. -/
def Seg (P : Nat → Cmd) (c : Nat) (l : List Cmd) : Prop := ∀ j (h : j < l.length), P (c + j) = l[j]

theorem Seg.left {P c l l'} (h : Seg P c (l ++ l')) : Seg P c l := fun j hj => by
  rw [h j (by rw [List.length_append]; omega), List.getElem_append_left hj]

theorem Seg.right {P c l l'} (h : Seg P c (l ++ l')) : Seg P (c + l.length) l' := fun j hj => by
  rw [Nat.add_assoc, h (l.length + j) (by rw [List.length_append]; omega), List.getElem_append_right (by omega)]
  congr 1; omega

theorem Seg.one {P c a} (h : Seg P c [a]) : P c = a := h 0 Nat.zero_lt_one

theorem Seg.rep {P c n a} (h : Seg P c (List.replicate n a)) {j : Nat} (hj : j < n) : P (c + j) = a := by
  rw [h j (by rw [List.length_replicate]; exact hj), List.getElem_replicate]

/-- Commands that do not touch the records. -/
def Cmd.quiet : Cmd → Bool
  | .nop | .ldst | .ldr | .shd | .shu | .upd => true
  | _ => false

theorem exec_quiet {a : Cmd} (h : a.quiet = true) (S : Stat) (c w e n s : Dyn) : (exec a S c w e n s).bit = c.bit := by
  cases a <;> first | rfl | simp [Cmd.quiet] at h

theorem exec_st {a : Cmd} (h : a ≠ .upd) (S : Stat) (c w e n s : Dyn) : (exec a S c w e n s).st = c.st := by
  cases a <;> first | rfl | exact absurd rfl h

section block
variable {g : Geo} {tk tv : Arr Rec} {P : Nat → Cmd} {x0 : Int} {σ : Nat → Int → Nat → Dyn}

theorem Trace.quiet (T : Trace g tk tv P x0 σ) {c n : Nat} (h : ∀ j, j < n → (P (c + j)).quiet = true) (x : Int)
    {y : Nat} (hy : y < g.Y) : (σ (c + n) x y).bit = (σ c x y).bit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨S, a, b, _, _, _, e⟩ := T.step (c + n) x y hy
    rw [← Nat.add_assoc, e, exec_quiet (h n (by omega)), ih fun j hj => h j (by omega)]

/-- The copy `D` moves down one row per command. -/
theorem Trace.down (T : Trace g tk tv P x0 σ) {c n : Nat} {x : Int} {f : Nat → Bool}
    (load : ∀ y, y < g.Y → (σ c x y).D = f y) (h : ∀ j, j < n → P (c + j) = .shd) :
    ∀ j, j ≤ n → ∀ y, y < g.Y → j ≤ y → (σ (c + j) x y).D = f (y - j) := by
  intro j
  induction j with
  | zero => intro _ y hy _; exact load y hy
  | succ j ih =>
    intro hj y hy l
    obtain ⟨S, a, b, _, up, _, e⟩ := T.step (c + j) x y hy
    obtain ⟨S', a', b', _, _, _, e'⟩ := T.step (c + j) x (y - 1) (by omega)
    rw [← Nat.add_assoc, e, h j (by omega)]
    show a.E = _
    rw [up (by omega), e', h j (by omega)]
    show (σ (c + j) x (y - 1)).D = _
    rw [ih (by omega) (y - 1) (by omega) (by omega)]
    congr 1; omega

/-- The copy `U` moves up one row in two commands. -/
theorem Trace.up (T : Trace g tk tv P x0 σ) {c n : Nat} {x : Int} {f : Nat → Bool}
    (load : ∀ y, y < g.Y → (σ c x y).U = f y) (load' : ∀ y, y < g.Y → (σ (c + 1) x y).U = f y)
    (h : ∀ j, j < n → P (c + 1 + j) = .shu) :
    ∀ j, j ≤ n + 1 → ∀ y, y + j / 2 < g.Y → (σ (c + j) x y).U = f (y + j / 2) := by
  have both : ∀ j, (j ≤ n + 1 → ∀ y, y + j / 2 < g.Y → (σ (c + j) x y).U = f (y + j / 2)) ∧
      (j + 1 ≤ n + 1 → ∀ y, y + (j + 1) / 2 < g.Y → (σ (c + (j + 1)) x y).U = f (y + (j + 1) / 2)) := by
    intro j
    induction j with
    | zero => exact ⟨fun _ y hy => load y (by omega), fun _ y hy => load' y (by omega)⟩
    | succ j ih =>
      refine ⟨ih.2, fun hj y hy => ?_⟩
      obtain ⟨S, a, b, _, _, dn, e⟩ := T.step (c + 1 + j) x y (by omega)
      rw [show c + (j + 1 + 1) = c + 1 + j + 1 by omega, e, h j (by omega)]
      show b.U = _
      rw [dn (by omega), show c + 1 + j - 1 = c + j by omega, ih.1 (by omega) (y + 1) (by omega)]
      congr 1; omega
  exact fun j => (both j).1

/-- After `ldr` and the two shifts a slot sees the records of its two neighbours. -/
theorem Trace.copies (T : Trace g tk tv P x0 σ) (hH : 0 < g.H) {c : Nat} (x : Int) (h0 : P c = .ldr)
    (h1 : ∀ j, j < g.H → P (c + 1 + j) = .shd) (h2 : ∀ j, j < 2 * g.H → P (c + 1 + g.H + j) = .shu) :
    (∀ y, y < g.Y → (σ (c + 1 + 3 * g.H) x y).bit = (σ c x y).bit) ∧
    (∀ y, y < g.Y → g.H ≤ y → (σ (c + 1 + 3 * g.H) x y).D = (σ c x (y - g.H)).bit) ∧
    (∀ y, y + g.H < g.Y → (σ (c + 1 + 3 * g.H) x y).U = (σ c x (y + g.H)).bit) := by
  have start : ∀ y, y < g.Y → (σ (c + 1) x y).D = (σ c x y).bit ∧ (σ (c + 1) x y).U = (σ c x y).bit := by
    intro y hy
    obtain ⟨S, a, b, _, _, _, e⟩ := T.step c x y hy
    rw [e, h0]; exact ⟨rfl, rfl⟩
  have U1 : ∀ j, j ≤ g.H → ∀ y, y < g.Y → (σ (c + 1 + j) x y).U = (σ c x y).bit := by
    intro j
    induction j with
    | zero => intro _ y hy; exact (start y hy).2
    | succ j ih =>
      intro hj y hy
      obtain ⟨S, a, b, _, _, _, e⟩ := T.step (c + 1 + j) x y hy
      rw [← Nat.add_assoc, e, h1 j (by omega)]
      exact ih (by omega) y hy
  refine ⟨fun y hy => ?_, fun y hy l => ?_, fun y hy => ?_⟩
  · have := T.quiet (c := c) (n := 1 + 3 * g.H) (fun j hj => by
      by_cases a : j = 0
      · subst a; rw [Nat.add_zero, h0]; rfl
      · by_cases b : j ≤ g.H
        · rw [show c + j = c + 1 + (j - 1) by omega, h1 _ (by omega)]; rfl
        · rw [show c + j = c + 1 + g.H + (j - 1 - g.H) by omega, h2 _ (by omega)]; rfl) x hy
    rw [← this, show c + 1 + 3 * g.H = c + (1 + 3 * g.H) by omega]
  · have d := T.down (c := c + 1) (n := g.H) (f := fun y => (σ c x y).bit) (fun y hy => (start y hy).1) h1 g.H
      (Nat.le_refl _) y hy l
    have keep : ∀ j, j ≤ 2 * g.H → (σ (c + 1 + g.H + j) x y).D = (σ (c + 1 + g.H) x y).D := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        obtain ⟨S, a, b, _, _, _, e⟩ := T.step (c + 1 + g.H + j) x y hy
        rw [← Nat.add_assoc, e, h2 j (by omega)]
        exact ih (by omega)
    rw [show c + 1 + 3 * g.H = c + 1 + g.H + 2 * g.H by omega, keep _ (Nat.le_refl _), d]
  · have u := T.up (c := c + g.H) (n := 2 * g.H) (x := x) (f := fun y => (σ c x y).bit)
      (fun y hy => by rw [show c + g.H = c + 1 + (g.H - 1) by omega]; exact U1 _ (by omega) y hy)
      (fun y hy => by rw [show c + g.H + 1 = c + 1 + g.H by omega]; exact U1 _ (Nat.le_refl _) y hy)
      (fun j hj => by rw [show c + g.H + 1 + j = c + 1 + g.H + j by omega]; exact h2 j hj)
      (2 * g.H + 1) (Nat.le_refl _) y (by omega)
    rw [show c + 1 + 3 * g.H = c + g.H + (2 * g.H + 1) by omega, u]
    show (σ c x (y + (2 * g.H + 1) / 2)).bit = _
    rw [show (2 * g.H + 1) / 2 = g.H by omega]

/-- The array of records held by the block before command `c`. -/
def Rep (g : Geo) (x0 : Int) (σ : Nat → Int → Nat → Dyn) (c : Nat) (M : Arr Rec) : Prop :=
  ∀ r x i, r < g.R → x < g.W → i < g.H → (σ c (x0 + x) (r * g.H + i)).bit = M r x i

theorem kept_congr {kq kk H : Nat} (h1 : kq ≤ H) (h2 : kk ≤ H) {orf : Bool} {m o a b m' o' a' b' : Rec}
    (hm : ∀ i, i < H → m i = m' i) (ho : ∀ i, i < H → o i = o' i) (ha : ∀ i, i < H → a i = a' i)
    (hb : ∀ i, i < H → b i = b' i) {i : Nat} (hi : i < H) : kept kq kk orf m o a b i = kept kq kk orf m' o' a' b' i := by
  unfold kept
  rw [hm i hi, ho i hi, num_congr (n := kq) fun i hi => ha i (by omega), num_congr (n := kq) fun i hi => hb i (by omega),
    num_congr (n := kk) fun i hi => ha i (by omega), num_congr (n := kk) fun i hi => hb i (by omega)]

/-- Compare and exchange in one slot, with a partner whose record is `O`. -/
theorem Trace.slot (T : Trace g tk tv P x0 σ) (ok : g.Ok) {c : Nat} {M : Arr Rec} (hM : Rep g x0 σ c M) {r x : Nat}
    (hr : r < g.R) (hx : x < g.W) {orf act first : Bool} {oth : Nat → Bool} {O : Rec}
    (cmd : ∀ i, i < g.H → ∀ n s, exec (P c) (statOf g tk tv x r i) (σ c (x0 + x) (r * g.H + i))
        (σ c (x0 + x - 1) (r * g.H + i)) (σ c (x0 + x + 1) (r * g.H + i)) n s =
      ce (statOf g tk tv x r i) orf act first (oth i) (σ c (x0 + x) (r * g.H + i)) n)
    (hO : act = true → ∀ i, i < g.H → oth i = O i) {i : Nat} (hi : i < g.H) :
    (σ (c + 1) (x0 + x) (r * g.H + i)).bit = if act then
      kept g.kq g.kk orf (M r x) O (if first then M r x else O) (if first then O else M r x) i else M r x i := by
  have all : ∀ i, ∃ n, i < g.H → (∀ j, i = j + 1 → n = σ (c + 1) (x0 + x) (r * g.H + j)) ∧
      σ (c + 1) (x0 + x) (r * g.H + i) = ce (statOf g tk tv x r i) orf act first (oth i) (σ c (x0 + x) (r * g.H + i)) n := by
    intro i
    by_cases hi : i < g.H
    · obtain ⟨S, n, s, hS, up, _, e⟩ := T.step c (x0 + x) (r * g.H + i) (Geo.row_lt hr hi)
      refine ⟨n, fun _ => ⟨fun j hj => ?_, ?_⟩⟩
      · rw [up (by omega)]; congr 1; omega
      · rw [e, hS r x i hr hx hi rfl rfl]; exact cmd i hi n s
    · exact ⟨σ 0 0 0, fun h => absurd h hi⟩
  have rip := ripple (H := g.H) (τ := g.τ) g.tq g.qk (S := fun i => statOf g tk tv x r i)
    (c := fun i => σ c (x0 + x) (r * g.H + i)) (c' := fun i => σ (c + 1) (x0 + x) (r * g.H + i))
    (n := fun i => Classical.choose (all i)) (oth := oth) orf act first (fun i _ => statOf_spec g tk tv x r i)
    (fun i hi => (Classical.choose_spec (all (i + 1)) hi).1 i rfl) (fun i hi => (Classical.choose_spec (all i) hi).2) i hi
  rw [rip]
  have m := fun i hi => hM r x i hr hx hi
  cases ha : act
  · rw [ifn (by decide), ifn (by decide)]; exact m i hi
  · rw [ifp rfl, ifp rfl]
    have o := hO ha
    have qH : g.kq ≤ g.H := Nat.le_trans g.qk ok.kkH
    cases first
    · exact kept_congr qH ok.kkH m o o m hi
    · exact kept_congr qH ok.kkH m o m o hi

/-! ### One round -/

def odd (t : Nat) : Bool := decide (t % 2 = 1)

/-- A merging round on all rows: every record takes over the value of a partner with its key. -/
def hmerge (g : Geo) (t : Nat) (M : Arr Rec) : Arr Rec := fun r x =>
  if x % 2 = t % 2 then (if x + 1 < g.W then mg g.kq g.kk (M r x) (M r (x + 1)) else M r x)
  else (if x = 0 then M r x else mg g.kq g.kk (M r x) (M r (x - 1)))

def vmerge (g : Geo) (t : Nat) (M : Arr Rec) : Arr Rec := fun r x =>
  if r % 2 = t % 2 then (if r + 1 < g.R then mg g.kq g.kk (M r x) (M (r + 1) x) else M r x)
  else (if r = 0 then M r x else mg g.kq g.kk (M r x) (M (r - 1) x))

private theorem parity (x t : Nat) : (decide (x % 2 = 1) == odd t) = decide (x % 2 = t % 2) := by
  unfold odd
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, decide_eq_decide]
  omega

/-- The two outcomes of a horizontal comparison, for an arbitrary treatment of values. -/
private theorem hce_step (T : Trace g tk tv P x0 σ) (ok : g.Ok) {c t : Nat} {sn orf : Bool} (h : P c = .hce (odd t) sn orf)
    {M : Arr Rec} (hM : Rep g x0 σ c M) {r x i : Nat} (hr : r < g.R) (hx : x < g.W) (hi : i < g.H) :
    (σ (c + 1) (x0 + x) (r * g.H + i)).bit =
      if x % 2 = t % 2 then
        (if x + 1 < g.W then
          (if sn = true ∧ r % 2 = 1 then kept g.kq g.kk orf (M r x) (M r (x + 1)) (M r (x + 1)) (M r x) i
            else kept g.kq g.kk orf (M r x) (M r (x + 1)) (M r x) (M r (x + 1)) i) else M r x i)
      else (if x = 0 then M r x i else
          (if sn = true ∧ r % 2 = 1 then kept g.kq g.kk orf (M r x) (M r (x - 1)) (M r x) (M r (x - 1)) i
            else kept g.kq g.kk orf (M r x) (M r (x - 1)) (M r (x - 1)) (M r x) i)) := by
  have l : ∀ i, (statOf g tk tv x r i).left (odd t) = decide (x % 2 = t % 2 ∧ x + 1 < g.W) := by
    intro i
    show ((decide (x % 2 = 1) == odd t) && !decide (x + 1 = g.W)) = _
    rw [parity, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  have rr : ∀ i, (statOf g tk tv x r i).right (odd t) = decide (x % 2 ≠ t % 2 ∧ x ≠ 0) := by
    intro i
    show ((decide (x % 2 = 1) != odd t) && !decide (x = 0)) = _
    rw [bne, parity, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  have snr : ∀ i, (sn && (statOf g tk tv x r i).rodd) = decide (sn = true ∧ r % 2 = 1) := by
    intro i
    show (sn && decide (r % 2 = 1)) = _
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  have e1 : x0 + ((x : Nat) : Int) + 1 = x0 + ((x + 1 : Nat) : Int) := by omega
  generalize hL : decide (x % 2 = t % 2 ∧ x + 1 < g.W) = L at l
  generalize hN : decide (x % 2 ≠ t % 2 ∧ x ≠ 0) = N at rr
  generalize hD : decide (sn = true ∧ r % 2 = 1) = D at snr
  have key := T.slot ok hM hr hx (orf := orf) (act := L || N) (first := L != D)
    (oth := fun i => if L then (σ c (x0 + x + 1) (r * g.H + i)).bit else (σ c (x0 + x - 1) (r * g.H + i)).bit)
    (O := if L then M r (x + 1) else M r (x - 1)) (fun i _ n s => by
      rw [h]
      show ce _ orf (Stat.left _ _ || Stat.right _ _) (Stat.left _ _ != (sn && _)) (if Stat.left _ _ = true then _ else _) _ _ = _
      rw [l, rr, snr]) (fun ha i hi => by
      cases L
      · have hN' : N = true := by simpa using ha
        rw [hN'] at hN
        have := of_decide_eq_true hN
        rw [ifn (by decide), ifn (by decide), show x0 + ((x : Nat) : Int) - 1 = x0 + ((x - 1 : Nat) : Int) by omega]
        exact hM r (x - 1) i hr (by omega) hi
      · have := of_decide_eq_true hL
        rw [ifp rfl, ifp rfl, e1]
        exact hM r (x + 1) i hr this.2 hi) hi
  rw [key]
  by_cases p : x % 2 = t % 2
  · have hN' : N = false := by rw [← hN]; exact decide_eq_false fun z => z.1 p
    subst hN'
    rw [ifp p]
    by_cases q : x + 1 < g.W
    · have hL' : L = true := by rw [← hL]; exact decide_eq_true ⟨p, q⟩
      subst hL'
      rw [ifp q, ifp rfl]
      by_cases d : sn = true ∧ r % 2 = 1
      · rw [ifp d, ← hD, decide_eq_true d]; rfl
      · rw [ifn d, ← hD, decide_eq_false d]; rfl
    · have hL' : L = false := by rw [← hL]; exact decide_eq_false fun z => q z.2
      subst hL'
      rw [ifn q]; rfl
  · have hL' : L = false := by rw [← hL]; exact decide_eq_false fun z => p z.1
    subst hL'
    rw [ifn p]
    by_cases q : x = 0
    · have hN' : N = false := by rw [← hN]; exact decide_eq_false fun z => z.2 q
      subst hN'
      rw [ifp q]; rfl
    · have hN' : N = true := by rw [← hN]; exact decide_eq_true ⟨p, q⟩
      subst hN'
      rw [ifn q]
      by_cases d : sn = true ∧ r % 2 = 1
      · rw [ifp d, ← hD, decide_eq_true d]; rfl
      · rw [ifn d, ← hD, decide_eq_false d]; rfl

theorem hce_sort (T : Trace g tk tv P x0 σ) (ok : g.Ok) {c t : Nat} {sn : Bool} (h : P c = .hce (odd t) sn false)
    {M : Arr Rec} (hM : Rep g x0 σ c M) : Rep g x0 σ (c + 1) (hstep (num g.kk) g.W sn t M) := by
  intro r x i hr hx hi
  rw [hce_step T ok h hM hr hx hi]
  simp only [kept_first, kept_second, hstep]
  split <;> split <;> first | rfl | (split <;> rfl)

/-- Neighbours in snake order carry increasing keys. -/
def Snake (g : Geo) (M : Arr Rec) : Prop := ∀ r x r' x', r < g.R → x < g.W → r' < g.R → x' < g.W →
  rank g.W r x ≤ rank g.W r' x' → num g.kk (M r x) ≤ num g.kk (M r' x')

theorem hce_merge (T : Trace g tk tv P x0 σ) (ok : g.Ok) {c t : Nat} (h : P c = .hce (odd t) true true)
    {M : Arr Rec} (hM : Rep g x0 σ c M) (sorted : Snake g M) : Rep g x0 σ (c + 1) (hmerge g t M) := by
  intro r x i hr hx hi
  rw [hce_step T ok h hM hr hx hi]
  unfold hmerge
  by_cases p : x % 2 = t % 2
  · rw [ifp p, ifp p]
    by_cases q : x + 1 < g.W
    · rw [ifp q, ifp q]
      by_cases d : true = true ∧ r % 2 = 1
      · rw [ifp d, kept_merge_second]
        refine sorted _ _ _ _ hr q hr hx ?_
        unfold rank pos; rw [ifp d, ifp d]; omega
      · rw [ifn d, kept_merge_first]
        refine sorted _ _ _ _ hr hx hr q ?_
        unfold rank pos; rw [ifn d, ifn d]; omega
    · rw [ifn q, ifn q]
  · rw [ifn p, ifn p]
    by_cases q : x = 0
    · rw [ifp q, ifp q]
    · rw [ifn q, ifn q]
      by_cases d : true = true ∧ r % 2 = 1
      · rw [ifp d, kept_merge_first]
        refine sorted _ _ _ _ hr hx hr (by omega) ?_
        unfold rank pos; rw [ifp d, ifp d]; omega
      · rw [ifn d, kept_merge_second]
        refine sorted _ _ _ _ hr (by omega) hr hx ?_
        unfold rank pos; rw [ifn d, ifn d]; omega

/-- One round on the columns: copy the records, move the copies by one slot, compare. -/
def vround (g : Geo) (orf : Bool) (t : Nat) : List Cmd :=
  .ldr :: (List.replicate g.H .shd ++ (List.replicate (2 * g.H) .shu ++ [.vce (odd t) orf]))

theorem vround_length (g : Geo) (orf : Bool) (t : Nat) : (vround g orf t).length = 3 * g.H + 2 := by
  simp only [vround, List.length_cons, List.length_append, List.length_replicate, List.length_nil]; omega

private theorem vce_step (T : Trace g tk tv P x0 σ) (ok : g.Ok) {c t : Nat} {orf : Bool} (h : Seg P c (vround g orf t))
    {M : Arr Rec} (hM : Rep g x0 σ c M) {r x i : Nat} (hr : r < g.R) (hx : x < g.W) (hi : i < g.H) :
    (σ (c + (3 * g.H + 2)) (x0 + x) (r * g.H + i)).bit =
      if r % 2 = t % 2 then
        (if r + 1 < g.R then kept g.kq g.kk orf (M r x) (M (r + 1) x) (M r x) (M (r + 1) x) i else M r x i)
      else (if r = 0 then M r x i else kept g.kq g.kk orf (M r x) (M (r - 1) x) (M (r - 1) x) (M r x) i) := by
  have s1 : Seg P c ([Cmd.ldr] ++ (List.replicate g.H .shd ++ (List.replicate (2 * g.H) .shu ++ [.vce (odd t) orf]))) := h
  have s2 := s1.right
  have s3 := s2.right
  have s4 := s3.right
  simp only [List.length_cons, List.length_nil, List.length_replicate] at s2 s3 s4
  have cp := fun x => T.copies ok.H (c := c) x s1.left.one (fun j hj => s2.left.rep hj) (fun j hj => s3.left.rep hj)
  have hc : P (c + 1 + 3 * g.H) = .vce (odd t) orf := by
    have := s4.one
    rw [← this]; congr 1; omega
  have hM' : Rep g x0 σ (c + 1 + 3 * g.H) M := fun r x i hr hx hi => by
    rw [(cp _).1 _ (Geo.row_lt hr hi)]; exact hM r x i hr hx hi
  have l : ∀ i, (statOf g tk tv x r i).upper (odd t) = decide (r % 2 = t % 2 ∧ r + 1 < g.R) := by
    intro i
    show ((decide (r % 2 = 1) == odd t) && !decide (r + 1 = g.R)) = _
    rw [parity, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  have rr : ∀ i, (statOf g tk tv x r i).lower (odd t) = decide (r % 2 ≠ t % 2 ∧ r ≠ 0) := by
    intro i
    show ((decide (r % 2 = 1) != odd t) && !decide (r = 0)) = _
    rw [bne, parity, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  generalize hL : decide (r % 2 = t % 2 ∧ r + 1 < g.R) = L at l
  generalize hN : decide (r % 2 ≠ t % 2 ∧ r ≠ 0) = N at rr
  have key := T.slot ok hM' hr hx (orf := orf) (act := L || N) (first := L)
    (oth := fun i => if L then (σ (c + 1 + 3 * g.H) (x0 + x) (r * g.H + i)).U else (σ (c + 1 + 3 * g.H) (x0 + x) (r * g.H + i)).D)
    (O := if L then M (r + 1) x else M (r - 1) x) (fun i _ n s => by
      rw [hc]
      show ce _ orf (Stat.upper _ _ || Stat.lower _ _) (Stat.upper _ _) (if Stat.upper _ _ = true then _ else _) _ _ = _
      rw [l, rr]) (fun ha i hi => by
      cases L
      · have hN' : N = true := by simpa using ha
        rw [hN'] at hN
        have := of_decide_eq_true hN
        have e : r * g.H = (r - 1) * g.H + g.H := by rw [← Nat.succ_mul]; congr 1; omega
        rw [ifn (by decide), ifn (by decide), (cp _).2.1 _ (Geo.row_lt hr hi) (by omega),
          show r * g.H + i - g.H = (r - 1) * g.H + i by omega]
        exact hM (r - 1) x i (by omega) hx hi
      · have := of_decide_eq_true hL
        have e : (r + 1) * g.H = r * g.H + g.H := Nat.succ_mul _ _
        have b := Geo.row_lt (g := g) this.2 hi
        rw [ifp rfl, ifp rfl, (cp _).2.2 _ (by omega), show r * g.H + i + g.H = (r + 1) * g.H + i by omega]
        exact hM (r + 1) x i this.2 hx hi) hi
  rw [show c + (3 * g.H + 2) = c + 1 + 3 * g.H + 1 by omega, key]
  by_cases p : r % 2 = t % 2
  · have hN' : N = false := by rw [← hN]; exact decide_eq_false fun z => z.1 p
    subst hN'
    rw [ifp p]
    by_cases q : r + 1 < g.R
    · have hL' : L = true := by rw [← hL]; exact decide_eq_true ⟨p, q⟩
      subst hL'
      rw [ifp q]; rfl
    · have hL' : L = false := by rw [← hL]; exact decide_eq_false fun z => q z.2
      subst hL'
      rw [ifn q]; rfl
  · have hL' : L = false := by rw [← hL]; exact decide_eq_false fun z => p z.1
    subst hL'
    rw [ifn p]
    by_cases q : r = 0
    · have hN' : N = false := by rw [← hN]; exact decide_eq_false fun z => z.2 q
      subst hN'
      rw [ifp q]; rfl
    · have hN' : N = true := by rw [← hN]; exact decide_eq_true ⟨p, q⟩
      subst hN'
      rw [ifn q]; rfl

theorem vce_sort (T : Trace g tk tv P x0 σ) (ok : g.Ok) {c t : Nat} (h : Seg P c (vround g false t))
    {M : Arr Rec} (hM : Rep g x0 σ c M) : Rep g x0 σ (c + (3 * g.H + 2)) (vstep (num g.kk) g.R t M) := by
  intro r x i hr hx hi
  rw [vce_step T ok h hM hr hx hi]
  simp only [kept_first, kept_second, vstep, round]
  split <;> split <;> rfl

theorem vce_merge (T : Trace g tk tv P x0 σ) (ok : g.Ok) {c t : Nat} (h : Seg P c (vround g true t))
    {M : Arr Rec} (hM : Rep g x0 σ c M) (sorted : Snake g M) : Rep g x0 σ (c + (3 * g.H + 2)) (vmerge g t M) := by
  intro r x i hr hx hi
  rw [vce_step T ok h hM hr hx hi]
  have below : ∀ r, r + 1 < g.R → num g.kk (M r x) ≤ num g.kk (M (r + 1) x) := fun r hr => by
    refine sorted _ _ _ _ (by omega) hx hr hx ?_
    have h1 := pos_lt (sn := true) (r := r) hx
    unfold rank
    rw [Nat.succ_mul]; omega
  unfold vmerge
  by_cases p : r % 2 = t % 2
  · rw [ifp p, ifp p]
    by_cases q : r + 1 < g.R
    · rw [ifp q, ifp q, kept_merge_first (below r q)]
    · rw [ifn q, ifn q]
  · rw [ifn p, ifn p]
    by_cases q : r = 0
    · rw [ifp q, ifp q]
    · rw [ifn q, ifn q, kept_merge_second]
      have := below (r - 1) (by omega)
      rwa [show r - 1 + 1 = r by omega] at this

#print axioms hce_merge
#print axioms vce_sort
end block
end CA.Mesh
