import Universal.MeshLoad

/-! One round of the mesh automaton is one step of the cross rule on every group.

The program loads the records, runs the batch of lookups and writes the values back into the
state bits. All registers are then cleared, so the plane is again the code of a target
configuration. -/
namespace CA.Mesh
open Conveyor (tuples tuples_size eq_of_bits)
open BlockLower (Table)

section program
variable {g : Geo} {tk tv : Arr Rec}

theorem snake_of_num {M N : Arr Rec} (h : ∀ r x, num g.kk (N r x) = num g.kk (M r x)) (s : Snake g M) : Snake g N :=
  fun r x r' x' hr hx hr' hx' l => by rw [h, h]; exact s r x r' x' hr hx hr' hx' l

theorem hp_merge (ok : g.Ok) {P : Nat → Cmd} {x0 : Int} {σ : Nat → Int → Nat → Dyn} (T : Trace g tk tv P x0 σ) {c : Nat}
    {M : Arr Rec} (rep : Rep g x0 σ c M) (s : Snake g M) : ∀ n, Seg P c (hp true true n) → Rep g x0 σ (c + n) (hms g M n) := by
  intro n
  induction n with
  | zero => intro _; exact rep
  | succ n ih =>
    intro sg
    have one := sg.right.one
    rw [hp_length] at one
    exact hce_merge T ok one (ih sg.left) (snake_of_num (fun r x => hms_num M n r x (Nat.le_refl _)) s)

theorem vp_merge (ok : g.Ok) {P : Nat → Cmd} {x0 : Int} {σ : Nat → Int → Nat → Dyn} (T : Trace g tk tv P x0 σ) {c : Nat}
    {M : Arr Rec} (rep : Rep g x0 σ c M) (s : Snake g M) : ∀ n, Seg P c (vp g true n) →
      Rep g x0 σ (c + n * (3 * g.H + 2)) (vms g M n) := by
  intro n
  induction n with
  | zero => intro _; rw [Nat.zero_mul]; exact rep
  | succ n ih =>
    intro sg
    have next := sg.right
    rw [vp_length] at next
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact vce_merge T ok next (ih sg.left) (snake_of_num (fun r x => vms_num M n r x (Nat.le_refl _)) s)

def floodP (g : Geo) : List Cmd :=
  hp true true (g.W + 2) ++ (vp g true (g.R + 2) ++ (hp true true (g.W + 2) ++ vp g true (g.R + 2)))

def midP (g : Geo) : List Cmd := sortP g ++ (floodP g ++ ([.clrK] ++ sortP g))

theorem floodP_length (g : Geo) : (floodP g).length = 2 * (g.W + 2) + 2 * ((g.R + 2) * (3 * g.H + 2)) := by
  simp only [floodP, List.length_append, hp_length, vp_length]; omega

theorem clrK_step {P : Nat → Cmd} {x0 : Int} {σ : Nat → Int → Nat → Dyn} (T : Trace g tk tv P x0 σ) {c : Nat}
    (h : P c = .clrK) {M : Arr Rec} (rep : Rep g x0 σ c M) : Rep g x0 σ (c + 1) (clrK g M) := by
  intro r x i hr hx hi
  obtain ⟨S, n, s, hS, _, _, e⟩ := T.step c (x0 + x) (r * g.H + i) (Geo.row_lt hr hi)
  rw [e, h, hS r x i hr hx hi rfl rfl]
  show (if decide (g.τ ≤ i ∧ i < g.kq) = true then false else (σ c (x0 + x) (r * g.H + i)).bit) = _
  rw [rep r x i hr hx hi]
  unfold clrK
  by_cases l : g.τ ≤ i ∧ i < g.kq
  · rw [ifp (decide_eq_true l), ifp l]
  · rw [ifn (by rw [decide_eq_false l]; decide), ifn l]

/-- The middle part of the program is one batch of lookups. -/
theorem mid_rep (ok : g.Ok) {P : Nat → Cmd} {x0 : Int} {σ : Nat → Int → Nat → Dyn} (T : Trace g tk tv P x0 σ) {c : Nat}
    {M : Arr Rec} (sg : Seg P c (midP g)) (t : TF g M) (rep : Rep g x0 σ c M) :
    Rep g x0 σ (c + (midP g).length) (batch g M) := by
  obtain ⟨t1, r1⟩ := does_sort ok P x0 σ T c M sg.left t rep
  have s2 := sg.right
  have f1 := s2.left
  have f2 := f1.right
  have f3 := f2.right
  have f4 := f3.right
  simp only [hp_length, vp_length] at f2 f3 f4
  have sn := fullsort_snake ok M
  have a1 := hp_merge ok T r1 sn _ f1.left
  have n1 := snake_of_num (fun r x => hms_num (fullsort (num g.kk) g.s g.R M) (g.W + 2) r x (Nat.le_refl _)) sn
  have a2 := vp_merge ok T a1 n1 _ f2.left
  have n2 := snake_of_num (fun r x => vms_num _ (g.R + 2) r x (Nat.le_refl _)) n1
  have a3 := hp_merge ok T a2 n2 _ f3.left
  have n3 := snake_of_num (fun r x => hms_num _ (g.W + 2) r x (Nat.le_refl _)) n2
  have a4 := vp_merge ok T a3 n3 _ f4
  have s3 := s2.right
  have s4 := s3.right
  rw [floodP_length] at s3 s4
  have a4' : Rep g x0 σ (c + (sortP g).length + (2 * (g.W + 2) + 2 * ((g.R + 2) * (3 * g.H + 2))))
      (flood g (fullsort (num g.kk) g.s g.R M)) := by
    have e : c + (sortP g).length + (2 * (g.W + 2) + 2 * ((g.R + 2) * (3 * g.H + 2))) =
        c + (sortP g).length + (g.W + 2) + (g.R + 2) * (3 * g.H + 2) + (g.W + 2) + (g.R + 2) * (3 * g.H + 2) := by omega
    rw [e]; exact a4
  have a5 := clrK_step T s3.left.one a4'
  have t5 : TF g (clrK g (flood g (fullsort (num g.kk) g.s g.R M))) := by
    intro r x hr hx i hi
    have tq := g.tq
    have qk := g.qk
    show (if g.τ ≤ i ∧ i < g.kq then false else flood g _ r x i) = false
    rw [ifn (by omega), flood_low _ r x (by omega)]
    exact t1 r x hr hx i hi
  have a6 := (does_sort ok P x0 σ T _ _ s4 t5 a5).2
  have e : c + (midP g).length = c + (sortP g).length + (2 * (g.W + 2) + 2 * ((g.R + 2) * (3 * g.H + 2))) + [Cmd.clrK].length +
      (sortP g).length := by
    simp only [midP, List.length_append, floodP_length]; omega
  rw [e]; exact a6

/-- Write the values back and clear the registers. -/
def endP (g : Geo) : List Cmd :=
  [.ldr] ++ ([.ldr] ++ (List.replicate (2 * (g.kk - g.τ)) .shu ++ ([.upd] ++ [.rst])))

theorem endP_length (g : Geo) : (endP g).length = 2 * (g.kk - g.τ) + 4 := by
  simp only [endP, List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega

theorem end_rep {P : Nat → Cmd} {x0 : Int} {σ : Nat → Int → Nat → Dyn} (ok : g.Ok) (T : Trace g tk tv P x0 σ) {c : Nat}
    {M : Arr Rec} (sg : Seg P c (endP g)) (rep : Rep g x0 σ c M) {r x i : Nat} (hr : r < g.R) (hx : x < g.W) (hi : i < g.H) :
    σ (c + (endP g).length) (x0 + x) (r * g.H + i) =
      rest (if r % 2 = 0 ∧ g.τ ≤ i ∧ i < g.kq then M r x (i + (g.kk - g.τ)) else (σ c (x0 + x) (r * g.H + i)).st) := by
  have s2 := sg.right
  have s3 := s2.right
  have s4 := s3.right
  have s5 := s4.right
  simp only [List.length_cons, List.length_nil, List.length_replicate, Nat.zero_add] at s2 s3 s4 s5
  have hy := Geo.row_lt (g := g) hr hi
  have c0 := sg.left.one
  have c1 := s2.left.one
  have u1 : ∀ y, y < g.Y → (σ (c + 1) (x0 + x) y).U = (σ c (x0 + x) y).bit := by
    intro y hy
    obtain ⟨S, a, b, _, _, _, e⟩ := T.step c (x0 + x) y hy
    rw [e, c0]; rfl
  have u2 : ∀ y, y < g.Y → (σ (c + 1 + 1) (x0 + x) y).U = (σ c (x0 + x) y).bit := by
    intro y hy
    obtain ⟨S, a, b, _, _, _, e⟩ := T.step (c + 1) (x0 + x) y hy
    obtain ⟨S', a', b', _, _, _, e'⟩ := T.step c (x0 + x) y hy
    rw [e, c1]
    show (σ (c + 1) (x0 + x) y).bit = _
    rw [e', c0]; rfl
  have U := T.up (c := c + 1) (n := 2 * (g.kk - g.τ)) (x := x0 + x) (f := fun y => (σ c (x0 + x) y).bit) u1 u2
    (fun j hj => s3.left.rep hj) (2 * (g.kk - g.τ) + 1) (Nat.le_refl _)
  have stc : ∀ n, n ≤ 2 * (g.kk - g.τ) + 2 → (σ (c + n) (x0 + x) (r * g.H + i)).st = (σ c (x0 + x) (r * g.H + i)).st := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      obtain ⟨S, a, b, _, _, _, e⟩ := T.step (c + n) (x0 + x) _ hy
      have q : P (c + n) ≠ .upd := by
        by_cases z : n = 0
        · rw [z, Nat.add_zero, c0]; simp
        · by_cases z' : n = 1
          · rw [z', c1]; simp
          · rw [show c + n = c + 1 + 1 + (n - 2) by omega, s3.left.rep (by omega)]; simp
      rw [← Nat.add_assoc, e, exec_st q, ih (by omega)]
  have c4 := s4.left.one
  have c5 := s5.one
  have len : c + (endP g).length = c + 1 + 1 + 2 * (g.kk - g.τ) + 1 + 1 := by rw [endP_length]; omega
  obtain ⟨S, a, b, _, _, _, e⟩ := T.step (c + 1 + 1 + 2 * (g.kk - g.τ) + 1) (x0 + x) _ hy
  obtain ⟨S', a', b', hS, _, _, e'⟩ := T.step (c + 1 + 1 + 2 * (g.kk - g.τ)) (x0 + x) _ hy
  rw [len, e, c5]
  show rest (σ (c + 1 + 1 + 2 * (g.kk - g.τ) + 1) (x0 + x) (r * g.H + i)).st = _
  rw [e', c4, hS r x i hr hx hi rfl rfl]
  show rest (if (decide (r % 2 = 0) && decide (g.τ ≤ i ∧ i < g.kq)) = true then
    (σ (c + 1 + 1 + 2 * (g.kk - g.τ)) (x0 + x) (r * g.H + i)).U else
      (σ (c + 1 + 1 + 2 * (g.kk - g.τ)) (x0 + x) (r * g.H + i)).st) = _
  by_cases h : r % 2 = 0 ∧ g.τ ≤ i ∧ i < g.kq
  · rw [ifp (by simp [h]), ifp h]
    have room := ok.room
    have kkdef : g.kk = g.τ + 5 * g.k + g.α := rfl
    have kqdef : g.kq = g.τ + 5 * g.k := rfl
    have hi' : i + (g.kk - g.τ) < g.H := by omega
    have hy' := Geo.row_lt (g := g) hr hi'
    have := U (r * g.H + i) (by omega)
    rw [show c + 1 + 1 + 2 * (g.kk - g.τ) = c + 1 + (2 * (g.kk - g.τ) + 1) by omega, this]
    show rest (σ c (x0 + x) (r * g.H + i + (2 * (g.kk - g.τ) + 1) / 2)).bit = _
    rw [show r * g.H + i + (2 * (g.kk - g.τ) + 1) / 2 = r * g.H + (i + (g.kk - g.τ)) by omega, rep r x _ hr hx hi']
  · rw [ifn h, ifn (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h),
      show c + 1 + 1 + 2 * (g.kk - g.τ) = c + (2 * (g.kk - g.τ) + 2) by omega, stc _ (Nat.le_refl _)]

/-- The whole program. -/
def prog (g : Geo) : List Cmd := loadP g ++ (midP g ++ endP g)

def progAt (g : Geo) (c : Nat) : Cmd := (prog g).getD c .nop

theorem prog_seg (g : Geo) : Seg (progAt g) 0 (prog g) := fun j h => by
  rw [Nat.zero_add]; unfold progAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem prog_stop (g : Geo) {c : Nat} (h : (prog g).length ≤ c) : progAt g c = .nop := by
  unfold progAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- No command before the last two writes a state. -/
theorem mid_no_upd (g : Geo) : ∀ a, a ∈ midP g → a ≠ .upd := by
  have h1 : ∀ sn orf n a, a ∈ hp sn orf n → a ≠ .upd := by
    intro sn orf n
    induction n with
    | zero => intro a h; cases h
    | succ n ih =>
      intro a h
      rcases List.mem_append.mp h with h | h
      · exact ih a h
      · rw [List.mem_singleton.mp h]; simp
  have h2 : ∀ orf n a, a ∈ vp g orf n → a ≠ .upd := by
    intro orf n
    induction n with
    | zero => intro a h; cases h
    | succ n ih =>
      intro a h
      rcases List.mem_append.mp h with h | h
      · exact ih a h
      · simp only [vround, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h
        · rw [h]; simp
        · rw [h.2]; simp
        · rw [h.2]; simp
        · rw [h]; simp
  have h3 : ∀ a, a ∈ sortP g → a ≠ .upd := by
    intro a h
    simp only [sortP, vsP, hsP, prP, pcP, List.mem_append, List.mem_singleton] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      first
      | exact h1 _ _ _ a h
      | exact h2 _ _ a h
      | (rcases h with h | h | h
         · rw [h]; simp
         · first | exact h1 _ _ _ a h | exact h2 _ _ a h
         · rw [h]; simp)
  intro a h
  simp only [midP, floodP, List.mem_append, List.mem_singleton] at h
  rcases h with h | (h | h | h | h) | h | h
  · exact h3 a h
  · exact h1 _ _ _ a h
  · exact h2 _ _ a h
  · exact h1 _ _ _ a h
  · exact h2 _ _ a h
  · rw [h]; simp
  · exact h3 a h
end program

/-! ### The code of a target configuration -/
section code
variable {q : Nat}

abbrev Tup (q : Nat) := Fin q × Fin q × Fin q × Fin q × Fin q

def comp (t : Tup q) (a : Nat) : Nat :=
  if a = 0 then t.1.val else if a = 1 then t.2.1.val else if a = 2 then t.2.2.1.val else if a = 3 then t.2.2.2.1.val
  else t.2.2.2.2.val

/-- The key of five states, `k` bits each. -/
def kstr (k : Nat) (t : Tup q) : Rec := fun j => (comp t (j / k)).testBit (j % k)

/-- Five copies of the value of a tuple. -/
def vstr (k : Nat) (f : Table q q) (t : Tup q) : Rec := fun j =>
  decide (j < 5 * k) && (f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).val.testBit (j % k)

theorem comp_lt (t : Tup q) (a : Nat) : comp t a < q := by
  unfold comp; repeat' split
  all_goals exact Fin.isLt _

theorem kstr_inj {k : Nat} (hq : q ≤ 2 ^ k) {t t' : Tup q} (h : ∀ j, j < 5 * k → kstr k t j = kstr k t' j) :
    t = t' := by
  have part : ∀ a, a < 5 → comp t a = comp t' a := by
    intro a ha
    apply eq_of_bits (Nat.lt_of_lt_of_le (comp_lt t a) hq) (Nat.lt_of_lt_of_le (comp_lt t' a) hq)
    intro b hb
    have e := h (a * k + b) (join_lt ha hb)
    unfold kstr at e
    rwa [(split_join a hb).1, (split_join a hb).2] at e
  have p0 := part 0 (by omega)
  have p1 := part 1 (by omega)
  have p2 := part 2 (by omega)
  have p3 := part 3 (by omega)
  have p4 := part 4 (by omega)
  exact Prod.ext (Fin.ext p0) (Prod.ext (Fin.ext p1) (Prod.ext (Fin.ext p2) (Prod.ext (Fin.ext p3) (Fin.ext p4))))

/-- The table entry stored at slot `r` of column `x`, in the odd slots. -/
def tkC (g : Geo) (q : Nat) : Arr Rec := fun r x j =>
  if h : r % 2 = 1 ∧ r / 2 * g.W + x < (tuples q).m then kstr g.k ((tuples q).dec ⟨_, h.2⟩) j else false

def tvC (g : Geo) (f : Table q q) : Arr Rec := fun r x j =>
  if h : r % 2 = 1 ∧ r / 2 * g.W + x < (tuples q).m then vstr g.k f ((tuples q).dec ⟨_, h.2⟩) j else false

/-- The value of a tuple with the property `p`, if there is one. -/
noncomputable def valP (k : Nat) (f : Table q q) (p : Tup q → Prop) : Nat → Bool :=
  open Classical in if h : ∃ t, p t then vstr k f (Classical.choose h) else fun _ => false

/-- The value that belongs to the key of a record. -/
noncomputable def val (g : Geo) (f : Table q q) (b : Rec) : Nat → Bool :=
  valP g.k f fun t => ∀ j, j < 5 * g.k → b (g.τ + j) = kstr g.k t j

theorem val_of (g : Geo) (hq : q ≤ 2 ^ g.k) (f : Table q q) {b : Rec} {t : Tup q}
    (h : ∀ j, j < 5 * g.k → b (g.τ + j) = kstr g.k t j) : val g f b = vstr g.k f t := by
  have ex : ∃ t : Tup q, ∀ j, j < 5 * g.k → b (g.τ + j) = kstr g.k t j := ⟨t, h⟩
  unfold val valP
  rw [dite_eq_left ex]
  have e := Classical.choose_spec ex
  rw [kstr_inj hq fun j hj => (e j hj).symm.trans (h j hj)]

theorem val_keyed (g : Geo) (f : Table q q) : Keyed g (val g f) := by
  intro a b h
  have e : ∀ j, j < 5 * g.k → a (g.τ + j) = b (g.τ + j) := fun j hj => num_inj h _ (by
    show g.τ + j < g.τ + 5 * g.k; omega)
  exact congrArg (valP g.k f) (funext fun t => propext
    ⟨fun u j hj => by rw [← e j hj]; exact u j hj, fun u j hj => by rw [e j hj]; exact u j hj⟩)

/-- The state bits: five copies of the state of a target cell, in the key rows of an even slot. -/
def stC (g : Geo) (c : Config (Fin q)) (x y : Int) : Bool :=
  if (low g.Y y / g.H) % 2 = 0 ∧ g.τ ≤ low g.Y y % g.H ∧ low g.Y y % g.H < g.kq then
    (c x (((g.R / 2 : Nat) : Int) * (y / (g.Y : Int)) + ((low g.Y y / g.H / 2 : Nat) : Int))).val.testBit ((low g.Y y % g.H - g.τ) % g.k)
  else false

theorem stC_at {g : Geo} (c : Config (Fin q)) (x J : Int) {r i : Nat} (hr : r < g.R) (hi : i < g.H) :
    stC g c x (g.Y * J + ((r * g.H + i : Nat) : Int)) =
      if r % 2 = 0 ∧ g.τ ≤ i ∧ i < g.kq then
        (c x (((g.R / 2 : Nat) : Int) * J + ((r / 2 : Nat) : Int))).val.testBit ((i - g.τ) % g.k) else false := by
  have l := low_block (J := J) (Geo.row_lt (g := g) hr hi)
  have hY : (0 : Int) < (g.Y : Int) := by have := Geo.row_lt (g := g) hr hi; omega
  have d : (g.Y * J + ((r * g.H + i : Nat) : Int)) / (g.Y : Int) = J := by
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega)
      (by have := Geo.row_lt (g := g) hr hi; omega), Int.zero_add]
  unfold stC
  rw [l, d, (split_join r hi).1, (split_join r hi).2]

/-- The five states around the target cell in slot `r` of column `x`. -/
def around (g : Geo) (c : Config (Fin q)) (I J : Int) (r x : Nat) : Tup q :=
  let X := (g.W : Int) * I + x
  let n := ((g.R / 2 : Nat) : Int) * J + ((r / 2 : Nat) : Int)
  (c X n, c (X - 1) n, c (X + 1) n, c X (n - 1), c X (n + 1))

theorem near_key {g : Geo} (ok : g.Ok) (c : Config (Fin q)) (I J : Int) {r x i : Nat} (hr : r < g.R) (even : r % 2 = 0)
    (h1 : g.τ ≤ i) (h2 : i < g.kq) :
    near g (stC g c) (g.W * I + x) (g.Y * J + ((r * g.H + i : Nat) : Int)) ((i - g.τ) / g.k) =
      kstr g.k (around g c I J r x) (i - g.τ) := by
  have hi : i < g.H := by have := ok.kkH; have := g.qk; omega
  have rows := ok.rows
  have here := fun x => (stC_at c x J hr hi).trans (ifp ⟨even, h1, h2⟩)
  have north : stC g c (g.W * I + x) (g.Y * J + ((r * g.H + i : Nat) : Int) - 2 * g.H) =
      (c (g.W * I + x) (((g.R / 2 : Nat) : Int) * J + ((r / 2 : Nat) : Int) - 1)).val.testBit ((i - g.τ) % g.k) := by
    by_cases z : r = 0
    · have e : (g.Y : Int) * J + ((r * g.H + i : Nat) : Int) - 2 * g.H = g.Y * (J - 1) + (((g.R - 2) * g.H + i : Nat) : Int) := by
        have : g.Y = (g.R - 2) * g.H + 2 * g.H := by
          show g.R * g.H = _
          rw [← Nat.add_mul]; congr 1; omega
        rw [Int.mul_sub, Int.mul_one, z, Nat.zero_mul]; omega
      rw [e, stC_at c _ (J - 1) (show g.R - 2 < g.R by omega) hi, ifp ⟨by omega, h1, h2⟩, Int.mul_sub, Int.mul_one,
        show ((g.R / 2 : Nat) : Int) * J - ((g.R / 2 : Nat) : Int) + (((g.R - 2) / 2 : Nat) : Int) =
          ((g.R / 2 : Nat) : Int) * J + ((r / 2 : Nat) : Int) - 1 by omega]
    · have e : (g.Y : Int) * J + ((r * g.H + i : Nat) : Int) - 2 * g.H = g.Y * J + (((r - 2) * g.H + i : Nat) : Int) := by
        have : r * g.H = (r - 2) * g.H + 2 * g.H := by rw [← Nat.add_mul]; congr 1; omega
        omega
      rw [e, stC_at c _ J (show r - 2 < g.R by omega) hi, ifp ⟨by omega, h1, h2⟩,
        show ((g.R / 2 : Nat) : Int) * J + (((r - 2) / 2 : Nat) : Int) =
          ((g.R / 2 : Nat) : Int) * J + ((r / 2 : Nat) : Int) - 1 by omega]
  have south : stC g c (g.W * I + x) (g.Y * J + ((r * g.H + i : Nat) : Int) + 2 * g.H) =
      (c (g.W * I + x) (((g.R / 2 : Nat) : Int) * J + ((r / 2 : Nat) : Int) + 1)).val.testBit ((i - g.τ) % g.k) := by
    by_cases z : r + 2 = g.R
    · have e : (g.Y : Int) * J + ((r * g.H + i : Nat) : Int) + 2 * g.H = g.Y * (J + 1) + ((0 * g.H + i : Nat) : Int) := by
        have : g.Y = r * g.H + 2 * g.H := by
          show g.R * g.H = _
          rw [← Nat.add_mul, z]
        rw [Int.mul_add, Int.mul_one, Nat.zero_mul]; omega
      rw [e, stC_at c _ (J + 1) ok.R hi, ifp ⟨rfl, h1, h2⟩, Int.mul_add, Int.mul_one,
        show ((g.R / 2 : Nat) : Int) * J + ((g.R / 2 : Nat) : Int) + ((0 / 2 : Nat) : Int) =
          ((g.R / 2 : Nat) : Int) * J + ((r / 2 : Nat) : Int) + 1 by omega]
    · have e : (g.Y : Int) * J + ((r * g.H + i : Nat) : Int) + 2 * g.H = g.Y * J + (((r + 2) * g.H + i : Nat) : Int) := by
        rw [Nat.add_mul]; omega
      rw [e, stC_at c _ J (show r + 2 < g.R by omega) hi, ifp ⟨by omega, h1, h2⟩,
        show ((g.R / 2 : Nat) : Int) * J + (((r + 2) / 2 : Nat) : Int) =
          ((g.R / 2 : Nat) : Int) * J + ((r / 2 : Nat) : Int) + 1 by omega]
  unfold near kstr comp around
  rw [here, here, here, north, south]
  have five : (i - g.τ) / g.k < 5 := Nat.div_lt_of_lt_mul (by
    have : g.kq = g.τ + 5 * g.k := rfl
    rw [Nat.mul_comm]; omega)
  generalize (i - g.τ) / g.k = a at five
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases this with e | e | e | e | e <;> subst e <;> rfl
end code

/-! ### One round -/
section round
variable {q : Nat} {g : Geo}

/-- The plane that codes a target configuration. -/
def host (B : Nat) (g : Geo) (f : Table q q) (c : Config (Fin q)) : Config (Cell B) :=
  start B g.Y (progAt g) (statP g (tkC g q) (tvC g f)) (stC g c)

/-- The loaded records satisfy the hypotheses of the batch. -/
theorem loaded_ok (ok : g.Ok) (hq : q ≤ 2 ^ g.k) (tab : (tuples q).m ≤ g.R / 2 * g.W) (f : Table q q)
    (c : Config (Fin q)) (I J : Int) :
    let M := loaded g (tkC g q) (tvC g f) (stC g c) I J
    (∀ r x, r < g.R → x < g.W → r % 2 = 0 → val g f (M r x) = vstr g.k f (around g c I J r x)) ∧ TF g M ∧
    (∀ r x, r < g.R → x < g.W → num g.α (fun i => M r x (g.kq + i)) = rank g.W r x) ∧
    Each (Inert g (val g f)) g.R g.W M ∧
    (∀ r x, r < g.R → x < g.W → ∃ r' x', r' < g.R ∧ x' < g.W ∧ num g.kq (M r' x') = num g.kq (M r x) ∧
      Good g (val g f) (M r' x')) := by
  intro M
  have tq := g.tq
  have qk := g.qk
  have kqd : g.kq = g.τ + 5 * g.k := rfl
  have kkd : g.kk = g.kq + g.α := rfl
  have rows := ok.rows
  have tag : TF g M := fun r x _ _ i hi => ifp hi
  have key : ∀ r x j, j < 5 * g.k → M r x (g.τ + j) =
      if r % 2 = 0 then near g (stC g c) (g.W * I + x) (g.Y * J + ((r * g.H + (g.τ + j) : Nat) : Int)) (j / g.k) else tkC g q r x j := by
    intro r x j hj
    show (if g.τ + j < g.τ then false else if g.τ + j < g.kq then _ else _) = _
    rw [ifn (by omega), ifp (by omega), Nat.add_sub_cancel_left]
  have valrow : ∀ r x j, M r x (g.kk + j) = tvC g f r x j := by
    intro r x j
    show (if g.kk + j < g.τ then false else if g.kk + j < g.kq then _ else if g.kk + j < g.kk then _ else _) = _
    rw [ifn (by omega), ifn (by omega), ifn (by omega), Nat.add_sub_cancel_left]
  have qkey : ∀ r x, r < g.R → r % 2 = 0 → ∀ j, j < 5 * g.k → M r x (g.τ + j) = kstr g.k (around g c I J r x) j := by
    intro r x hr e j hj
    rw [key r x j hj, ifp e]
    have := near_key (x := x) ok c I J hr e (show g.τ ≤ g.τ + j by omega) (show g.τ + j < g.kq by omega)
    rwa [Nat.add_sub_cancel_left] at this
  have entry : ∀ r x (h : r % 2 = 1 ∧ r / 2 * g.W + x < (tuples q).m),
      (∀ j, j < 5 * g.k → M r x (g.τ + j) = kstr g.k ((tuples q).dec ⟨_, h.2⟩) j) ∧ Good g (val g f) (M r x) := by
    intro r x h
    have k1 : ∀ j, j < 5 * g.k → M r x (g.τ + j) = kstr g.k ((tuples q).dec ⟨_, h.2⟩) j := fun j hj => by
      rw [key r x j hj, ifn (by omega)]; exact dite_eq_left h
    refine ⟨k1, fun j => ?_⟩
    rw [valrow, val_of g hq f k1]; exact dite_eq_left h
  -- every tuple has its slot
  have slot : ∀ t : Tup q, ∃ r' x', r' < g.R ∧ x' < g.W ∧ (∀ j, j < 5 * g.k → M r' x' (g.τ + j) = kstr g.k t j) ∧
      Good g (val g f) (M r' x') := by
    intro t
    have lt := Nat.lt_of_lt_of_le ((tuples q).enc t).isLt tab
    generalize hidx : ((tuples q).enc t).val = idx at lt
    have hW := ok.W
    have d : idx / g.W < g.R / 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt)
    have r2 : (2 * (idx / g.W) + 1) / 2 = idx / g.W := by omega
    have eidx : (2 * (idx / g.W) + 1) / 2 * g.W + idx % g.W = idx := by rw [r2]; exact join_split _ _
    have hyp : (2 * (idx / g.W) + 1) % 2 = 1 ∧ (2 * (idx / g.W) + 1) / 2 * g.W + idx % g.W < (tuples q).m :=
      ⟨by omega, by rw [eidx, ← hidx]; exact ((tuples q).enc t).isLt⟩
    obtain ⟨e1, e2⟩ := entry _ _ hyp
    have dec : (tuples q).dec ⟨(2 * (idx / g.W) + 1) / 2 * g.W + idx % g.W, hyp.2⟩ = t := by
      rw [← (tuples q).dec_enc t]
      congr 1
      exact Fin.ext (by show (2 * (idx / g.W) + 1) / 2 * g.W + idx % g.W = ((tuples q).enc t).val; rw [eidx, hidx])
    exact ⟨_, _, by omega, Nat.mod_lt _ hW, fun j hj => by rw [e1 j hj, dec], e2⟩
  have numeq : ∀ {r x r' x'}, r < g.R → x < g.W → r' < g.R → x' < g.W →
      (∀ j, j < 5 * g.k → M r' x' (g.τ + j) = M r x (g.τ + j)) → num g.kq (M r' x') = num g.kq (M r x) := by
    intro r x r' x' hr hx hr' hx' h
    refine num_congr fun i hi => ?_
    by_cases t : i < g.τ
    · rw [tag r' x' hr' hx' i t, tag r x hr hx i t]
    · have := h (i - g.τ) (by omega)
      rwa [show g.τ + (i - g.τ) = i by omega] at this
  refine ⟨fun r x hr _ e => val_of g hq f (qkey r x hr e), tag, fun r x hr hx => ?_, fun r x hr hx => ?_, fun r x hr hx => ?_⟩
  · have e : num g.α (fun i => M r x (g.kq + i)) = num g.α (bits g.α (rank g.W r x)) := by
      refine num_congr fun i hi => ?_
      show (if g.kq + i < g.τ then false else if g.kq + i < g.kq then _ else if g.kq + i < g.kk then _ else _) = _
      rw [ifn (by omega), ifn (by omega), ifp (by omega), Nat.add_sub_cancel_left]
    rw [e]
    exact num_bits_lt (Nat.lt_of_lt_of_le (join_lt hr (pos_lt hx)) ok.addr)
  · by_cases h : r % 2 = 1 ∧ r / 2 * g.W + x < (tuples q).m
    · exact Or.inl (entry r x h).2
    · exact Or.inr fun j => by rw [valrow]; exact dite_eq_right h
  · by_cases e : r % 2 = 0
    · obtain ⟨r', x', hr', hx', k', good⟩ := slot (around g c I J r x)
      exact ⟨r', x', hr', hx', numeq hr hx hr' hx' fun j hj => by rw [k' j hj, qkey r x hr e j hj], good⟩
    · by_cases h : r % 2 = 1 ∧ r / 2 * g.W + x < (tuples q).m
      · exact ⟨r, x, hr, hx, rfl, (entry r x h).2⟩
      · -- an unused slot has the key of the tuple zero
        have pos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) (c 0 0).isLt
        let z : Fin q := ⟨0, pos⟩
        obtain ⟨r', x', hr', hx', k', good⟩ := slot (z, z, z, z, z)
        refine ⟨r', x', hr', hx', numeq hr hx hr' hx' fun j hj => ?_, good⟩
        rw [k' j hj, key r x j hj, ifn e]
        have e0 : tkC g q r x j = false := dite_eq_right h
        have c0 : comp ((z, z, z, z, z) : Tup q) (j / g.k) = 0 := by
          unfold comp; repeat' split
          all_goals rfl
        rw [e0]; unfold kstr; rw [c0]; exact Nat.zero_testBit _

/-- **One round of the mesh automaton** on the code of `c` gives the code of its successor. -/
theorem mesh_round {B : Nat} (ok : g.Ok) (hq : q ≤ 2 ^ g.k) (fit : 6 * g.H + 2 ≤ g.Y) (tab : (tuples q).m ≤ g.R / 2 * g.W)
    (len : (prog g).length ≤ B * g.Y) (f : Table q q) (c : Config (Fin q)) :
    iter (mesh B).step ((B + 1) * g.Y) (host B g f c) = host B g f ((VN f).step c) := by
  have hY : 0 < g.Y := Nat.mul_pos ok.R ok.H
  have hW := ok.W
  have sg := prog_seg g
  refine round_run hY (fun c h => prog_stop g (Nat.le_trans len h)) fun X y => ?_
  let J := y / (g.Y : Int)
  let I := X / (g.W : Int)
  have l := low_lt hY y
  have ey : y = g.Y * J + ((low g.Y y : Nat) : Int) := by
    have h1 := Int.emod_nonneg y (show (g.Y : Int) ≠ 0 by omega)
    have h2 := Int.mul_ediv_add_emod y g.Y
    show y = g.Y * (y / (g.Y : Int)) + _
    unfold low; omega
  have hx0 := Int.emod_nonneg X (show (g.W : Int) ≠ 0 by omega)
  have hx1 := Int.emod_lt_of_pos X (show (0 : Int) < g.W by omega)
  obtain ⟨x, hx, eX⟩ : ∃ x, x < g.W ∧ X = g.W * I + ((x : Nat) : Int) :=
    ⟨(X % (g.W : Int)).toNat, by omega, by have := Int.mul_ediv_add_emod X g.W; show X = g.W * (X / (g.W : Int)) + _; omega⟩
  obtain ⟨r, i, hr, hi, el⟩ : ∃ r i, r < g.R ∧ i < g.H ∧ low g.Y y = r * g.H + i :=
    ⟨low g.Y y / g.H, low g.Y y % g.H, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact l), Nat.mod_lt _ ok.H,
      (join_split _ _).symm⟩
  -- the three parts of the program in this block
  have T := reg_trace g (tkC g q) (tvC g f) (progAt g) (stC g c) I J
  obtain ⟨repL, stL⟩ := load_rep (tk := tkC g q) (tv := tvC g f) (st := stC g c) ok fit sg.left I J
  have sm := sg.right
  rw [loadP_length fit, Nat.zero_add] at sm
  obtain ⟨vq, tf, addr, inert, table⟩ := loaded_ok ok hq tab f c I J
  have repM := mid_rep ok T sm.left tf repL
  have hy := Geo.row_lt (g := g) hr hi
  have fin := end_rep ok T sm.right repM hr hx hi
  have stM : (reg g.Y (progAt g) (statP g (tkC g q) (tvC g f)) (stC g c) J (g.Y + 6 * g.H + 3 + (midP g).length)
      (g.W * I + x) (r * g.H + i)).st = stC g c (g.W * I + x) (g.Y * J + ((r * g.H + i : Nat) : Int)) := by
    rw [st_const J _ hy fun j hj => by
      rw [sm.left j hj]; exact mid_no_upd g _ (List.getElem_mem hj)]
    exact stL _ _ hy
  have total : (prog g).length = g.Y + 6 * g.H + 3 + (midP g).length + (endP g).length := by
    simp only [prog, List.length_append, loadP_length fit]; omega
  -- nothing happens after the program
  have idle : ∀ n, reg g.Y (progAt g) (statP g (tkC g q) (tvC g f)) (stC g c) J ((prog g).length + n) (g.W * I + x) (r * g.H + i) =
      reg g.Y (progAt g) (statP g (tkC g q) (tvC g f)) (stC g c) J (prog g).length (g.W * I + x) (r * g.H + i) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [← Nat.add_assoc, reg_step J _ _ hy, prog_stop g (Nat.le_add_right _ _)]; exact ih
  have late : run g.Y (progAt g) (statP g (tkC g q) (tvC g f)) (stC g c) ((B + 1) * g.Y) X y =
      reg g.Y (progAt g) (statP g (tkC g q) (tvC g f)) (stC g c) J (prog g).length (g.W * I + x) (r * g.H + i) := by
    have big : (B + 1) * g.Y = B * g.Y + g.Y := Nat.succ_mul _ _
    rw [← idle ((B + 1) * g.Y - (r * g.H + i) - (prog g).length)]
    unfold reg
    rw [← eX, ← el, ← ey]
    congr 1; omega
  rw [late, total, fin, stM, eX, ey, el, stC_at _ _ J hr hi, stC_at _ _ J hr hi]
  congr 1
  by_cases h : r % 2 = 0 ∧ g.τ ≤ i ∧ i < g.kq
  · rw [ifp h, ifp h]
    have kqd : g.kq = g.τ + 5 * g.k := rfl
    have qk := g.qk
    rw [show i + (g.kk - g.τ) = g.kk + (i - g.τ) by omega,
      batch_value ok (val_keyed g f) tf addr inert table hr hx, vq r x hr hx h.1, VN_step]
    show (decide (i - g.τ < 5 * g.k) && _) = _
    rw [decide_eq_true (by omega), Bool.true_and]
    rfl
  · rw [ifn h, ifn h, ifn h]

#print axioms mesh_round
end round
end CA.Mesh
