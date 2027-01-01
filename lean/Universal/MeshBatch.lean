import Universal.MeshPhase

/-! One batch of lookups, as a statement about arrays of records.

Every record has a key, an address and a value. Records of table entries carry the value
that belongs to their key, records of queries carry none. Sort by key, let equal keys share
their values along rows and columns, clear the keys and sort by address: every record is back
at its place and carries the value of its key. -/
namespace CA.Mesh

section flood
variable {g : Geo} {v : Rec → Nat → Bool}

/-- The value of the record is the one that belongs to its key. -/
def Good (g : Geo) (v : Rec → Nat → Bool) (b : Rec) : Prop := ∀ j, b (g.kk + j) = v b j
/-- The value is right or missing. -/
def Inert (g : Geo) (v : Rec → Nat → Bool) (b : Rec) : Prop := Good g v b ∨ ∀ j, b (g.kk + j) = false

/-- The value depends on the key only. -/
def Keyed (g : Geo) (v : Rec → Nat → Bool) : Prop := ∀ a b, num g.kq a = num g.kq b → v a = v b

private theorem mg_value (a b : Rec) (j : Nat) :
    mg g.kq g.kk a b (g.kk + j) = if num g.kq a = num g.kq b then a (g.kk + j) || b (g.kk + j) else a (g.kk + j) := by
  unfold mg
  by_cases h : num g.kq a = num g.kq b
  · rw [ifp h, ifp ⟨Nat.le_add_right _ _, h⟩]
  · rw [ifn h, ifn (fun c => h c.2)]

theorem mg_good (hv : Keyed g v) {a b : Rec} (ha : Good g v a) (hb : Inert g v b) : Good g v (mg g.kq g.kk a b) := by
  intro j
  rw [hv _ a (num_mg g.qk a b), mg_value]
  split
  · rename_i h
    rw [ha j]
    rcases hb with hb | hb
    · rw [hb j, hv b a h.symm, Bool.or_self]
    · rw [hb j, Bool.or_false]
  · exact ha j

theorem mg_takes (hv : Keyed g v) {a b : Rec} (ha : Inert g v a) (hb : Good g v b) (h : num g.kq a = num g.kq b) :
    Good g v (mg g.kq g.kk a b) := by
  intro j
  rw [hv _ a (num_mg g.qk a b), mg_value, ifp h, hb j, hv b a h.symm]
  rcases ha with ha | ha
  · rw [ha j, Bool.or_self]
  · rw [ha j, Bool.false_or]

theorem mg_inert (hv : Keyed g v) {a b : Rec} (ha : Inert g v a) (hb : Inert g v b) : Inert g v (mg g.kq g.kk a b) := by
  rcases ha with ha | ha
  · exact Or.inl (mg_good hv ha hb)
  · by_cases h : num g.kq a = num g.kq b
    · rcases hb with hb | hb
      · exact Or.inl (mg_takes hv (Or.inr ha) hb h)
      · exact Or.inr fun j => by rw [mg_value, ifp h, ha j, hb j]; rfl
    · exact Or.inr fun j => by rw [mg_value, ifn h, ha j]

def hms (g : Geo) (M : Arr Rec) : Nat → Arr Rec
  | 0 => M
  | n + 1 => hmerge g n (hms g M n)

def vms (g : Geo) (M : Arr Rec) : Nat → Arr Rec
  | 0 => M
  | n + 1 => vmerge g n (vms g M n)

theorem hms_low (M : Arr Rec) (n r x : Nat) {i : Nat} (hi : i < g.kk) : hms g M n r x i = M r x i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show hmerge g n (hms g M n) r x i = _
    unfold hmerge
    split
    · split
      · rw [mg_low hi, ih]
      · exact ih
    · split
      · exact ih
      · rw [mg_low hi, ih]

theorem vms_low (M : Arr Rec) (n r x : Nat) {i : Nat} (hi : i < g.kk) : vms g M n r x i = M r x i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show vmerge g n (vms g M n) r x i = _
    unfold vmerge
    split
    · split
      · rw [mg_low hi, ih]
      · exact ih
    · split
      · exact ih
      · rw [mg_low hi, ih]

theorem hms_num (M : Arr Rec) (n r x : Nat) {m : Nat} (hm : m ≤ g.kk) : num m (hms g M n r x) = num m (M r x) :=
  num_congr fun _ hi => hms_low M n r x (by omega)
theorem vms_num (M : Arr Rec) (n r x : Nat) {m : Nat} (hm : m ≤ g.kk) : num m (vms g M n r x) = num m (M r x) :=
  num_congr fun _ hi => vms_low M n r x (by omega)

theorem hms_inert (hv : Keyed g v) {M : Arr Rec} (h : Each (Inert g v) g.R g.W M) (n : Nat) :
    Each (Inert g v) g.R g.W (hms g M n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro r x hr hx
    show Inert g v (hmerge g n (hms g M n) r x)
    unfold hmerge
    split
    · split
      · exact mg_inert hv (ih r x hr hx) (ih r (x + 1) hr (by omega))
      · exact ih r x hr hx
    · split
      · exact ih r x hr hx
      · exact mg_inert hv (ih r x hr hx) (ih r (x - 1) hr (by omega))

theorem vms_inert (hv : Keyed g v) {M : Arr Rec} (h : Each (Inert g v) g.R g.W M) (n : Nat) :
    Each (Inert g v) g.R g.W (vms g M n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro r x hr hx
    show Inert g v (vmerge g n (vms g M n) r x)
    unfold vmerge
    split
    · split
      · exact mg_inert hv (ih r x hr hx) (ih (r + 1) x (by omega) hx)
      · exact ih r x hr hx
    · split
      · exact ih r x hr hx
      · exact mg_inert hv (ih r x hr hx) (ih (r - 1) x (by omega) hx)

theorem hms_keep (hv : Keyed g v) {M : Arr Rec} (h : Each (Inert g v) g.R g.W M) {r x : Nat} (hr : r < g.R) (hx : x < g.W)
    (n : Nat) (q : Good g v (hms g M n r x)) : Good g v (hms g M (n + 1) r x) := by
  have i := hms_inert hv h n
  show Good g v (hmerge g n (hms g M n) r x)
  unfold hmerge
  split
  · split
    · exact mg_good hv q (i r (x + 1) hr (by omega))
    · exact q
  · split
    · exact q
    · exact mg_good hv q (i r (x - 1) hr (by omega))

theorem vms_keep (hv : Keyed g v) {M : Arr Rec} (h : Each (Inert g v) g.R g.W M) {r x : Nat} (hr : r < g.R) (hx : x < g.W)
    (n : Nat) (q : Good g v (vms g M n r x)) : Good g v (vms g M (n + 1) r x) := by
  have i := vms_inert hv h n
  show Good g v (vmerge g n (vms g M n) r x)
  unfold vmerge
  split
  · split
    · exact mg_good hv q (i (r + 1) x (by omega) hx)
    · exact q
  · split
    · exact q
    · exact mg_good hv q (i (r - 1) x (by omega) hx)

/-- Values spread along a row through equal keys. -/
theorem row_flood (hv : Keyed g v) {M : Arr Rec} (h : Each (Inert g v) g.R g.W M) {r a b κ : Nat} (hr : r < g.R) (ha : a < g.W)
    (hb : b < g.W) (same : ∀ y, y < g.W → (a ≤ y ∧ y ≤ b) ∨ (b ≤ y ∧ y ≤ a) → num g.kq (M r y) = κ) (q : Good g v (M r a)) :
    Good g v (hms g M (g.W + 2) r b) := by
  have sp := fun {a b : Nat} (hab : a ≤ b) (hb : b < g.W) (l : ∀ p, a ≤ p → p < b → num g.kq (M r p) = num g.kq (M r (p + 1))) =>
    spread (L := g.W) (g := fun t p => Good g v (hms g M t r p)) (link := fun p => num g.kq (M r p) = num g.kq (M r (p + 1)))
    (fun t p hp q => hms_keep hv h hr hp t q)
    (fun t p e l lk q => by
      show Good g v (hmerge g t (hms g M t) r (p + 1))
      unfold hmerge
      rw [ifn (by omega), ifn (by omega), Nat.add_sub_cancel]
      exact mg_takes hv (hms_inert hv h t r (p + 1) hr l) q (by rw [hms_num M t r _ g.qk, hms_num M t r _ g.qk]; exact lk.symm))
    (fun t p e l lk q => by
      show Good g v (hmerge g t (hms g M t) r p)
      unfold hmerge
      rw [ifp e, ifp l]
      exact mg_takes hv (hms_inert hv h t r p hr (by omega)) q (by rw [hms_num M t r _ g.qk, hms_num M t r _ g.qk]; exact lk))
    hab hb l (Nat.le_refl _)
  by_cases c : a ≤ b
  · exact (sp c hb fun p h1 h2 => by rw [same p (by omega) (by omega), same (p + 1) (by omega) (by omega)]).1 q
  · exact (sp (by omega) ha fun p h1 h2 => by rw [same p (by omega) (by omega), same (p + 1) (by omega) (by omega)]).2 q

/-- Values spread along a column through equal keys. -/
theorem col_flood (hv : Keyed g v) {M : Arr Rec} (h : Each (Inert g v) g.R g.W M) {x a b κ : Nat} (hx : x < g.W) (ha : a < g.R)
    (hb : b < g.R) (same : ∀ y, y < g.R → (a ≤ y ∧ y ≤ b) ∨ (b ≤ y ∧ y ≤ a) → num g.kq (M y x) = κ) (q : Good g v (M a x)) :
    Good g v (vms g M (g.R + 2) b x) := by
  have sp := fun {a b : Nat} (hab : a ≤ b) (hb : b < g.R) (l : ∀ p, a ≤ p → p < b → num g.kq (M p x) = num g.kq (M (p + 1) x)) =>
    spread (L := g.R) (g := fun t p => Good g v (vms g M t p x)) (link := fun p => num g.kq (M p x) = num g.kq (M (p + 1) x))
    (fun t p hp q => vms_keep hv h hp hx t q)
    (fun t p e l lk q => by
      show Good g v (vmerge g t (vms g M t) (p + 1) x)
      unfold vmerge
      rw [ifn (by omega), ifn (by omega), Nat.add_sub_cancel]
      exact mg_takes hv (vms_inert hv h t (p + 1) x l hx) q (by rw [vms_num M t _ x g.qk, vms_num M t _ x g.qk]; exact lk.symm))
    (fun t p e l lk q => by
      show Good g v (vmerge g t (vms g M t) p x)
      unfold vmerge
      rw [ifp e, ifp l]
      exact mg_takes hv (vms_inert hv h t p x (by omega) hx) q (by rw [vms_num M t _ x g.qk, vms_num M t _ x g.qk]; exact lk))
    hab hb l (Nat.le_refl _)
  by_cases c : a ≤ b
  · exact (sp c hb fun p h1 h2 => by rw [same p (by omega) (by omega), same (p + 1) (by omega) (by omega)]).1 q
  · exact (sp (by omega) ha fun p h1 h2 => by rw [same p (by omega) (by omega), same (p + 1) (by omega) (by omega)]).2 q

def flood (g : Geo) (M : Arr Rec) : Arr Rec :=
  vms g (hms g (vms g (hms g M (g.W + 2)) (g.R + 2)) (g.W + 2)) (g.R + 2)

theorem flood_low (M : Arr Rec) (r x : Nat) {i : Nat} (hi : i < g.kk) : flood g M r x i = M r x i := by
  unfold flood; rw [vms_low _ _ _ _ hi, hms_low _ _ _ _ hi, vms_low _ _ _ _ hi, hms_low _ _ _ _ hi]

/-- **Four merging phases suffice.** In an array sorted in snake order the records with one key
are consecutive in the snake. A value reaches them along rows and columns, turning where the
snake turns. -/
theorem flood_good (ok : g.Ok) (hv : Keyed g v) {M : Arr Rec} (sorted : Snake g M) (h : Each (Inert g v) g.R g.W M)
    {r x r0 x0 : Nat} (hr : r < g.R) (hx : x < g.W) (hr0 : r0 < g.R) (hx0 : x0 < g.W)
    (same : num g.kq (M r0 x0) = num g.kq (M r x)) (q : Good g v (M r0 x0)) : Good g v (flood g M r x) := by
  have hW := ok.W
  -- every key between the two places is the same
  have mid : ∀ r' x', r' < g.R → x' < g.W →
      (rank g.W r0 x0 ≤ rank g.W r' x' ∧ rank g.W r' x' ≤ rank g.W r x) ∨
      (rank g.W r x ≤ rank g.W r' x' ∧ rank g.W r' x' ≤ rank g.W r0 x0) → num g.kq (M r' x') = num g.kq (M r x) := by
    intro r' x' hr' hx' c
    rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · have a := num_le_of_le g.qk (sorted _ _ _ _ hr0 hx0 hr' hx' c1)
      have b := num_le_of_le g.qk (sorted _ _ _ _ hr' hx' hr hx c2)
      omega
    · have a := num_le_of_le g.qk (sorted _ _ _ _ hr hx hr' hx' c1)
      have b := num_le_of_le g.qk (sorted _ _ _ _ hr' hx' hr0 hx0 c2)
      omega
  -- ranks in different rows and in one row
  have above : ∀ {a b} (y z : Nat), a < b → y < g.W → rank g.W a y ≤ rank g.W b z := by
    intro a b y z hab hy
    have h1 := pos_lt (sn := true) (r := a) hy
    have h2 : (a + 1) * g.W ≤ b * g.W := Nat.mul_le_mul_right _ hab
    rw [Nat.succ_mul] at h2
    unfold rank; omega
  have inrow : ∀ {a y z w : Nat}, y < g.W → z < g.W → w < g.W → ((y ≤ z ∧ z ≤ w) ∨ (w ≤ z ∧ z ≤ y)) →
      (rank g.W a y ≤ rank g.W a z ∧ rank g.W a z ≤ rank g.W a w) ∨ (rank g.W a w ≤ rank g.W a z ∧ rank g.W a z ≤ rank g.W a y) := by
    intro a y z w hy hz hw c
    unfold rank pos
    split <;> omega
  let M1 := hms g M (g.W + 2)
  let M2 := vms g M1 (g.R + 2)
  let M3 := hms g M2 (g.W + 2)
  have i1 : Each (Inert g v) g.R g.W M1 := hms_inert hv h _
  have i2 : Each (Inert g v) g.R g.W M2 := vms_inert hv i1 _
  have i3 : Each (Inert g v) g.R g.W M3 := hms_inert hv i2 _
  have n1 : ∀ r x, num g.kq (M1 r x) = num g.kq (M r x) := fun r x => hms_num M _ r x g.qk
  have n2 : ∀ r x, num g.kq (M2 r x) = num g.kq (M r x) := fun r x => by rw [← n1 r x]; exact vms_num M1 _ r x g.qk
  have n3 : ∀ r x, num g.kq (M3 r x) = num g.kq (M r x) := fun r x => by rw [← n2 r x]; exact hms_num M2 _ r x g.qk
  have hkeep : ∀ {N : Arr Rec}, Each (Inert g v) g.R g.W N → ∀ {r x}, r < g.R → x < g.W → Good g v (N r x) →
      Good g v (hms g N (g.W + 2) r x) := by
    intro N hN r x hr hx q
    have : ∀ n, Good g v (hms g N n r x) := fun n => by
      induction n with
      | zero => exact q
      | succ n ih => exact hms_keep hv hN hr hx n ih
    exact this _
  have vkeep : ∀ {N : Arr Rec}, Each (Inert g v) g.R g.W N → ∀ {r x}, r < g.R → x < g.W → Good g v (N r x) →
      Good g v (vms g N (g.R + 2) r x) := by
    intro N hN r x hr hx q
    have : ∀ n, Good g v (vms g N n r x) := fun n => by
      induction n with
      | zero => exact q
      | succ n ih => exact vms_keep hv hN hr hx n ih
    exact this _
  show Good g v (vms g M3 (g.R + 2) r x)
  by_cases e : r = r0
  · subst e
    have a1 : Good g v (M1 r x) := row_flood hv h (κ := num g.kq (M r x)) hr hx0 hx (fun y hy c => mid r y hr hy (by
      have := inrow (a := r) hx0 hy hx c
      omega)) q
    exact vkeep i3 hr hx (hkeep i2 hr hx (vkeep i1 hr hx a1))
  by_cases far : r0 + 1 < r ∨ r + 1 < r0
  · -- a full row lies between: reach it in column `x0`, cross it, and step to the target
    obtain ⟨m, hm, mr, mb⟩ : ∃ m, m < g.R ∧ ((r0 < m ∧ m + 1 = r) ∨ (m < r0 ∧ m = r + 1)) ∧
        ((r0 < m ∧ m < r) ∨ (r < m ∧ m < r0)) := by
      rcases far with f | f
      · exact ⟨r - 1, by omega, Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
      · exact ⟨r + 1, by omega, Or.inr ⟨by omega, rfl⟩, Or.inr ⟨by omega, by omega⟩⟩
    have full : ∀ r' y, r' < g.R → y < g.W → (r0 < r' ∧ r' < r) ∨ (r < r' ∧ r' < r0) → num g.kq (M r' y) = num g.kq (M r x) := by
      intro r' y hr' hy c
      refine mid r' y hr' hy ?_
      rcases c with c | c
      · exact Or.inl ⟨above _ _ c.1 hx0, above _ _ c.2 hy⟩
      · exact Or.inr ⟨above _ _ c.1 hx, above _ _ c.2 hy⟩
    have a1 : Good g v (M1 r0 x0) := hkeep h hr0 hx0 q
    have a2 : Good g v (M2 m x0) := col_flood hv i1 (κ := num g.kq (M r x)) hx0 hr0 hm (fun y hy c => by
      rw [n1]
      by_cases e' : y = r0
      · rw [e']; exact same
      · exact full y x0 hy hx0 (by omega)) a1
    have a3 : Good g v (M3 m x) := row_flood hv i2 (κ := num g.kq (M r x)) hm hx0 hx (fun y hy _ => by
      rw [n2]; exact full m y hm hy mb) a2
    exact col_flood hv i3 (κ := num g.kq (M r x)) hx hm hr (fun y hy c => by
      rw [n3]
      by_cases e' : y = r
      · rw [e']
      · exact full y x hy hx (by omega)) a3
  · -- adjacent rows: turn where the snake turns
    obtain ⟨tc, ht, t0, t1⟩ : ∃ tc, tc < g.W ∧
        (∀ y, y < g.W → (x0 ≤ y ∧ y ≤ tc) ∨ (tc ≤ y ∧ y ≤ x0) → num g.kq (M r0 y) = num g.kq (M r x)) ∧
        (∀ y, y < g.W → (tc ≤ y ∧ y ≤ x) ∨ (x ≤ y ∧ y ≤ tc) → num g.kq (M r y) = num g.kq (M r x)) := by
      have turn : ∃ tc, tc < g.W ∧ ((r = r0 + 1 ∧ (∀ y, y < g.W → pos g.W true r0 y ≤ pos g.W true r0 tc ∧
          pos g.W true r tc ≤ pos g.W true r y)) ∨ (r0 = r + 1 ∧ ∀ y, y < g.W → pos g.W true r0 tc ≤ pos g.W true r0 y ∧
          pos g.W true r y ≤ pos g.W true r tc)) := by
        by_cases o : r0 % 2 = 1
        · by_cases u : r = r0 + 1
          · refine ⟨0, hW, Or.inl ⟨u, fun y hy => ?_⟩⟩
            unfold pos; rw [ifp ⟨rfl, o⟩, ifp ⟨rfl, o⟩, ifn (by omega), ifn (by omega)]; omega
          · refine ⟨g.W - 1, by omega, Or.inr ⟨by omega, fun y hy => ?_⟩⟩
            unfold pos; rw [ifp ⟨rfl, o⟩, ifp ⟨rfl, o⟩, ifn (by omega), ifn (by omega)]; omega
        · by_cases u : r = r0 + 1
          · refine ⟨g.W - 1, by omega, Or.inl ⟨u, fun y hy => ?_⟩⟩
            unfold pos; rw [ifn (fun c => o c.2), ifn (fun c => o c.2), ifp ⟨rfl, by omega⟩, ifp ⟨rfl, by omega⟩]; omega
          · refine ⟨0, hW, Or.inr ⟨by omega, fun y hy => ?_⟩⟩
            unfold pos; rw [ifn (fun c => o c.2), ifn (fun c => o c.2), ifp ⟨rfl, by omega⟩, ifp ⟨rfl, by omega⟩]; omega
      obtain ⟨tc, ht, c⟩ := turn
      refine ⟨tc, ht, fun y hy b => ?_, fun y hy b => ?_⟩
      · refine mid r0 y hr0 hy ?_
        have s := inrow (a := r0) hx0 hy ht b
        rcases c with ⟨u, c⟩ | ⟨u, c⟩
        · have := c x0 hx0
          refine Or.inl ⟨?_, above _ _ (by omega) hy⟩
          unfold rank at s ⊢; omega
        · have := c x0 hx0
          refine Or.inr ⟨above _ _ (by omega) hx, ?_⟩
          unfold rank at s ⊢; omega
      · refine mid r y hr hy ?_
        have s := inrow (a := r) ht hy hx b
        rcases c with ⟨u, c⟩ | ⟨u, c⟩
        · have := c x hx
          refine Or.inl ⟨above _ _ (by omega) hx0, ?_⟩
          unfold rank at s ⊢; omega
        · have := c x hx
          refine Or.inr ⟨?_, above _ _ (by omega) hy⟩
          unfold rank at s ⊢; omega
    have a1 : Good g v (M1 r0 tc) := row_flood hv h (κ := num g.kq (M r x)) hr0 hx0 ht t0 q
    have a2 : Good g v (M2 r tc) := col_flood hv i1 (κ := num g.kq (M r x)) ht hr0 hr (fun y hy c => by
      rw [n1]
      by_cases e' : y = r0
      · rw [e']; exact t0 tc ht (by omega)
      · rw [show y = r by omega]; exact t1 tc ht (by omega)) a1
    have a3 : Good g v (M3 r x) := row_flood hv i2 (κ := num g.kq (M r x)) hr ht hx (fun y hy c => by
      rw [n2]; exact t1 y hy c) a2
    exact vkeep i3 hr hx a3
end flood

/-! ### The whole batch -/

section batch
variable {g : Geo} {v : Rec → Nat → Bool}

theorem fullsort_each (ok : g.Ok) {Q : Rec → Prop} {M : Arr Rec} (h : Each Q g.R g.W M) :
    Each Q g.R g.W (fullsort (num g.kk) g.s g.R M) := by
  obtain ⟨ρ, hρ⟩ := ok.bands
  have vs := fun {M : Arr Rec} (h : Each Q g.R g.W M) => vsort_each (num g.kk) h
  have hs := fun sn {M : Arr Rec} (h : Each Q g.R g.W M) => hsort_each (num g.kk) ok.Weven sn h
  have p1 : ∀ {M : Arr Rec}, Each Q g.R g.W M → Each Q g.R g.W (permH (i1 g.s) M) :=
    fun h r x hr hx => h r _ hr (i1_lt ok.s hx)
  have p2 : ∀ {M : Arr Rec}, Each Q g.R g.W M → Each Q g.R g.W (permH (i2 g.s) M) :=
    fun h r x hr hx => h r _ hr (i2_lt ok.s)
  have p3 : ∀ {M : Arr Rec}, Each Q g.R g.W M → Each Q g.R g.W (permV (i3 g.s) M) :=
    fun h r x hr hx => h _ x (by rw [hρ] at hr ⊢; exact i3_lt ok.s hr) hx
  exact hs true (vs (hs true (vs (hs true (vs (hs true (vs (p2 (hs false (p3 (hs false
    (vs (p2 (vs (p1 (vs h))))))))))))))))

theorem fullsort_some (ok : g.Ok) {Q : Rec → Prop} {M : Arr Rec} (h : Some Q g.R g.W M) :
    Some Q g.R g.W (fullsort (num g.kk) g.s g.R M) := by
  obtain ⟨ρ, hρ⟩ := ok.bands
  have vs := fun {M : Arr Rec} (h : Some Q g.R g.W M) => vsort_some (num g.kk) h
  have hs := fun sn {M : Arr Rec} (h : Some Q g.R g.W M) => hsort_some (num g.kk) ok.Weven sn h
  have p1 : ∀ {N : Arr Rec}, Some Q g.R g.W N → Some Q g.R g.W (permH (i1 g.s) N) :=
    fun {N} ⟨r, x, hr, hx, q⟩ => ⟨r, d1 g.s r x, hr, d1_lt ok.s hx, by show Q (N _ _); rw [(id1 ok.s r x).1]; exact q⟩
  have p2 : ∀ {N : Arr Rec}, Some Q g.R g.W N → Some Q g.R g.W (permH (i2 g.s) N) :=
    fun {N} ⟨r, x, hr, hx, q⟩ => ⟨r, d2 g.s r x, hr, d2_lt ok.s, by show Q (N _ _); rw [(id2 ok.s r hx).1]; exact q⟩
  have p3 : ∀ {N : Arr Rec}, Some Q g.R g.W N → Some Q g.R g.W (permV (i3 g.s) N) :=
    fun {N} ⟨r, x, hr, hx, q⟩ => ⟨d3 g.s r x, x, by rw [hρ] at hr ⊢; exact d3_lt ok.s hr, hx, by
      show Q (N _ _); rw [(id3 ok.s r x).1]; exact q⟩
  exact hs true (vs (hs true (vs (hs true (vs (hs true (vs (p2 (hs false (p3 (hs false
    (vs (p2 (vs (p1 (vs h))))))))))))))))

theorem fullsort_snake (ok : g.Ok) (M : Arr Rec) : Snake g (fullsort (num g.kk) g.s g.R M) := by
  obtain ⟨ρ, hρ⟩ := ok.bands
  intro r x r' x' hr hx hr' hx' h
  rw [hρ] at hr hr' ⊢
  exact fullsort_sorted ok.s ok.even M hr hx hr' hx' h

def clrK (g : Geo) (M : Arr Rec) : Arr Rec := fun r x i => if g.τ ≤ i ∧ i < g.kq then false else M r x i

def batch (g : Geo) (M : Arr Rec) : Arr Rec :=
  fullsort (num g.kk) g.s g.R (clrK g (flood g (fullsort (num g.kk) g.s g.R M)))

/-- **One batch of lookups.** If every key that occurs belongs to a record with the right value, all
other records have no value, and the addresses number the places in snake order, then after
the batch the record at every place carries the value of the key that was there before. -/
theorem batch_value (ok : g.Ok) (hv : Keyed g v) {M : Arr Rec} (t : TF g M)
    (addr : ∀ r x, r < g.R → x < g.W → num g.α (fun i => M r x (g.kq + i)) = rank g.W r x)
    (inert : Each (Inert g v) g.R g.W M)
    (table : ∀ r x, r < g.R → x < g.W → ∃ r' x', r' < g.R ∧ x' < g.W ∧ num g.kq (M r' x') = num g.kq (M r x) ∧
      Good g v (M r' x')) {r x : Nat} (hr : r < g.R) (hx : x < g.W) (j : Nat) :
    batch g M r x (g.kk + j) = v (M r x) j := by
  let fin : Nat → Nat → Rec := fun r x i =>
    if i < g.kq then false else if i < g.kk then M r x i else v (M r x) (i - g.kk)
  let S1 := fullsort (num g.kk) g.s g.R M
  let S3 := clrK g (flood g S1)
  have from1 : Each (fun b => ∃ r' x', r' < g.R ∧ x' < g.W ∧ b = M r' x') g.R g.W S1 :=
    fullsort_each ok fun r x hr hx => ⟨r, x, hr, hx, rfl⟩
  have onto1 : ∀ r' x', r' < g.R → x' < g.W → Some (fun b => b = M r' x') g.R g.W S1 := fun r' x' hr' hx' =>
    fullsort_some ok ⟨r', x', hr', hx', rfl⟩
  have inert1 : Each (Inert g v) g.R g.W S1 := fullsort_each ok inert
  have good : ∀ r x, r < g.R → x < g.W → Good g v (flood g S1 r x) := by
    intro r x hr hx
    obtain ⟨a, b, ha, hb, e⟩ := from1 r x hr hx
    obtain ⟨a', b', ha', hb', e', q⟩ := table a b ha hb
    obtain ⟨r0, x0, hr0, hx0, e0⟩ := onto1 a' b' ha' hb'
    exact flood_good ok hv (fullsort_snake ok M) inert1 hr hx hr0 hx0
      (by show num g.kq (S1 r0 x0) = num g.kq (S1 r x); rw [e0, e, e']) (by show Good g v (S1 r0 x0); rw [e0]; exact q)
  have shape : ∀ r x, r < g.R → x < g.W → ∀ a b, a < g.R → b < g.W → S1 r x = M a b → S3 r x = fin a b := by
    intro r x hr hx a b ha hb e
    funext i
    show (if g.τ ≤ i ∧ i < g.kq then false else flood g S1 r x i) =
      if i < g.kq then false else if i < g.kk then M a b i else v (M a b) (i - g.kk)
    have qk := g.qk
    by_cases c1 : i < g.kq
    · rw [ifp c1]
      by_cases c2 : g.τ ≤ i
      · exact ifp ⟨c2, c1⟩
      · rw [ifn (by omega), flood_low S1 r x (by omega), e]
        exact t a b ha hb i (by omega)
    · rw [ifn c1, ifn (fun c => c1 c.2)]
      by_cases c2 : i < g.kk
      · rw [ifp c2, flood_low S1 r x c2, e]
      · rw [ifn c2]
        have := good r x hr hx (i - g.kk)
        rw [show g.kk + (i - g.kk) = i by omega] at this
        rw [this, hv (flood g S1 r x) (M a b)]
        rw [← e]
        exact num_congr fun i hi => flood_low S1 r x (by omega)
  have each3 : Each (fun b => ∃ r' x', r' < g.R ∧ x' < g.W ∧ b = fin r' x') g.R g.W S3 := by
    intro r x hr hx
    obtain ⟨a, b, ha, hb, e⟩ := from1 r x hr hx
    exact ⟨a, b, ha, hb, shape r x hr hx a b ha hb e⟩
  have onto3 : ∀ a b, a < g.R → b < g.W → Some (fun c => c = fin a b) g.R g.W S3 := by
    intro a b ha hb
    obtain ⟨r, x, hr, hx, e⟩ := onto1 a b ha hb
    exact ⟨r, x, hr, hx, shape r x hr hx a b ha hb e⟩
  have key : ∀ a b, a < g.R → b < g.W → num g.kk (fin a b) = rank g.W a b := by
    intro a b ha hb
    show num (g.kq + g.α) (fin a b) = _
    rw [num_add, num_zero (n := g.kq) fun i hi => ifp hi, Nat.zero_mul, Nat.zero_add, ← addr a b ha hb]
    refine num_congr fun i hi => ?_
    show (if g.kq + i < g.kq then false else if g.kq + i < g.kk then _ else _) = _
    rw [ifn (by omega), ifp (show g.kq + i < g.kk by unfold Geo.kk; omega)]
  have final := fullsort_each ok each3
  have finalOnto := fun a b ha hb => fullsort_some ok (onto3 a b ha hb)
  have sorted := fullsort_snake ok S3
  have hW := ok.W
  -- places in snake order
  have place : ∀ i, i < g.R * g.W → i / g.W < g.R ∧ pos g.W true (i / g.W) (i % g.W) < g.W ∧
      rank g.W (i / g.W) (pos g.W true (i / g.W) (i % g.W)) = i := by
    intro i hi
    have m := Nat.mod_lt i hW
    refine ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi), pos_lt m, ?_⟩
    unfold rank
    rw [pos_pos m]; exact join_split _ _
  have unplace : ∀ {r x}, r < g.R → x < g.W → rank g.W r x < g.R * g.W ∧ rank g.W r x / g.W = r ∧
      pos g.W true (rank g.W r x / g.W) (rank g.W r x % g.W) = x := by
    intro r x hr hx
    have p := pos_lt (sn := true) (r := r) hx
    obtain ⟨e1, e2⟩ := split_join (s := g.W) r p
    refine ⟨join_lt hr p, e1, ?_⟩
    unfold rank
    rw [e1, e2, pos_pos hx]
  have inj : ∀ {a b r x}, a < g.R → b < g.W → r < g.R → x < g.W → rank g.W a b = rank g.W r x → a = r ∧ b = x := by
    intro a b r x ha hb hr hx e
    have h1 := unplace ha hb
    have h2 := unplace hr hx
    rw [e] at h1
    exact ⟨by rw [← h1.2.1, h2.2.1], by rw [← h1.2.2, h2.2.2]⟩
  have id := mono_onto (n := g.R * g.W)
    (v := fun i => num g.kk (fullsort (num g.kk) g.s g.R S3 (i / g.W) (pos g.W true (i / g.W) (i % g.W))))
    (fun i j h hj => by
      have a := place i (by omega)
      have b := place j hj
      exact sorted _ _ _ _ a.1 a.2.1 b.1 b.2.1 (by rw [a.2.2, b.2.2]; exact h))
    (fun i hi => by
      have a := place i hi
      obtain ⟨r, x, hr, hx, e⟩ := finalOnto _ _ a.1 a.2.1
      have u := unplace hr hx
      refine ⟨rank g.W r x, u.1, ?_⟩
      show num g.kk (fullsort (num g.kk) g.s g.R S3 _ _) = i
      rw [u.2.2, u.2.1, e, key _ _ a.1 a.2.1, a.2.2])
  obtain ⟨a, b, ha, hb, e⟩ := final r x hr hx
  have u := unplace hr hx
  have h := id _ u.1
  rw [u.2.2, u.2.1, e, key a b ha hb] at h
  obtain ⟨rfl, rfl⟩ := inj ha hb hr hx h
  show fullsort (num g.kk) g.s g.R S3 a b (g.kk + j) = _
  rw [e]
  show (if g.kk + j < g.kq then false else if g.kk + j < g.kk then _ else v (M a b) (g.kk + j - g.kk)) = _
  have qk := g.qk
  rw [ifn (by omega), ifn (by omega), Nat.add_sub_cancel_left]

#print axioms batch_value
end batch
end CA.Mesh
