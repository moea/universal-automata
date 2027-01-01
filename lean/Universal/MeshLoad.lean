import Universal.MeshBatch

/-! Loading the records. The state of a cell needs the states of its four neighbours. West and
east are adjacent columns. North and south lie two slots away, possibly in the block above
or below, whose rows run the program one block height later or earlier. The program therefore
shifts the states down and up twice, one block height apart: the first pass of one block
then meets the second pass of its neighbour. -/
namespace CA.Mesh

/-- The stored layer of the plane. -/
def statP (g : Geo) (tk tv : Arr Rec) (x y : Int) : Stat :=
  statOf g tk tv (x % (g.W : Int)).toNat (low g.Y y / g.H) (low g.Y y % g.H)

theorem statP_at (g : Geo) (tk tv : Arr Rec) (I J : Int) {r x i : Nat} (hr : r < g.R) (hx : x < g.W) (hi : i < g.H) :
    statP g tk tv (g.W * I + x) (g.Y * J + ((r * g.H + i : Nat) : Int)) = statOf g tk tv x r i := by
  unfold statP
  rw [low_block (Geo.row_lt hr hi), (split_join r hi).1, (split_join r hi).2, Int.add_comm, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-- The registers of every block form a trace. -/
theorem reg_trace (g : Geo) (tk tv : Arr Rec) (P : Nat → Cmd) (st : Int → Int → Bool) (I J : Int) :
    Trace g tk tv P (g.W * I) (reg g.Y P (statP g tk tv) st J) where
  step c x y hy := by
    refine ⟨_, _, _, ?_, ?_, ?_, reg_step J c x hy⟩
    · intro r x' i hr hx hi ex ey
      rw [ex, ey]
      exact statP_at g tk tv I J hr hx hi
    · intro h; exact ifn (by omega)
    · intro h; exact ifn (by omega)

section load
variable {g : Geo} {tk tv : Arr Rec} {P : Nat → Cmd} {st : Int → Int → Bool}

local notation "ρ" => reg g.Y P (statP g tk tv) st

theorem st_const (J x : Int) {c n y : Nat} (hy : y < g.Y) (h : ∀ j, j < n → P (c + j) ≠ .upd) :
    (ρ J (c + n) x y).st = (ρ J c x y).st := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, reg_step J _ x hy, exec_st (h n (by omega)), ih fun j hj => h j (by omega)]

/-- The shifts: copy the states, move one copy down and the other up by two slots. -/
def shifts (g : Geo) : List Cmd :=
  [.ldst] ++ (List.replicate (2 * g.H) .shd ++ List.replicate (4 * g.H) .shu)

theorem shifts_length (g : Geo) : (shifts g).length = 6 * g.H + 1 := by
  simp only [shifts, List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega

theorem shifts_cmd {b : Nat} (h : Seg P b (shifts g)) : P b = .ldst ∧ (∀ j, j < 2 * g.H → P (b + 1 + j) = .shd) ∧
    ∀ j, j < 4 * g.H → P (b + 1 + 2 * g.H + j) = .shu := by
  have h2 := h.right
  have h3 := h2.right
  rw [List.length_replicate] at h3
  exact ⟨h.left.one, fun j hj => h2.left.rep hj, fun j hj => h3.rep hj⟩

/-- Right after `ldst` and while `D` is moving, `U` still shows the state of the cell. -/
theorem after_ldst {b : Nat} (h : Seg P b (shifts g)) (J x : Int) {y : Nat} (hy : y < g.Y)
    (s0 : (ρ J b x y).st = st x (g.Y * J + y)) : (ρ J (b + 1) x y).D = st x (g.Y * J + y) ∧
      ∀ j, j ≤ 2 * g.H → (ρ J (b + 1 + j) x y).U = st x (g.Y * J + y) := by
  obtain ⟨c0, c1, _⟩ := shifts_cmd h
  constructor
  · rw [reg_step J b x hy, c0]; exact s0
  · intro j
    induction j with
    | zero => intro _; rw [Nat.add_zero, reg_step J b x hy, c0]; exact s0
    | succ j ih =>
      intro hj
      rw [← Nat.add_assoc, reg_step J _ x hy, c1 j (by omega)]
      exact ih (by omega)

/-- **Across the seams.** With the shifts at commands `0` and `Y`, the first pass brings up the
state two slots below and the second pass brings down the state two slots above, also from
the neighbouring blocks. -/
theorem seams (ok : g.Ok) (fit : 6 * g.H + 2 ≤ g.Y) (h0 : Seg P 0 (shifts g)) (h1 : Seg P g.Y (shifts g))
    (keep : ∀ J x y, y < g.Y → ∀ c, c ≤ g.Y → (ρ J c x y).st = st x (g.Y * J + y)) (J x : Int) {y : Nat} (hy : y < g.Y) :
    (ρ J (6 * g.H + 1) x y).U = st x (g.Y * J + y + 2 * g.H) ∧
    (ρ J (g.Y + 2 * g.H + 1) x y).D = st x (g.Y * J + y - 2 * g.H) := by
  have hH := ok.H
  obtain ⟨_, d0, u0⟩ := shifts_cmd h0
  obtain ⟨_, d1, u1⟩ := shifts_cmd h1
  constructor
  · -- upwards, first pass; the last row reads the second pass of the block below
    have second : ∀ (J : Int) e, e ≤ 4 * g.H + 1 → (ρ J (g.Y + 2 * g.H + e) x 0).U = st x (g.Y * J + ((e / 2 : Nat) : Int)) := by
      intro J e he
      have a := (reg_trace g tk tv P st 0 J).up (c := g.Y + 2 * g.H) (n := 4 * g.H) (x := x)
        (f := fun y => st x (g.Y * J + y))
        (fun y hy => by
          have := (after_ldst h1 J x hy (keep J x y hy _ (Nat.le_refl _))).2 (2 * g.H - 1) (by omega)
          rw [← this]; congr 2; omega)
        (fun y hy => by
          have := (after_ldst h1 J x hy (keep J x y hy _ (Nat.le_refl _))).2 (2 * g.H) (Nat.le_refl _)
          rw [← this]; congr 2; omega)
        (fun j hj => by rw [show g.Y + 2 * g.H + 1 + j = g.Y + 1 + 2 * g.H + j by omega]; exact u1 j hj)
        e he 0 (by omega)
      rw [a, Nat.zero_add]
    have both : ∀ e, (e ≤ 4 * g.H + 1 → ∀ y, y < g.Y → (ρ J (2 * g.H + e) x y).U = st x (g.Y * J + y + ((e / 2 : Nat) : Int))) ∧
        (e + 1 ≤ 4 * g.H + 1 → ∀ y, y < g.Y → (ρ J (2 * g.H + (e + 1)) x y).U = st x (g.Y * J + y + (((e + 1) / 2 : Nat) : Int))) := by
      intro e
      induction e with
      | zero =>
        refine ⟨fun _ y hy => ?_, fun _ y hy => ?_⟩
        · have := (after_ldst h0 J x hy (keep J x y hy 0 (Nat.zero_le _))).2 (2 * g.H - 1) (by omega)
          rw [show 2 * g.H + 0 = 0 + 1 + (2 * g.H - 1) by omega, this]; congr 1; omega
        · have := (after_ldst h0 J x hy (keep J x y hy 0 (Nat.zero_le _))).2 (2 * g.H) (Nat.le_refl _)
          rw [show 2 * g.H + (0 + 1) = 0 + 1 + 2 * g.H by omega, this]; congr 1; omega
      | succ e ih =>
        refine ⟨ih.2, fun he y hy => ?_⟩
        rw [show 2 * g.H + (e + 1 + 1) = 2 * g.H + e + 1 + 1 by omega, reg_step J _ x hy,
          show 2 * g.H + e + 1 = 0 + 1 + 2 * g.H + e by omega, u0 e (by omega)]
        show (if y + 1 = g.Y then _ else _ : Dyn).U = _
        by_cases last : y + 1 = g.Y
        · rw [ifp last]
          have r : run g.Y P (statP g tk tv) st (0 + 1 + 2 * g.H + e + y) x (g.Y * J + g.Y) =
              ρ (J + 1) (g.Y + 2 * g.H + e) x 0 := by
            unfold reg
            rw [Int.mul_add, Int.mul_one]
            congr 1 <;> omega
          rw [r, second (J + 1) e (by omega), Int.mul_add, Int.mul_one]
          congr 1; omega
        · rw [ifn last, show 0 + 1 + 2 * g.H + e - 1 = 2 * g.H + e by omega, ih.1 (by omega) (y + 1) (by omega)]
          congr 1; omega
    have := (both (4 * g.H + 1)).1 (Nat.le_refl _) y hy
    rw [show 6 * g.H + 1 = 2 * g.H + (4 * g.H + 1) by omega, this]
    congr 1; omega
  · -- downwards, second pass; the first row reads the first pass of the block above
    have first : ∀ (J : Int) j, j ≤ 2 * g.H → (ρ J (1 + j) x (g.Y - 1)).D = st x (g.Y * J + ((g.Y - 1 - j : Nat) : Int)) := by
      intro J j hj
      have a := (reg_trace g tk tv P st 0 J).down (c := 1) (n := 2 * g.H) (x := x) (f := fun y => st x (g.Y * J + y))
        (fun y hy => (after_ldst h0 J x hy (keep J x y hy 0 (Nat.zero_le _))).1)
        (fun j hj => by have := d0 j hj; rwa [Nat.zero_add] at this) j hj (g.Y - 1) (by omega) (by omega)
      exact a
    have all : ∀ j, j ≤ 2 * g.H → ∀ y, y < g.Y → (ρ J (g.Y + 1 + j) x y).D = st x (g.Y * J + y - ((j : Nat) : Int)) := by
      intro j
      induction j with
      | zero =>
        intro _ y hy
        rw [Nat.add_zero, (after_ldst h1 J x hy (keep J x y hy _ (Nat.le_refl _))).1]; congr 1; omega
      | succ j ih =>
        intro hj y hy
        rw [← Nat.add_assoc, reg_step J _ x hy, d1 j (by omega)]
        show (if y = 0 then _ else _ : Dyn).E = _
        by_cases z : y = 0
        · rw [ifp z]
          have r : run g.Y P (statP g tk tv) st (g.Y + 1 + j) x (g.Y * J - 1) = ρ (J - 1) (1 + j + 1) x (g.Y - 1) := by
            unfold reg
            rw [Int.mul_sub, Int.mul_one]
            congr 1 <;> omega
          rw [r, reg_step (J - 1) _ x (by omega), show P (1 + j) = .shd by have := d0 j (by omega); rwa [Nat.zero_add] at this]
          show (ρ (J - 1) (1 + j) x (g.Y - 1)).D = _
          rw [first (J - 1) j (by omega), Int.mul_sub, Int.mul_one]
          congr 1; omega
        · rw [ifn z, reg_step J _ x (by omega), d1 j (by omega)]
          show (ρ J (g.Y + 1 + j) x (y - 1)).D = _
          rw [ih (by omega) (y - 1) (by omega)]
          congr 1; omega
    have := all (2 * g.H) (Nat.le_refl _) y hy
    rw [show g.Y + 2 * g.H + 1 = g.Y + 1 + 2 * g.H by omega, this]
    congr 1

/-- The program that loads the records. -/
def loadP (g : Geo) : List Cmd :=
  shifts g ++ ([.latS] ++ (List.replicate (g.Y - (6 * g.H + 2)) .nop ++ (shifts g ++ ([.latN] ++ [.load]))))

theorem loadP_length (fit : 6 * g.H + 2 ≤ g.Y) : (loadP g).length = g.Y + 6 * g.H + 3 := by
  simp only [loadP, List.length_append, shifts_length, List.length_replicate, List.length_cons, List.length_nil]; omega

/-- The state bit that segment `a` of a key receives in row `y` of column `x`. -/
def near (g : Geo) (st : Int → Int → Bool) (x y : Int) (a : Nat) : Bool :=
  if a = 0 then st x y else if a = 1 then st (x - 1) y else if a = 2 then st (x + 1) y
  else if a = 3 then st x (y - 2 * g.H) else st x (y + 2 * g.H)

/-- The records after loading. -/
def loaded (g : Geo) (tk tv : Arr Rec) (st : Int → Int → Bool) (I J : Int) : Arr Rec := fun r x i =>
  if i < g.τ then false
  else if i < g.kq then
    (if r % 2 = 0 then near g st (g.W * I + x) (g.Y * J + ((r * g.H + i : Nat) : Int)) ((i - g.τ) / g.k) else tk r x (i - g.τ))
  else if i < g.kk then bits g.α (rank g.W r x) (i - g.kq) else tv r x (i - g.kk)

private theorem no_upd_shifts {b : Nat} (h : Seg P b (shifts g)) {j : Nat} (hj : j < 6 * g.H + 1) :
    (P (b + j)).quiet = true ∧ P (b + j) ≠ .upd := by
  obtain ⟨a, d, u⟩ := shifts_cmd h
  by_cases c : j = 0
  · rw [c, Nat.add_zero, a]; exact ⟨rfl, by simp⟩
  · by_cases c' : j ≤ 2 * g.H
    · rw [show b + j = b + 1 + (j - 1) by omega, d _ (by omega)]; exact ⟨rfl, by simp⟩
    · rw [show b + j = b + 1 + 2 * g.H + (j - 1 - 2 * g.H) by omega, u _ (by omega)]; exact ⟨rfl, by simp⟩

/-- **The records are loaded**, and the states are untouched. -/
theorem load_rep (ok : g.Ok) (fit : 6 * g.H + 2 ≤ g.Y) (h : Seg P 0 (loadP g)) (I J : Int) :
    Rep g (g.W * I) (ρ J) (g.Y + 6 * g.H + 3) (loaded g tk tv st I J) ∧
    ∀ x y, y < g.Y → (ρ J (g.Y + 6 * g.H + 3) x y).st = st x (g.Y * J + y) := by
  have h0 := h.left
  have r1 := h.right
  have r2 := r1.right
  have r3 := r2.right
  have r4 := r3.right
  have r5 := r4.right
  simp only [shifts_length, List.length_replicate, List.length_cons, List.length_nil] at r1 r2 r3 r4 r5
  have cS : P (6 * g.H + 1) = .latS := by have := r1.left.one; rwa [Nat.zero_add] at this
  have cN : ∀ j, j < g.Y - (6 * g.H + 2) → P (6 * g.H + 2 + j) = .nop := fun j hj => by
    have := r2.left.rep hj
    rw [← this]; congr 1; omega
  have h1 : Seg P g.Y (shifts g) := by
    have := r3.left
    rwa [show 0 + (6 * g.H + 1) + (0 + 1) + (g.Y - (6 * g.H + 2)) = g.Y by omega] at this
  have cL : P (g.Y + 6 * g.H + 1) = .latN := by
    have := r4.left.one
    rw [← this]; congr 1; omega
  have cR : P (g.Y + 6 * g.H + 2) = .load := by
    have := r5.one
    rw [← this]; congr 1; omega
  have noupd : ∀ j, j < g.Y + 6 * g.H + 3 → P (0 + j) ≠ .upd := by
    intro j hj
    by_cases c1 : j < 6 * g.H + 1
    · exact (no_upd_shifts h0 c1).2
    by_cases c2 : j = 6 * g.H + 1
    · rw [c2, Nat.zero_add, cS]; simp
    by_cases c3 : j < g.Y
    · rw [show 0 + j = 6 * g.H + 2 + (j - (6 * g.H + 2)) by omega, cN _ (by omega)]; simp
    by_cases c4 : j < g.Y + 6 * g.H + 1
    · rw [show 0 + j = g.Y + (j - g.Y) by omega]; exact (no_upd_shifts h1 (by omega)).2
    by_cases c5 : j = g.Y + 6 * g.H + 1
    · rw [c5, Nat.zero_add, cL]; simp
    · rw [show 0 + j = g.Y + 6 * g.H + 2 by omega, cR]; simp
  have keep : ∀ (J x : Int) y, y < g.Y → ∀ c, c ≤ g.Y + 6 * g.H + 3 → (ρ J c x y).st = st x (g.Y * J + y) := by
    intro J x y hy c hc
    have := st_const (tk := tk) (tv := tv) (P := P) (st := st) J x (c := 0) (n := c) hy fun j hj => noupd j (by omega)
    rw [Nat.zero_add] at this
    rw [this, reg_zero J x hy]; rfl
  refine ⟨fun r x i hr hx hi => ?_, fun x y hy => keep J x y hy _ (Nat.le_refl _)⟩
  have hy := Geo.row_lt (g := g) hr hi
  obtain ⟨sU, sD⟩ := seams (tk := tk) (tv := tv) (st := st) ok fit h0 h1 (fun J x y hy c hc => keep J x y hy c (by omega)) J
    (g.W * I + x) hy
  have sp := statP_at g tk tv I J hr hx hi
  -- the bit after the first latch stays until the second
  have b1 : (ρ J (g.Y + 6 * g.H + 1) (g.W * I + x) (r * g.H + i)).bit = (ρ J (6 * g.H + 2) (g.W * I + x) (r * g.H + i)).bit := by
    have q := (reg_trace g tk tv P st I J).quiet (c := 6 * g.H + 2) (n := g.Y - 1) (fun j hj => by
      by_cases c : j < g.Y - (6 * g.H + 2)
      · rw [cN j c]; rfl
      · rw [show 6 * g.H + 2 + j = g.Y + (6 * g.H + 2 + j - g.Y) by omega]
        exact (no_upd_shifts h1 (by omega)).1) (g.W * I + x) hy
    rw [← q]; congr 2; omega
  have b0 : (ρ J (6 * g.H + 2) (g.W * I + x) (r * g.H + i)).bit =
      if (decide (r % 2 = 0) && decide ((i - g.τ) / g.k = 4)) = true then
        st (g.W * I + x) (g.Y * J + ((r * g.H + i : Nat) : Int) + 2 * g.H)
      else (ρ J (6 * g.H + 1) (g.W * I + x) (r * g.H + i)).bit := by
    rw [reg_step J _ _ hy, cS, sp, ← sU]; rfl
  have dk : (ρ J (g.Y + 6 * g.H + 1) (g.W * I + x) (r * g.H + i)).D = (ρ J (g.Y + 2 * g.H + 1) (g.W * I + x) (r * g.H + i)).D := by
    have : ∀ j, j ≤ 4 * g.H → (ρ J (g.Y + 2 * g.H + 1 + j) (g.W * I + x) (r * g.H + i)).D =
        (ρ J (g.Y + 2 * g.H + 1) (g.W * I + x) (r * g.H + i)).D := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        rw [← Nat.add_assoc, reg_step J _ _ hy, show g.Y + 2 * g.H + 1 + j = g.Y + 1 + 2 * g.H + j by omega,
          (shifts_cmd h1).2.2 j (by omega), show g.Y + 1 + 2 * g.H + j = g.Y + 2 * g.H + 1 + j by omega]
        exact ih (by omega)
    rw [← this _ (Nat.le_refl _)]; congr 2; omega
  have b2 : (ρ J (g.Y + 6 * g.H + 2) (g.W * I + x) (r * g.H + i)).bit =
      if (decide (r % 2 = 0) && decide ((i - g.τ) / g.k = 3)) = true then
        st (g.W * I + x) (g.Y * J + ((r * g.H + i : Nat) : Int) - 2 * g.H)
      else (ρ J (g.Y + 6 * g.H + 1) (g.W * I + x) (r * g.H + i)).bit := by
    rw [reg_step J _ _ hy, cL, sp, ← sD, ← dk]; rfl
  rw [show g.Y + 6 * g.H + 3 = g.Y + 6 * g.H + 2 + 1 by omega, reg_step J _ _ hy, cR, sp]
  show loadBit _ (ρ J (g.Y + 6 * g.H + 2) _ _).st (ρ J (g.Y + 6 * g.H + 2) _ _).bit (ρ J (g.Y + 6 * g.H + 2) _ _).st
    (ρ J (g.Y + 6 * g.H + 2) _ _).st = _
  rw [keep J _ _ hy _ (by omega), keep J _ _ hy _ (by omega), keep J _ _ hy _ (by omega), b2, b1, b0]
  unfold loadBit loaded near
  show (if decide (i < g.τ) = true then false
    else if decide (g.τ ≤ i ∧ i < g.kq) = true then
      (if decide (r % 2 = 0) = true then
        (if decide ((i - g.τ) / g.k = 0) = true then _ else if decide ((i - g.τ) / g.k = 1) = true then _
          else if decide ((i - g.τ) / g.k = 2) = true then _ else _) else tk r x (i - g.τ))
      else if decide (g.kq ≤ i ∧ i < g.kk) = true then bits g.α (rank g.W r x) (i - g.kq) else tv r x (i - g.kk)) = _
  by_cases c1 : i < g.τ
  · rw [ifp (decide_eq_true c1), ifp c1]
  rw [ifn (by rw [decide_eq_false c1]; decide), ifn c1]
  by_cases c2 : i < g.kq
  · rw [ifp (decide_eq_true ⟨by omega, c2⟩), ifp c2]
    by_cases c3 : r % 2 = 0
    · rw [ifp (decide_eq_true c3), ifp c3]
      have five : (i - g.τ) / g.k < 5 := Nat.div_lt_of_lt_mul (by
        have : g.kq = g.τ + 5 * g.k := rfl
        rw [Nat.mul_comm]; omega)
      generalize (i - g.τ) / g.k = a at five
      have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases this with e | e | e | e | e <;> subst e <;> simp [c3]
    · rw [ifn (by rw [decide_eq_false c3]; decide), ifn c3]
  · rw [ifn (by rw [decide_eq_false (by omega)]; decide), ifn c2]
    by_cases c3 : i < g.kk
    · rw [ifp (decide_eq_true ⟨by omega, c3⟩), ifp c3]
    · rw [ifn (by rw [decide_eq_false (by omega)]; decide), ifn c3]

#print axioms load_rep
end load
end CA.Mesh
