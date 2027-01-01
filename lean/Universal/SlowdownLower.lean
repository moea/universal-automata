import Universal.ReadoutFamily

/-! A lower bound on the delay: two members of the read-out family that one automaton
simulates with the same delay and translation coincide if their codes agree on six
configurations within distance `8 R g` of a corner.

Every value in the patterns of the family can be raised from two different quadrants.
Since causes lie in the light cone, two values at one place have the same code except
at cells within distance `O(R g)` of both axes (`se_same`, `ne_same`, `sw_same`), however
large the blocks are. Agreement of two codes near the corner therefore survives any number
of rounds: each round loses a border of width `2 R g`, where the codes do not depend
on the values. The table is then read from the agreed part (`rigid`).

The argument uses the corner. Inside a block a host may prepare the values of the
table in advance and need not consult it at all. -/
namespace CA.ReadoutFamily
open BlockLower Readout

variable {A : Type} {F : Automaton A} {m g g' n n' : Nat} {dx dy dx' dy' : Int} {ψ ψ' : Table m m}

/-- A simulation of the member `ψ`, seen from a corner. -/
abbrev View (F : Automaton A) (ψ : Table m m) (g n : Nat) (dx dy : Int) :=
  CornerSim F (VN (rule ψ)).step g n dx dy

/-- The code of a quadrant with contents `t`. Only the cells of that quadrant matter. -/
def code (E : View F ψ g n dx dy) (t : Tile m) : Config A := E.E (plane fun _ _ => t)

theorem code_eq (E : View F ψ g n dx dy) (Q : Quad m) (x y : Int) :
    E.E (plane Q) x y = code E (Q (nonneg x) (nonneg y)) x y := by
  apply E.quad
  intro u v hu hv
  simp only [plane, nonneg_eq hu, nonneg_eq hv]

/-- Different configurations differ in the code of some quadrant. -/
theorem distinct (E : View F ψ g n dx dy) {Q Q' : Quad m} (h : plane Q ≠ plane Q') :
    ∃ x y, code E (Q (nonneg x) (nonneg y)) x y ≠ code E (Q' (nonneg x) (nonneg y)) x y := by
  apply Classical.byContradiction
  intro none
  apply h
  apply E.inj
  intro x y
  rw [code_eq, code_eq]
  apply Classical.byContradiction
  intro differ
  exact none ⟨x, y, differ⟩

/-- A pattern reached in `k` steps that is a fixed point is also shown after `k` rounds. -/
theorem settle (hn : 0 < n) (k : Nat) {Q R : Quad m} (go : iter (next ψ) k Q = R)
    (still : next ψ R = R) : iter (VN (rule ψ)).step (k * n) (plane Q) = plane R := by
  have rest : ∀ j, iter (next ψ) j R = R := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [iter, still, ih]
  have split : k * n = k + (k * n - k) := by
    have := Nat.le_mul_of_pos_right k hn
    omega
  rw [iter_plane, split, iter_add, go, rest]

section localisation
variable (E : View F ψ g n dx dy) (hn : 0 < n) {R r : Nat}
  (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R) (hr : R * g = r)

include hn radius hr in
/-- **Causes.** If two starts settle in `k` steps to patterns whose codes differ at a cell,
then they differ in a quadrant within distance `k r` of the translated cell. -/
theorem cause (k : Nat) {Q Q' P P' : Quad m} (go : iter (next ψ) k Q = P)
    (still : next ψ P = P) (go' : iter (next ψ) k Q' = P') (still' : next ψ P' = P') {x y : Int}
    (differ : code E (P (nonneg x) (nonneg y)) x y ≠ code E (P' (nonneg x) (nonneg y)) x y) :
    ∃ i j : Int, x + k * dx - ↑(k * r) ≤ i ∧ i ≤ x + k * dx + ↑(k * r) ∧
      y + k * dy - ↑(k * r) ≤ j ∧ j ≤ y + k * dy + ↑(k * r) ∧
      Q (nonneg i) (nonneg j) ≠ Q' (nonneg i) (nonneg j) := by
  rw [← code_eq, ← code_eq, ← settle hn k go still, ← settle hn k go' still'] at differ
  obtain ⟨i, j, h1, h2, h3, h4, u, v, hu, hv, ne⟩ := E.reach radius k differ
  rw [Nat.mul_left_comm, hr] at h1 h2 h3 h4
  refine ⟨i, j, h1, h2, h3, h4, fun same => ne ?_⟩
  simp only [plane, nonneg_eq hu, nonneg_eq hv, same]

/-- Name the only quadrant in which two explicit configurations differ. -/
local macro "locate" i:ident j:ident h:ident : tactic => `(tactic| (
  cases hi : nonneg $i <;> cases hj : nonneg $j <;> rw [hi, hj] at $h:ident <;>
    first
      | exact absurd rfl $h
      | (simp only [nonneg_true, nonneg_false] at hi hj; omega)))

include hn radius hr in
/-- A change of the south-east value is caused from the west and from the north. -/
theorem se_near (p : Phase) (v : Fin m) {x y : Int} (hx : nonneg x = true) (hy : nonneg y = true)
    (differ : code E (se p (up v)) x y ≠ code E (se p v) x y) : x + dx < r ∧ y + dy < r := by
  have differ' : code E (quad empty empty empty (se p (up v)) (nonneg x) (nonneg y)) x y ≠
      code E (quad empty empty empty (se p v) (nonneg x) (nonneg y)) x y := by
    rw [hx, hy]; exact differ
  constructor
  · obtain ⟨i, j, h1, h2, h3, h4, h⟩ := cause E hn radius hr 1 (se_west ψ p v) (still_se ψ p _)
      (still_se ψ p v) (still_se ψ p v) differ'
    locate i j h
  · obtain ⟨i, j, h1, h2, h3, h4, h⟩ := cause E hn radius hr 1 (se_north ψ p v) (still_se ψ p _)
      (still_se ψ p v) (still_se ψ p v) differ'
    locate i j h

include hn radius hr in
/-- Changes in the north-east quadrant are caused from the west, where the east argument
takes three rounds, and from the south. -/
theorem ne_near (v u : Fin m) {x y : Int} (hx : nonneg x = true) (hy : nonneg y = false) :
    (code E (ne (up v) u) x y ≠ code E (ne v u) x y → x + dx < r ∧ -r ≤ y + dy) ∧
    (code E (ne u (up v)) x y ≠ code E (ne u v) x y → x + 3 * dx < 3 * r ∧ -r ≤ y + dy) := by
  have put : ∀ {t t' : Tile m}, code E t x y ≠ code E t' x y →
      code E (quad empty empty t empty (nonneg x) (nonneg y)) x y ≠
        code E (quad empty empty t' empty (nonneg x) (nonneg y)) x y := by
    intro t t' h
    rw [hx, hy]; exact h
  refine ⟨fun differ => ⟨?_, ?_⟩, fun differ => ⟨?_, ?_⟩⟩
  · obtain ⟨i, j, h1, h2, h3, h4, h⟩ := cause E hn radius hr 1 (ne_west ψ v u) (still_ne ψ _ _)
      (still_ne ψ u v) (still_ne ψ u v) (put differ)
    locate i j h
  · obtain ⟨i, j, h1, h2, h3, h4, h⟩ := cause E hn radius hr 1 (ne_south ψ v u) (still_ne ψ _ _)
      (still_ne ψ u v) (still_ne ψ u v) (put differ)
    locate i j h
  · have rest : iter (next ψ) 3 (quad empty empty (ne u v) empty) = quad empty empty (ne u v) empty := by
      simp only [iter, still_ne]
    obtain ⟨i, j, h1, h2, h3, h4, h⟩ := cause E hn radius hr 3 (ne_far ψ v u) (still_ne ψ _ _)
      rest (still_ne ψ v u) (put differ)
    locate i j h
  · obtain ⟨i, j, h1, h2, h3, h4, h⟩ := cause E hn radius hr 1 (ne_below ψ v u) (still_ne ψ _ _)
      (still_ne ψ v u) (still_ne ψ v u) (put differ)
    locate i j h

include hn radius hr in
/-- The mirror image for the south-west quadrant. -/
theorem sw_near (v u : Fin m) {x y : Int} (hx : nonneg x = false) (hy : nonneg y = true) :
    (code E (sw (up v) u) x y ≠ code E (sw v u) x y → -r ≤ x + dx ∧ y + dy < r) ∧
    (code E (sw u (up v)) x y ≠ code E (sw u v) x y → -r ≤ x + dx ∧ y + 3 * dy < 3 * r) := by
  have put : ∀ {t t' : Tile m}, code E t x y ≠ code E t' x y →
      code E (quad empty t empty empty (nonneg x) (nonneg y)) x y ≠
        code E (quad empty t' empty empty (nonneg x) (nonneg y)) x y := by
    intro t t' h
    rw [hx, hy]; exact h
  refine ⟨fun differ => ⟨?_, ?_⟩, fun differ => ⟨?_, ?_⟩⟩
  · obtain ⟨i, j, h1, h2, h3, h4, h⟩ := cause E hn radius hr 1 (sw_east ψ v u) (still_sw ψ _ _)
      (still_sw ψ v u) (still_sw ψ v u) (put differ)
    locate i j h
  · obtain ⟨i, j, h1, h2, h3, h4, h⟩ := cause E hn radius hr 1 (sw_north ψ v u) (still_sw ψ _ _)
      (still_sw ψ v u) (still_sw ψ v u) (put differ)
    locate i j h
  · obtain ⟨i, j, h1, h2, h3, h4, h⟩ := cause E hn radius hr 1 (sw_right ψ v u) (still_sw ψ _ _)
      (still_sw ψ u v) (still_sw ψ u v) (put differ)
    locate i j h
  · have rest : iter (next ψ) 3 (quad empty (sw u v) empty empty) = quad empty (sw u v) empty empty := by
      simp only [iter, still_sw]
    obtain ⟨i, j, h1, h2, h3, h4, h⟩ := cause E hn radius hr 3 (sw_far ψ v u) (still_sw ψ _ _)
      rest (still_sw ψ u v) (put differ)
    locate i j h

include E hn radius hr in
/-- **The translation is short.** Raising the least value must change the code somewhere. -/
theorem shift_short (hm : 2 ≤ m) : -(r : Int) < dx ∧ dx < r ∧ -(r : Int) < dy ∧ dy < r := by
  let o : Fin m := ⟨0, by omega⟩
  have raised : (up o).val = 1 := by
    have : 0 + 1 < m := by omega
    simp only [up, o, this, dite_true]
  have differ : Sym.val (up o) ≠ Sym.val o := by
    intro h
    have := congrArg Fin.val (Sym.val.inj h)
    rw [raised] at this
    exact absurd this (by simp [o])
  have h1 : plane (quad empty empty empty (se .rest (up o))) ≠ plane (quad empty empty empty (se .rest o)) :=
    fun h => differ (congrFun (congrFun h 0) 0)
  have h2 : plane (quad empty empty (ne (up o) o) empty) ≠ plane (quad empty empty (ne o o) empty) :=
    fun h => differ (congrFun (congrFun h 0) (Int.negSucc 0))
  have h3 : plane (quad empty (sw (up o) o) empty empty) ≠ plane (quad empty (sw o o) empty empty) :=
    fun h => differ (congrFun (congrFun h (Int.negSucc 0)) 0)
  obtain ⟨x, y, h⟩ := distinct E h1
  obtain ⟨x', y', h'⟩ := distinct E h2
  obtain ⟨x'', y'', h''⟩ := distinct E h3
  cases hx : nonneg x <;> cases hy : nonneg y <;> rw [hx, hy] at h <;> try exact absurd rfl h
  cases hx' : nonneg x' <;> cases hy' : nonneg y' <;> rw [hx', hy'] at h' <;> try exact absurd rfl h'
  cases hx'' : nonneg x'' <;> cases hy'' : nonneg y'' <;> rw [hx'', hy''] at h'' <;> try exact absurd rfl h''
  have b1 := se_near E hn radius hr .rest o hx hy h
  have b2 := (ne_near E hn radius hr o o hx' hy').1 h'
  have b3 := (sw_near E hn radius hr o o hx'' hy'').1 h''
  rw [nonneg_true] at hx hy
  rw [nonneg_false] at hy' hx''
  omega

end localisation

/-! Codes that agree outside a square around the corner. -/

/-- The square of side `2M` at the corner. -/
def Inside (M : Nat) (x y : Int) : Prop := -(M : Int) ≤ x ∧ x < M ∧ -(M : Int) ≤ y ∧ y < M

/-- In the quadrant `(a,b)` the codes of `t` and `t'` differ inside the square only. -/
def Same (E : View F ψ g n dx dy) (a b : Bool) (M : Nat) (t t' : Tile m) : Prop :=
  ∀ x y, nonneg x = a → nonneg y = b → code E t x y ≠ code E t' x y → Inside M x y

theorem Same.trans {E : View F ψ g n dx dy} {a b : Bool} {M : Nat} {t t' t'' : Tile m}
    (h : Same E a b M t t') (h' : Same E a b M t' t'') : Same E a b M t t'' := by
  intro x y ha hb differ
  apply Classical.byContradiction
  intro out
  have same := fun (e : code E t x y ≠ code E t' x y) => out (h x y ha hb e)
  have same' := fun (e : code E t' x y ≠ code E t'' x y) => out (h' x y ha hb e)
  exact differ ((Classical.not_not.mp same).trans (Classical.not_not.mp same'))

/-- Patterns whose values are joined by single increments. -/
theorem Same.values {E : View F ψ g n dx dy} {a b : Bool} {M : Nat} {t : Fin m → Tile m}
    (h : ∀ v, Same E a b M (t (up v)) (t v)) (v v' : Fin m) : Same E a b M (t v) (t v') := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  have base : ∀ v, Same E a b M (t v) (t ⟨0, hm⟩) :=
    all_values hm (fun _ _ _ _ e => absurd rfl e) fun v ih => (h v).trans ih
  exact (base v).trans fun x y ha hb e => base v' x y ha hb (Ne.symm e)

section same
variable (E : View F ψ g n dx dy) (hn : 0 < n) {R r : Nat}
  (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R) (hr : R * g = r) (hm : 2 ≤ m)

include hn radius hr hm in
/-- **Localisation.** The codes of the south-east patterns with different values agree outside
the square of half side `2 R g`, however large the block is. -/
theorem se_same (p : Phase) (v v' : Fin m) : Same E true true (2 * r) (se p v) (se p v') := by
  have short := shift_short E hn radius hr hm
  refine Same.values (t := se p) (fun v x y hx hy differ => ?_) v v'
  have near := se_near E hn radius hr p v hx hy differ
  rw [nonneg_true] at hx hy
  unfold Inside
  omega

include hn radius hr hm in
/-- Those of the north-east patterns agree outside the square of half side `6 R g`. -/
theorem ne_same (u v u' v' : Fin m) : Same E true false (6 * r) (ne u v) (ne u' v') := by
  have short := shift_short E hn radius hr hm
  refine (Same.values (t := ne u) (fun v x y hx hy differ => ?_) v v').trans
    (Same.values (t := fun u => ne u v') (fun u x y hx hy differ => ?_) u u')
  · have near := (ne_near E hn radius hr v u hx hy).2 differ
    rw [nonneg_true] at hx
    rw [nonneg_false] at hy
    unfold Inside
    omega
  · have near := (ne_near E hn radius hr u v' hx hy).1 differ
    rw [nonneg_true] at hx
    rw [nonneg_false] at hy
    unfold Inside
    omega

include hn radius hr hm in
/-- So do those of the south-west patterns. -/
theorem sw_same (u v u' v' : Fin m) : Same E false true (6 * r) (sw u v) (sw u' v') := by
  have short := shift_short E hn radius hr hm
  refine (Same.values (t := sw u) (fun v x y hx hy differ => ?_) v v').trans
    (Same.values (t := fun u => sw u v') (fun u x y hx hy differ => ?_) u u')
  · have near := (sw_near E hn radius hr v u hx hy).2 differ
    rw [nonneg_false] at hx
    rw [nonneg_true] at hy
    unfold Inside
    omega
  · have near := (sw_near E hn radius hr u v' hx hy).1 differ
    rw [nonneg_false] at hx
    rw [nonneg_true] at hy
    unfold Inside
    omega

end same

/-! Two members. -/

/-- The six key configurations. -/
def key (hm : 0 < m) : Fin 6 → Quad m :=
  let o : Fin m := ⟨0, hm⟩
  fun k => match k.val with
  | 0 => quad empty empty empty empty
  | 1 => quad (dot .i1) (sw o o) (ne o o) (se .rest o)
  | 2 => quad empty empty (dot .i1) (se .one o)
  | 3 => quad empty empty empty (dots .i1 .i1)
  | 4 => quad (dot .i2) empty (dot .i2) (se .two o)
  | _ => quad empty empty empty (dots .i2 .i2)

/-- The codes of `t` under two simulations agree in the quadrant `(a,b)` as far as `P` holds. -/
def Agree (E : View F ψ g n dx dy) (E' : View F ψ' g' n' dx' dy') (P : Int → Int → Prop)
    (a b : Bool) (t : Tile m) : Prop :=
  ∀ x y, nonneg x = a → nonneg y = b → P x y → code E t x y = code E' t x y

section two
variable (E : View F ψ g n dx dy) (E' : View F ψ' g' n' dx' dy') {P : Int → Int → Prop}

/-- Agreement on a configuration is agreement on its four quadrants. -/
theorem agree_quad {Q : Quad m} : (∀ x y, P x y → E.E (plane Q) x y = E'.E (plane Q) x y) ↔
    ∀ a b, Agree E E' P a b (Q a b) := by
  constructor
  · intro h a b x y ha hb hp
    have e := h x y hp
    rwa [code_eq, code_eq, ha, hb] at e
  · intro h x y hp
    rw [code_eq, code_eq]
    exact h _ _ x y rfl rfl hp

theorem agree_all {nw so no ea : Tile m} (h1 : Agree E E' P false false nw)
    (h2 : Agree E E' P false true so) (h3 : Agree E E' P true false no)
    (h4 : Agree E E' P true true ea) : ∀ a b, Agree E E' P a b (quad nw so no ea a b) := by
  intro a b
  cases a <;> cases b
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end two

section rigid
variable (E : View F ψ g n dx dy) (E' : View F ψ' g n' dx dy) (hn : 0 < n) (hn' : 0 < n') {R r : Nat}
  (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R) (hr : R * g = r) (hm : 2 ≤ m)

include hn hn' radius hr hm in
/-- After `k` rounds from agreed patterns two simulations with the same delay and translation
still agree at the cells that are `2 k r` closer to the corner. -/
theorem after (k : Nat) {Q S S' : Quad m} (start : ∀ a b, Agree E E' (Inside (8 * r)) a b (Q a b))
    (go : iter (next ψ) k Q = S) (still : next ψ S = S) (go' : iter (next ψ') k Q = S')
    (still' : next ψ' S' = S') {x y : Int} (close : Inside (8 * r - 2 * (k * r)) x y)
    (room : 2 * (k * r) ≤ 8 * r) :
    code E (S (nonneg x) (nonneg y)) x y = code E' (S' (nonneg x) (nonneg y)) x y := by
  obtain ⟨s1, s2, s3, s4⟩ := shift_short E hn radius hr hm
  have bx1 : -((k * r : Nat) : Int) ≤ k * dx := by
    rw [Int.natCast_mul, ← Int.mul_neg]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg k)
  have bx2 : k * dx ≤ ((k * r : Nat) : Int) := by
    rw [Int.natCast_mul]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg k)
  have by1 : -((k * r : Nat) : Int) ≤ k * dy := by
    rw [Int.natCast_mul, ← Int.mul_neg]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg k)
  have by2 : k * dy ≤ ((k * r : Nat) : Int) := by
    rw [Int.natCast_mul]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg k)
  rw [← code_eq, ← code_eq, ← settle hn k go still, ← settle hn' k go' still', ← E.rounds, ← E'.rounds]
  apply cone radius
  intro i j h1 h2 h3 h4
  rw [Nat.mul_left_comm, hr] at h1 h2 h3 h4
  apply (agree_quad E E').mpr start
  unfold Inside at close ⊢
  omega

variable (hm0 : 0 < m)
  (keys : ∀ k x y, Inside (8 * r) x y → E.E (plane (key hm0 k)) x y = E'.E (plane (key hm0 k)) x y)

include hn hn' radius hr hm in
/-- **No loss at the border.** A round from agreed patterns shows a new pattern `t'` whose code
agrees near the corner. Farther away it is the code of the agreed pattern `t`. -/
theorem raise {a b : Bool} {M : Nat} (le : M ≤ 6 * r) {t t' : Tile m} {Q S : Quad m} (hS : S a b = t')
    (start : ∀ a b, Agree E E' (Inside (8 * r)) a b (Q a b)) (go : next ψ Q = S)
    (still : next ψ S = S) (go' : next ψ' Q = S) (still' : next ψ' S = S)
    (known : Agree E E' (Inside (8 * r)) a b t) (same : Same E a b M t' t)
    (same' : Same E' a b M t' t) : Agree E E' (Inside (8 * r)) a b t' := by
  intro x y ha hb hp
  by_cases close : Inside (6 * r) x y
  · have e := after E E' hn hn' radius hr hm 1 start go still go' still' (x := x) (y := y)
      (by unfold Inside at close ⊢; omega) (by omega)
    rwa [ha, hb, hS] at e
  · have out : ¬ Inside M x y := by
      intro h
      apply close
      unfold Inside at h ⊢
      omega
    have e := Classical.not_not.mp fun e => out (same x y ha hb e)
    have e' := Classical.not_not.mp fun e => out (same' x y ha hb e)
    rw [e, e']
    exact known x y ha hb hp

include hn hn' radius hr hm keys in
/-- **Rigidity at a corner.** Two members that one automaton simulates with the same delay and
translation are equal if their codes agree on the six keys within distance `8 R g` of the
corner. The groupings, the blocks and the numbers of simulated steps may differ. -/
theorem rigid : ψ = ψ' := by
  have hk := fun k => (agree_quad E E').mp (keys k)
  have blank : ∀ a b, Agree E E' (Inside (8 * r)) a b empty := fun a b => by
    have h := hk 0 a b
    cases a <;> cases b <;> exact h
  have north : Agree E E' (Inside (8 * r)) true false (dot .i1) := hk 2 true false
  have corner : Agree E E' (Inside (8 * r)) false false (dot .i1) := hk 1 false false
  have below : Agree E E' (Inside (8 * r)) true true (dots .i1 .i1) := hk 3 true true
  have se_all : ∀ p, p = .rest ∨ p = .one → ∀ v, Agree E E' (Inside (8 * r)) true true (se p v) := by
    intro p hp v
    induction v using all_values hm0 with
    | zero =>
      rcases hp with rfl | rfl
      · exact hk 1 true true
      · exact hk 2 true true
    | raise v ih =>
      exact raise E E' hn hn' radius hr hm (by omega) rfl
        (agree_all E E' (blank _ _) (blank _ _) north ih) (se_north ψ p v) (still_se ψ p _)
        (se_north ψ' p v) (still_se ψ' p _) ih (se_same E hn radius hr hm p _ _)
        (se_same E' hn' radius hr hm p _ _)
  have ne_all : ∀ u v, Agree E E' (Inside (8 * r)) true false (ne u v) := by
    intro u v
    induction u using all_values hm0 with
    | zero =>
      induction v using all_values hm0 with
      | zero => exact hk 1 true false
      | raise v ih =>
        exact raise E E' hn hn' radius hr hm (by omega) rfl
          (agree_all E E' (blank _ _) (blank _ _) ih below) (ne_below ψ v _) (still_ne ψ _ _)
          (ne_below ψ' v _) (still_ne ψ' _ _) ih (ne_same E hn radius hr hm _ _ _ _)
          (ne_same E' hn' radius hr hm _ _ _ _)
    | raise u ih =>
      exact raise E E' hn hn' radius hr hm (by omega) rfl
        (agree_all E E' corner (blank _ _) ih (blank _ _)) (ne_west ψ u _) (still_ne ψ _ _)
        (ne_west ψ' u _) (still_ne ψ' _ _) ih (ne_same E hn radius hr hm _ _ _ _)
        (ne_same E' hn' radius hr hm _ _ _ _)
  have sw_all : ∀ u v, Agree E E' (Inside (8 * r)) false true (sw u v) := by
    intro u v
    induction u using all_values hm0 with
    | zero =>
      induction v using all_values hm0 with
      | zero => exact hk 1 false true
      | raise v ih =>
        exact raise E E' hn hn' radius hr hm (by omega) rfl
          (agree_all E E' (blank _ _) ih (blank _ _) below) (sw_right ψ v _) (still_sw ψ _ _)
          (sw_right ψ' v _) (still_sw ψ' _ _) ih (sw_same E hn radius hr hm _ _ _ _)
          (sw_same E' hn' radius hr hm _ _ _ _)
    | raise u ih =>
      exact raise E E' hn hn' radius hr hm (by omega) rfl
        (agree_all E E' corner ih (blank _ _) (blank _ _)) (sw_north ψ u _) (still_sw ψ _ _)
        (sw_north ψ' u _) (still_sw ψ' _ _) ih (sw_same E hn radius hr hm _ _ _ _)
        (sw_same E' hn' radius hr hm _ _ _ _)
  funext o w e n s
  have same : plane (quad empty empty empty (se .rest (ψ o w e n s))) =
      plane (quad empty empty empty (se .rest (ψ' o w e n s))) := by
    apply Classical.byContradiction
    intro differ
    obtain ⟨x, y, h⟩ := distinct E differ
    cases hx : nonneg x <;> cases hy : nonneg y <;> rw [hx, hy] at h <;> try exact absurd rfl h
    have close := se_same E hn radius hr hm .rest _ _ x y hx hy h
    have shown := after E E' hn hn' radius hr hm 2
      (agree_all E E' (blank _ _) (sw_all w s) (ne_all n e) (se_all .one (.inr rfl) o))
      (read ψ o w e n s) (still_all ψ _ _ _ _ _) (read ψ' o w e n s) (still_all ψ' _ _ _ _ _)
      (x := x) (y := y) (by unfold Inside at close ⊢; omega) (by omega)
    rw [hx, hy] at shown
    apply h
    refine shown.trans (se_all .rest (.inl rfl) _ x y hx hy ?_).symm
    unfold Inside at close ⊢
    omega
  exact Sym.val.inj (congrFun (congrFun same 0) 0)

end rigid
#print axioms rigid
end CA.ReadoutFamily
