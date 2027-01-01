import Universal.SlowdownLower

/-! Lower bounds on the block and on the delay for groupings of one cross rule.

`rigid_orbit` is the counterpart of `rigid` for the block: if one automaton
simulates two members of the read-out family, each with its own delay and translation, and
the two codes agree on the six keys in all cells, then the members are equal. The two
rigidity theorems bound the number of members that have a grouping with a simulation by
small blocks (`few_small`) or with a short delay (`few_fast`). `hard_costs` chooses, for a
binary reference host, one member that has neither. -/
namespace CA.ReadoutFamily
open BlockLower Typical Readout TargetGrouping

variable {A : Type} {F : Automaton A} {m g g' n : Nat} {dx dy dx' dy' : Int} {ψ ψ' : Table m m}

section orbit
variable (E : View F ψ g 1 dx dy) (E' : View F ψ' g' 1 dx' dy')

/-- Agreement in all cells. -/
abbrev Equal (a b : Bool) (t : Tile m) : Prop := Agree E E' (fun _ _ => True) a b t

/-- If a start and its first image are agreed and common to both members, then so is every
pattern that appears later in both. -/
theorem orbit {Q Q' S S' : Quad m} (start : ∀ a b, Equal E E' a b (Q a b))
    (first : ∀ a b, Equal E E' a b (Q' a b)) (go : next ψ Q = Q') (go' : next ψ' Q = Q')
    (k : Nat) (later : iter (next ψ) k Q' = S) (later' : iter (next ψ') k Q' = S') :
    E.E (plane S) = E'.E (plane S') := by
  have h0 := funext fun x => funext fun y => (agree_quad E E').mpr start x y trivial
  have h1 := funext fun x => funext fun y => (agree_quad E E').mpr first x y trivial
  have e := orbit_agree E E' (plane Q) h0 (by rw [step_plane, step_plane, go, go']; exact h1) (k + 1)
  rwa [iter_plane, iter_plane, iter, iter, go, go', later, later'] at e

theorem orbit_raise {Q Q' S : Quad m} (start : ∀ a b, Equal E E' a b (Q a b))
    (first : ∀ a b, Equal E E' a b (Q' a b)) (go : next ψ Q = Q') (go' : next ψ' Q = Q')
    (up : next ψ Q' = S) (up' : next ψ' Q' = S) (a b : Bool) : Equal E E' a b (S a b) := by
  have e := orbit E E' start first go go' 1 up up'
  exact (agree_quad E E').mp (fun x y _ => congrFun (congrFun e x) y) a b

/-- **Rigidity of whole codes.** Two members that one automaton simulates, with any two delays
and translations, are equal if their codes agree on the six keys. -/
theorem rigid_orbit (hm : 0 < m)
    (keys : ∀ k x y, E.E (plane (key hm k)) x y = E'.E (plane (key hm k)) x y) : ψ = ψ' := by
  have hk := fun k => (agree_quad E E' (P := fun _ _ => True)).mp fun x y _ => keys k x y
  have blank : ∀ a b, Equal E E' a b empty := fun a b => by
    have h := hk 0 a b
    cases a <;> cases b <;> exact h
  have se_all : ∀ p v, Equal E E' true true (se p v) := by
    intro p v
    induction v using all_values hm with
    | zero =>
      cases p
      · exact hk 1 true true
      · exact hk 2 true true
      · exact hk 4 true true
    | raise v ih =>
      exact orbit_raise E E' (agree_all E E' (blank _ _) (blank _ _) (hk 4 true false) ih)
        (agree_all E E' (blank _ _) (blank _ _) (hk 2 true false) ih)
        (se_ready ψ p v) (se_ready ψ' p v) (se_north ψ p v) (se_north ψ' p v) true true
  have ne_all : ∀ u v, Equal E E' true false (ne u v) := by
    intro u v
    induction u using all_values hm with
    | zero =>
      induction v using all_values hm with
      | zero => exact hk 1 true false
      | raise v ih =>
        exact orbit_raise E E' (agree_all E E' (blank _ _) (blank _ _) ih (hk 5 true true))
          (agree_all E E' (blank _ _) (blank _ _) ih (hk 3 true true))
          (ne_ready_below ψ v _) (ne_ready_below ψ' v _) (ne_below ψ v _) (ne_below ψ' v _) true false
    | raise u ih =>
      exact orbit_raise E E' (agree_all E E' (hk 4 false false) (blank _ _) ih (blank _ _))
        (agree_all E E' (hk 1 false false) (blank _ _) ih (blank _ _))
        (ne_ready ψ _ u) (ne_ready ψ' _ u) (ne_west ψ u _) (ne_west ψ' u _) true false
  have sw_all : ∀ u v, Equal E E' false true (sw u v) := by
    intro u v
    induction u using all_values hm with
    | zero =>
      induction v using all_values hm with
      | zero => exact hk 1 false true
      | raise v ih =>
        exact orbit_raise E E' (agree_all E E' (blank _ _) ih (blank _ _) (hk 5 true true))
          (agree_all E E' (blank _ _) ih (blank _ _) (hk 3 true true))
          (sw_ready_right ψ _ v) (sw_ready_right ψ' _ v) (sw_right ψ v _) (sw_right ψ' v _) false true
    | raise u ih =>
      exact orbit_raise E E' (agree_all E E' (hk 4 false false) ih (blank _ _) (blank _ _))
        (agree_all E E' (hk 1 false false) ih (blank _ _) (blank _ _))
        (sw_ready ψ u _) (sw_ready ψ' u _) (sw_north ψ u _) (sw_north ψ' u _) false true
  funext o w e n s
  have shown := orbit E E' (agree_all E E' (blank _ _) (sw_all w s) (ne_all n e) (se_all .two o))
    (agree_all E E' (blank _ _) (sw_all w s) (ne_all n e) (se_all .one o))
    (wait ψ o w e n s) (wait ψ' o w e n s) 2 (read ψ o w e n s) (read ψ' o w e n s)
  have known := (agree_quad E E').mpr
    (agree_all E E' (blank _ _) (sw_all w s) (ne_all n e) (se_all .rest (ψ' o w e n s)))
  have same := E.inj _ _ fun x y => (congrFun (congrFun shown x) y).trans (known x y trivial).symm
  exact Sym.val.inj (congrFun (congrFun same 0) 0)

end orbit

/-! Recording the keys in a window. -/

/-- The codes of the keys in the square of side `2M` at the corner. -/
def window (hm : 0 < m) (E : View F ψ g n dx dy) (M : Nat) :
    Fin 6 → Fin (2 * M) → Fin (2 * M) → A :=
  fun k u v => E.E (plane (key hm k)) (u.val - M) (v.val - M)

theorem window_eq {hm : 0 < m} {E : View F ψ g n dx dy} {n' : Nat} {E' : View F ψ' g' n' dx' dy'}
    {M : Nat} (e : window hm E M = window hm E' M) (k : Fin 6) (x y : Int) (h : Inside M x y) :
    E.E (plane (key hm k)) x y = E'.E (plane (key hm k)) x y := by
  unfold Inside at h
  have c := congrFun (congrFun (congrFun e k) ⟨(x + M).toNat, by omega⟩) ⟨(y + M).toNat, by omega⟩
  have hx : ((x + M).toNat : Int) - M = x := by omega
  have hy : ((y + M).toNat : Int) - M = y := by omega
  simpa only [window, hx, hy] using c

def windows (a : Coded A) (M : Nat) : Coded (Fin 6 → Fin (2 * M) → Fin (2 * M) → A) :=
  ((a.vector (2 * M)).vector (2 * M)).vector 6

theorem windows_size (a : Coded A) (M : Nat) : (windows a M).m = a.m ^ (24 * (M * M)) := by
  simp only [windows, Coded.vector_size, ← Nat.pow_mul]
  congr 1
  rw [Nat.mul_mul_mul_comm]
  omega

variable {q nx ny : Nat}

/-- The keys are blank at distance two and more from the corner. -/
private theorem key_far (hm : 0 < m) (k : Fin 6) (x y : Int) (far : 2 ≤ dist x ∨ 2 ≤ dist y) :
    plane (key hm k) x y = .blank := by
  have t : ∀ (a b c d : Sym m) (i j : Nat), 2 ≤ i ∨ 2 ≤ j → tile a b c d i j = .blank := by
    intro a b c d i j h
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> first | rfl | omega
  have e : ∀ (i j : Nat), (empty : Tile m) i j = .blank := fun _ _ => rfl
  unfold plane
  generalize nonneg x = a, nonneg y = b, dist x = i, dist y = j at far
  rcases k with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;> cases a <;> cases b <;>
    first | exact e i j | exact t _ _ _ _ i j far | omega

/-- Cells of a group outside the four by four groups at the corner are far from it. -/
private theorem far_group (n : Nat) (hn : 0 < n) {W : Int} (hW : 0 < W) {x : Int}
    (out : x < -(2 * W) ∨ 2 * W ≤ x) (i : Fin n) : 2 ≤ dist (n * (x / W) + i.val) := by
  have hi := i.isLt
  have d : ∀ z : Int, 2 ≤ z ∨ z ≤ -3 → 2 ≤ dist z := by
    intro z hz
    cases z with
    | ofNat z => show 2 ≤ z; rw [Int.ofNat_eq_natCast] at hz; omega
    | negSucc z => show 2 ≤ z; omega
  apply d
  rcases out with low | high
  · right
    have q : x / W ≤ -3 := by
      have := (Int.ediv_lt_iff_lt_mul hW (a := x) (b := -2)).mpr (by omega)
      omega
    have := Int.mul_le_mul_of_nonneg_left q (Int.natCast_nonneg n)
    omega
  · left
    have q : 2 ≤ x / W := (Int.le_ediv_iff_mul_le hW).mpr high
    have := Int.mul_le_mul_of_nonneg_left q (Int.natCast_nonneg n)
    omega

/-- **From groupings to corners.** A simulation of a grouping of a member is a simulation
seen from a corner. If the blocks have side `W`, the keys are encoded as the blank
configuration outside the square of half side `2W`. -/
theorem view_of_runs (h : 2 * m + 9 ≤ q) (hm : 0 < m) (hx : 0 < nx) (hy : 0 < ny) {W : Int}
    (run : RunsDrift F.step (iter (grouped hx hy (VN (lift h ψ)).step) n) W g dx dy) :
    0 < W ∧ ∃ E : View F ψ g n dx dy, ∀ k x y, ¬ Inside (2 * W.toNat) x y →
      E.E (plane (key hm k)) x y = E.E (plane (key hm 0)) (x % W) (y % W) := by
  obtain ⟨φ, E, hW, code⟩ := corner_of_runs hx hy run
  refine ⟨hW, E.restrict (toFin h) (toFin_injective h) (lift_step h ψ), fun k x y out => ?_⟩
  show E.E _ x y = E.E _ (x % W) (y % W)
  rw [code, code]
  simp only [enc, Int.emod_emod]
  congr 1
  funext i j
  show toFin h (plane (key hm k) _ _) = toFin h (plane (key hm 0) _ _)
  have blank : ∀ u v, plane (key hm 0) u v = .blank := by
    intro u v
    show quad empty empty empty empty (nonneg u) (nonneg v) _ _ = _
    cases nonneg u <;> cases nonneg v <;> rfl
  rw [blank, key_far]
  unfold Inside at out
  by_cases inX : -(2 * W) ≤ x ∧ x < 2 * W
  · exact .inr (far_group ny hy hW (by omega) j)
  · exact .inl (far_group nx hx hW (by omega) i)

/-! Counting the members. -/

/-- Some grouping of the member has a simulation by blocks of side at most `b`. -/
def Small (F : Automaton A) (h : 2 * m + 9 ≤ q) (b : Nat) (ψ : Table m m) : Prop :=
  ∃ (nx ny : Nat) (hx : 0 < nx) (hy : 0 < ny) (W : Int) (g : Nat) (dx dy : Int),
    RunsDrift F.step (grouped hx hy (VN (lift h ψ)).step) W g dx dy ∧ W.toNat ≤ b

/-- Some grouping of the member has a simulation in which at most `b` steps carry out some
positive number of steps of the member. -/
def Fast (F : Automaton A) (h : 2 * m + 9 ≤ q) (b : Nat) (ψ : Table m m) : Prop :=
  ∃ (nx ny : Nat) (hx : 0 < nx) (hy : 0 < ny) (W : Int) (g n : Nat) (dx dy : Int), 0 < n ∧
    RunsDrift F.step (iter (grouped hx hy (VN (lift h ψ)).step) n) W g dx dy ∧ g ≤ b

/-- Count the objects that have a record, if no two of them share one. -/
private theorem byRecord {X Y : Type} (c : Coded Y) (r : Y → X → Prop)
    (one : ∀ y x x', r y x → r y x' → x = x') : AtMost (fun x => ∃ y, r y x) c.m := by
  refine byCode c (fun x => Classical.choose x.property) fun x x' e => ?_
  have h := Classical.choose_spec x.property
  have h' := Classical.choose_spec x'.property
  have e : Classical.choose x.property = Classical.choose x'.property := e
  rw [← e] at h'
  exact Subtype.ext (one _ _ _ h h')

/-- **Few members have small blocks.** The side and the keys in the square of half side `2b`
determine the member. -/
theorem few_small (F : Automaton A) (a : Coded A) (h : 2 * m + 9 ≤ q) (hm : 0 < m) (b : Nat) :
    AtMost (Small F h b) (b * a.m ^ (96 * (b * b))) := by
  let c := (Coded.fin b).prod (windows a (2 * b))
  have size : c.m = b * a.m ^ (96 * (b * b)) := by
    show b * (windows a (2 * b)).m = _
    rw [windows_size, Nat.mul_mul_mul_comm]
    congr 2
    omega
  rw [← size]
  let r : (Fin b × (Fin 6 → Fin (2 * (2 * b)) → Fin (2 * (2 * b)) → A)) → Table m m → Prop :=
    fun (s, w) ψ => ∃ (g : Nat) (dx dy : Int) (E : View F ψ g 1 dx dy),
      (∀ k x y, ¬ Inside (2 * (s.val + 1)) x y → E.E (plane (key hm k)) x y =
        E.E (plane (key hm 0)) (x % ((s.val + 1 : Nat) : Int)) (y % ((s.val + 1 : Nat) : Int))) ∧
      window hm E (2 * b) = w
  refine (byRecord c r ?_).sub ?_
  · rintro ⟨s, w⟩ ψ ψ' ⟨g, dx, dy, E, wide, rfl⟩ ⟨g', dx', dy', E', wide', e⟩
    have hs := s.isLt
    have near : ∀ k x y, Inside (2 * (s.val + 1)) x y →
        E.E (plane (key hm k)) x y = E'.E (plane (key hm k)) x y := by
      intro k x y inside
      apply window_eq e.symm
      unfold Inside at inside ⊢
      omega
    apply rigid_orbit E E' hm
    intro k x y
    by_cases inside : Inside (2 * (s.val + 1)) x y
    · exact near k x y inside
    · rw [wide k x y inside, wide' k x y inside]
      apply near
      have x1 := Int.emod_nonneg x (show ((s.val + 1 : Nat) : Int) ≠ 0 by omega)
      have x2 := Int.emod_lt_of_pos x (show (0 : Int) < ((s.val + 1 : Nat) : Int) by omega)
      have y1 := Int.emod_nonneg y (show ((s.val + 1 : Nat) : Int) ≠ 0 by omega)
      have y2 := Int.emod_lt_of_pos y (show (0 : Int) < ((s.val + 1 : Nat) : Int) by omega)
      unfold Inside
      omega
  · rintro ψ ⟨nx, ny, hx, hy, W, g, dx, dy, run, le⟩
    obtain ⟨hW, E, wide⟩ := view_of_runs (n := 1) h hm hx hy run
    have side : W.toNat - 1 + 1 = W.toNat := by omega
    have cast : ((W.toNat : Nat) : Int) = W := by omega
    refine ⟨(⟨W.toNat - 1, by omega⟩, window hm E (2 * b)), g, dx, dy, E, ?_, rfl⟩
    simp only [side, cast]
    exact wide

/-- **Few members have short delays.** The delay, the translation and the keys in the square of
half side `8 R b` determine the member, whatever the grouping, the block side and the
number of simulated steps are. -/
theorem few_fast (F : Automaton A) (a : Coded A) {R : Nat}
    (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R)
    (h : 2 * m + 9 ≤ q) (hm : 2 ≤ m) (b : Nat) :
    AtMost (Fast F h b) (b * ((2 * (R * b)) * (2 * (R * b))) * a.m ^ (1536 * ((R * b) * (R * b)))) := by
  have hm0 : 0 < m := by omega
  let c := ((Coded.fin b).prod ((Coded.fin (2 * (R * b))).prod (Coded.fin (2 * (R * b))))).prod
    (windows a (8 * (R * b)))
  have size : c.m = b * ((2 * (R * b)) * (2 * (R * b))) * a.m ^ (1536 * ((R * b) * (R * b))) := by
    show b * ((2 * (R * b)) * (2 * (R * b))) * (windows a (8 * (R * b))).m = _
    rw [windows_size, Nat.mul_mul_mul_comm 8]
    congr 2
    omega
  rw [← size]
  let r : ((Fin b × (Fin (2 * (R * b)) × Fin (2 * (R * b)))) ×
      (Fin 6 → Fin (2 * (8 * (R * b))) → Fin (2 * (8 * (R * b))) → A)) → Table m m → Prop :=
    fun ((s, u, v), w) ψ => ∃ (n : Nat) (dx dy : Int) (E : View F ψ (s.val + 1) n dx dy), 0 < n ∧
      dx = u.val - (R * b : Nat) ∧ dy = v.val - (R * b : Nat) ∧
      window hm0 E (8 * (R * b)) = w
  refine (byRecord c r ?_).sub ?_
  · rintro ⟨⟨s, u, v⟩, w⟩ ψ ψ' ⟨n, dx, dy, E, hn, rfl, rfl, rfl⟩ ⟨n', dx', dy', E', hn', rfl, rfl, e⟩
    have le : R * (s.val + 1) ≤ R * b := Nat.mul_le_mul_left R s.isLt
    apply rigid E E' hn hn' radius rfl hm hm0
    intro k x y inside
    apply window_eq e.symm
    unfold Inside at inside ⊢
    omega
  · rintro ψ ⟨nx, ny, hx, hy, W, g, n, dx, dy, hn, run, le⟩
    obtain ⟨hW, E, _⟩ := view_of_runs h hm0 hx hy run
    have hg : 0 < g := run.choose_spec.2.1
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have short := shift_short E hn radius rfl hm
    have reach : R * (g + 1) ≤ R * b := Nat.mul_le_mul_left R le
    exact ⟨((⟨g, by omega⟩, ⟨(dx + (R * b : Nat)).toNat, by omega⟩, ⟨(dy + (R * b : Nat)).toNat, by omega⟩),
      window hm0 E (8 * (R * b))), n, dx, dy, E, hn, by simp only []; omega, by simp only []; omega, rfl⟩

#print axioms rigid_orbit
#print axioms few_small
#print axioms few_fast
end CA.ReadoutFamily

namespace CA.GroupedLower
open BlockLower Typical Readout TargetGrouping ReadoutFamily

private def binary : Coded Bool :=
  ⟨2, fun v => if v then 1 else 0, fun i => i == 1, fun v => by cases v <;> rfl⟩

/-! Arithmetic. -/

private theorem root (c D : Nat) (hc : 0 < c) :
    ∃ b, c * (b * b) ≤ D ∧ D < c * ((b + 1) * (b + 1)) := by
  have step : ∀ n, ∃ b, b ≤ n ∧ c * (b * b) ≤ D ∧ (D < c * ((b + 1) * (b + 1)) ∨ b = n) := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.le_refl _, by omega, Or.inr rfl⟩
    | succ n ih =>
      obtain ⟨b, le, lo, hi | rfl⟩ := ih
      · exact ⟨b, by omega, lo, Or.inl hi⟩
      · by_cases next : D < c * ((b + 1) * (b + 1))
        · exact ⟨b, by omega, lo, Or.inl next⟩
        · exact ⟨b + 1, Nat.le_refl _, by omega, Or.inr rfl⟩
  obtain ⟨b, _, lo, hi | rfl⟩ := step (D + 1)
  · exact ⟨b, lo, hi⟩
  · have h1 : (D + 1) * 1 ≤ (D + 1) * (D + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 1 * ((D + 1) * (D + 1)) ≤ c * ((D + 1) * (D + 1)) := Nat.mul_le_mul_right _ hc
    omega

private theorem small_records (b : Nat) : b * 2 ^ (96 * (b * b)) ≤ 2 ^ (97 * (b * b)) := by
  have h : b ≤ 2 ^ (b * b) :=
    Nat.le_trans (Nat.le_mul_self b) (Nat.le_of_lt Nat.lt_two_pow_self)
  calc
    b * 2 ^ (96 * (b * b)) ≤ 2 ^ (b * b) * 2 ^ (96 * (b * b)) := Nat.mul_le_mul_right _ h
    _ = 2 ^ (97 * (b * b)) := by
      rw [← Nat.pow_add]
      congr 1
      omega

private theorem fast_records (b : Nat) :
    b * ((2 * (1 * b)) * (2 * (1 * b))) * 2 ^ (1536 * ((1 * b) * (1 * b))) ≤ 2 ^ (1541 * (b * b)) := by
  have h : b ≤ 2 ^ (b * b) :=
    Nat.le_trans (Nat.le_mul_self b) (Nat.le_of_lt Nat.lt_two_pow_self)
  have h2 : 2 * b ≤ 2 ^ (2 * (b * b)) := by
    have := Nat.le_mul_self b
    exact Nat.le_trans (Nat.mul_le_mul_left 2 this) (Nat.le_of_lt Nat.lt_two_pow_self)
  rw [Nat.one_mul]
  calc
    b * ((2 * b) * (2 * b)) * 2 ^ (1536 * (b * b))
        ≤ 2 ^ (b * b) * (2 ^ (2 * (b * b)) * 2 ^ (2 * (b * b))) * 2 ^ (1536 * (b * b)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h (Nat.mul_le_mul h2 h2))
    _ = 2 ^ (1541 * (b * b)) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega

private theorem shrink {q : Nat} (hq : 13 ≤ q) :
    q ^ 5 * q.log2 ≤ 67228 * (((q - 9) / 2) ^ 5 * ((q - 9) / 2).log2) := by
  generalize hm : (q - 9) / 2 = m
  have two : 2 ≤ m := by omega
  have le : q ≤ 7 * m := by omega
  have bits : 1 ≤ m.log2 := by
    apply Nat.le_of_not_lt
    rw [Nat.log2_lt (by omega)]
    omega
  have top : q.log2 < m.log2 + 4 := by
    rw [Nat.log2_lt (by omega)]
    have := @Nat.lt_log2_self m
    rw [show m.log2 + 4 = (m.log2 + 1) + 3 from rfl, Nat.pow_add]
    omega
  have pow : q ^ 5 ≤ 16807 * m ^ 5 := by
    have := Nat.pow_le_pow_left le 5
    rwa [Nat.mul_pow] at this
  calc
    q ^ 5 * q.log2 ≤ (16807 * m ^ 5) * (4 * m.log2) := Nat.mul_le_mul pow (by omega)
    _ = 67228 * (m ^ 5 * m.log2) := by
      rw [show 67228 = 16807 * 4 by decide]
      ac_rfl

/-- **One member is hard in both ways.** At most a quarter of the members of the family have a
grouping with a simulation by small blocks, and at most a quarter have one with a short delay. -/
theorem hard_member (F : Automaton Bool) (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ 1 ∧ p.2.natAbs ≤ 1)
    {m q : Nat} (hm : 2 ≤ m) (h : 2 * m + 9 ≤ q) :
    ∃ ψ : Table m m, ∀ {nx ny : Nat} (hx : 0 < nx) (hy : 0 < ny) (W : Int) (g : Nat) (dx dy : Int),
      (RunsDrift F.step (grouped hx hy (VN (lift h ψ)).step) W g dx dy →
        m ^ 5 * m.log2 ≤ 98 * W.toNat ^ 2) ∧
      (∀ n, 0 < n → RunsDrift F.step (iter (grouped hx hy (VN (lift h ψ)).step) n) W g dx dy →
        m ^ 5 * m.log2 ≤ 1542 * g ^ 2) := by
  generalize hD : m ^ 5 * m.log2 = D
  have bits : 1 ≤ m.log2 := by
    apply Nat.le_of_not_lt
    rw [Nat.log2_lt (by omega)]
    omega
  have large : 32 ≤ D := by
    rw [← hD]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hm 5) bits
  have members : 2 ^ D ≤ m ^ (m ^ 5) := by
    rw [← hD, Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  obtain ⟨b, lo, hi⟩ := root 97 (D - 2) (by decide)
  obtain ⟨c, lo', hi'⟩ := root 1541 (D - 2) (by decide)
  have small := (few_small F binary h (by omega) b).mono
    (Nat.le_trans (small_records b) (Nat.pow_le_pow_right (by decide) lo))
  have fast := (few_fast F binary radius h hm c).mono
    (Nat.le_trans (fast_records c) (Nat.pow_le_pow_right (by decide) lo'))
  have other : ∃ ψ : Table m m, ¬ (Small F h b ψ ∨ Fast F h c ψ) := by
    apply Classical.byContradiction
    intro none
    have all : ∀ ψ : Table m m, Small F h b ψ ∨ Fast F h c ψ := fun ψ =>
      Classical.byContradiction fun no => none ⟨ψ, no⟩
    obtain ⟨name, one⟩ := small.union fast
    have le := BlockLower.count (tables_full m m) (Coded.fin _)
      (fun ψ => name ⟨ψ, all ψ⟩) (fun ψ ψ' e => congrArg Subtype.val (one e))
    rw [tables_size] at le
    have le : m ^ (m ^ 5) ≤ 2 ^ (D - 2) + 2 ^ (D - 2) := le
    have twice : 2 ^ D = 4 * 2 ^ (D - 2) := by
      rw [show D = (D - 2) + 2 by omega, Nat.pow_add, Nat.mul_comm]
      rfl
    have := Nat.pow_pos (n := D - 2) (show 0 < 2 by decide)
    omega
  obtain ⟨ψ, no⟩ := other
  refine ⟨ψ, fun {nx ny} hx hy W g dx dy => ⟨fun run => ?_, fun n hn run => ?_⟩⟩
  · have big : b + 1 ≤ W.toNat := Nat.lt_of_not_le fun le =>
      no (.inl ⟨nx, ny, hx, hy, W, g, dx, dy, run, le⟩)
    have sq := Nat.mul_le_mul big big
    have one : 1 ≤ (b + 1) * (b + 1) := Nat.mul_le_mul (show 1 ≤ b + 1 by omega) (show 1 ≤ b + 1 by omega)
    rw [Nat.pow_two]
    omega
  · have big : c + 1 ≤ g := Nat.lt_of_not_le fun le =>
      no (.inr ⟨nx, ny, hx, hy, W, g, n, dx, dy, hn, run, le⟩)
    have sq := Nat.mul_le_mul big big
    have one : 1 ≤ (c + 1) * (c + 1) := Nat.mul_le_mul (show 1 ≤ c + 1 by omega) (show 1 ≤ c + 1 by omega)
    rw [Nat.pow_two]
    omega

/-- **Block and delay under grouping, in a binary host.** For a binary host of radius one and
every `q` there is a labelled cross rule on `q` symbols with the following property. Every
exact simulation of every rectangular grouping of it, with any translation, has blocks of at
least `q^5 log q` cells, up to a constant. The square of its delay is as large, even if one
round carries out several steps of the rule. -/
theorem hard_costs (F : Automaton Bool) (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ 1 ∧ p.2.natAbs ≤ 1)
    (q : Nat) :
    ∃ f : Table q q, ∀ {nx ny : Nat} (hx : 0 < nx) (hy : 0 < ny) (W : Int) (T : Nat) (dx dy : Int),
      (RunsDrift F.step (grouped hx hy (VN f).step) W T dx dy →
        q ^ 5 * q.log2 ≤ 6588344 * W.toNat ^ 2) ∧
      (∀ n, 0 < n → RunsDrift F.step (iter (grouped hx hy (VN f).step) n) W T dx dy →
        q ^ 5 * q.log2 ≤ 103665576 * T ^ 2) := by
  by_cases hq : 13 ≤ q
  · have fits : 2 * ((q - 9) / 2) + 9 ≤ q := by omega
    obtain ⟨ψ, hard⟩ := hard_member F radius (show 2 ≤ (q - 9) / 2 by omega) fits
    have small := shrink hq
    refine ⟨lift fits ψ, fun hx hy W T dx dy => ⟨fun run => ?_, fun n hn run => ?_⟩⟩
    · have := (hard hx hy W T dx dy).1 run
      omega
    · have := (hard hx hy W T dx dy).2 n hn run
      omega
  · have le : q ^ 5 * q.log2 ≤ 12 ^ 5 * 4 := by
      apply Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 5)
      by_cases q0 : q = 0
      · subst q0
        decide
      · exact Nat.le_of_lt ((Nat.log2_lt q0).mpr (by omega))
    refine ⟨fun o _ _ _ _ => o, fun hx hy W T dx dy => ⟨fun run => ?_, fun n hn run => ?_⟩⟩
    · have hW := run.choose_spec.1
      have : 1 ≤ W.toNat ^ 2 := Nat.pow_pos (by omega)
      omega
    · have : 1 ≤ T ^ 2 := Nat.pow_pos run.choose_spec.2.1
      omega

#print axioms hard_member
#print axioms hard_costs
end CA.GroupedLower
