import Universal.MeshSim
import Universal.TargetGrouping

/-! The simulation of a grouping by the mesh automaton, and its dimensions.

For `q` states put `k = log₂ q + 1`. A slot has `H = 2^u` rows with `64 k < H ≤ 128 k`, the
block is a square of side `W = 4^t`, and half of its `R * W = W² / H` slots hold simulated
cells. The exponent `t` is the least for which the table fits, up to a constant. The program
has fewer than `120 W` commands, so a round takes `121 W` steps. -/
namespace CA.Mesh
open TargetGrouping BlockLower
open Conveyor (tuples tuples_size eq_of_bits)

section runs
variable {q : Nat} {g : Geo}

/-- The state bit in row `l` of the block of a group. -/
def groupBit (g : Geo) (s : Fin g.W → Fin (g.R / 2) → Fin q) (x l : Nat) : Bool :=
  if h : (l / g.H % 2 = 0 ∧ g.τ ≤ l % g.H ∧ l % g.H < g.kq) ∧ x < g.W ∧ l / g.H / 2 < g.R / 2 then
    (s ⟨x, h.2.1⟩ ⟨l / g.H / 2, h.2.2⟩).val.testBit ((l % g.H - g.τ) % g.k) else false

/-- The block of a group of `W` by `R / 2` cells. -/
def block (B : Nat) (g : Geo) (f : Table q q) (s : Fin g.W → Fin (g.R / 2) → Fin q) (x y : Int) : Cell B :=
  ⟨statP g (tkC g q) (tvC g f) x y, rest (groupBit g s x.toNat (low g.Y y)),
    0, decide (y % (g.Y : Int) = 0), fun b => progAt g (b.val * g.Y + ((-y) % (g.Y : Int)).toNat)⟩

theorem enc_blockM {B : Nat} (ok : g.Ok) (square : g.W = g.Y) (f : Table q q) (c : Config (Fin q)) :
    enc (g.W : Int) (block B g f) (pack g.W (g.R / 2) c) = host B g f c := by
  have hW := ok.W
  have rows := ok.rows
  funext x y
  have x0 := Int.emod_nonneg x (show (g.W : Int) ≠ 0 by omega)
  have x1 := Int.emod_lt_of_pos x (show (0 : Int) < g.W by omega)
  have l := low_lt (show 0 < g.Y by omega) y
  have ly : low g.Y (y % (g.Y : Int)) = low g.Y y := by unfold low; rw [Int.emod_emod]
  have hr : low g.Y y / g.H < g.R := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact l)
  show block B g f (pack g.W (g.R / 2) c (x / _) (y / _)) (x % _) (y % _) = _
  rw [show y / (g.W : Int) = y / (g.Y : Int) by rw [square], show y % (g.W : Int) = y % (g.Y : Int) by rw [square]]
  unfold block host start
  rw [ly, Int.emod_emod]
  have st' : statP g (tkC g q) (tvC g f) (x % (g.W : Int)) (y % (g.Y : Int)) = statP g (tkC g q) (tvC g f) x y := by
    unfold statP; rw [ly, Int.emod_emod]
  have neg : (-(y % (g.Y : Int))) % (g.Y : Int) = (-y) % (g.Y : Int) := by
    have := Int.mul_ediv_add_emod y g.Y
    rw [show -y = -(y % (g.Y : Int)) + g.Y * (-(y / (g.Y : Int))) by rw [Int.mul_neg]; omega, Int.add_mul_emod_self_left]
  rw [st', neg]
  congr 2
  unfold stC groupBit
  by_cases h : low g.Y y / g.H % 2 = 0 ∧ g.τ ≤ low g.Y y % g.H ∧ low g.Y y % g.H < g.kq
  · rw [dite_eq_left ⟨h, by omega, by omega⟩, ifp h]
    unfold pack
    have ex : (g.W : Int) * (x / (g.W : Int)) + ((x % (g.W : Int)).toNat : Int) = x := by
      rw [Int.toNat_of_nonneg x0]; exact Int.mul_ediv_add_emod x _
    simp only [ex]
  · rw [dite_eq_right fun z => h z.1, ifn h]

theorem block_injectiveM {B : Nat} (ok : g.Ok) (square : g.W = g.Y) (hq : q ≤ 2 ^ g.k) (f : Table q q) :
    BlockInjective (g.W : Int) (block B g f) := by
  intro s t h
  funext a b
  apply Fin.ext
  apply eq_of_bits (Nat.lt_of_lt_of_le (s a b).isLt hq) (Nat.lt_of_lt_of_le (t a b).isLt hq)
  intro j hj
  have ha := a.isLt
  have hb := b.isLt
  have rows := ok.rows
  have kqd : g.kq = g.τ + 5 * g.k := rfl
  have qk := g.qk
  have hi : g.τ + j < g.H := by have := ok.kkH; omega
  have hr : 2 * b.val < g.R := by omega
  have row := Geo.row_lt (g := g) hr hi
  have e := h (a.val : Int) ((2 * b.val * g.H + (g.τ + j) : Nat) : Int) (by omega) (by omega) (by omega) (by omega)
  have lo : low g.Y ((2 * b.val * g.H + (g.τ + j) : Nat) : Int) = 2 * b.val * g.H + (g.τ + j) := by
    have := low_block (J := 0) row
    rwa [Int.mul_zero, Int.zero_add] at this
  have e' := congrArg (fun c : Cell B => c.dyn.st) e
  simp only [block, rest, groupBit, lo, (split_join (2 * b.val) hi).1, (split_join (2 * b.val) hi).2, Int.toNat_natCast] at e'
  have cond : (2 * b.val % 2 = 0 ∧ g.τ ≤ g.τ + j ∧ g.τ + j < g.kq) ∧ a.val < g.W ∧ 2 * b.val / 2 < g.R / 2 :=
    ⟨⟨by omega, by omega, by omega⟩, ha, by omega⟩
  rw [dite_eq_left cond, dite_eq_left cond] at e'
  have half : (⟨2 * b.val / 2, cond.2.2⟩ : Fin (g.R / 2)) = b := Fin.ext (by show 2 * b.val / 2 = b.val; omega)
  rw [half, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hj] at e'
  exact e'

/-- **The mesh automaton simulates a grouping of every cross rule.** -/
theorem mesh_runs {B : Nat} (ok : g.Ok) (square : g.W = g.Y) (hq : q ≤ 2 ^ g.k) (fit : 6 * g.H + 2 ≤ g.Y)
    (tab : q ^ 5 ≤ g.R / 2 * g.W) (len : (prog g).length ≤ B * g.Y) (hy : 0 < g.R / 2) (f : Table q q) :
    Runs (mesh B).step (grouped ok.W hy (VN f).step) (g.W : Int) ((B + 1) * g.W) := by
  have hW := ok.W
  rw [runs_grouped_iff]
  refine ⟨block B g f, by omega, Nat.mul_pos (Nat.succ_pos _) hW, block_injectiveM ok square hq f, fun c => ?_⟩
  rw [enc_blockM ok square, enc_blockM ok square, square]
  exact mesh_round ok hq fit (by rw [tuples_size]; exact tab) len f c
end runs

/-! ### Dimensions -/
section size

theorem prog_length (g : Geo) (fit : 6 * g.H + 2 ≤ g.Y) : (prog g).length =
    (g.Y + 6 * g.H + 3) + 2 * (8 * ((g.R + 2) * (3 * g.H + 2)) + 9 * (g.W + 2) + 8) +
      (2 * (g.W + 2) + 2 * ((g.R + 2) * (3 * g.H + 2))) + 1 + (2 * (g.kk - g.τ) + 4) := by
  simp only [prog, midP, List.length_append, loadP_length fit, sortP_length, floodP_length, endP_length, List.length_cons,
    List.length_nil]
  omega

def expU (k : Nat) : Nat := k.log2 + 7
def expT (k : Nat) : Nat := (5 * k + expU k + 4) / 4 + 5

/-- The dimensions for states of `k` bits. -/
def geo (k : Nat) : Geo where
  k := k
  τ := 2 * expT k
  α := 4 * expT k
  H := 2 ^ expU k
  s := 2 ^ expT k
  R := 2 ^ (2 * expT k - expU k)

theorem geo_facts {k : Nat} (hk : 0 < k) :
    (geo k).Ok ∧ (geo k).W = (geo k).Y ∧ 6 * (geo k).H + 2 ≤ (geo k).Y ∧ (prog (geo k)).length ≤ 120 * (geo k).Y ∧
    0 < (geo k).R / 2 ∧ 2 ^ (5 * k) ≤ (geo k).R / 2 * (geo k).W ∧
    (geo k).W ^ 2 = 2 * (geo k).H * ((geo k).W * ((geo k).R / 2)) ∧ 64 * k < (geo k).H ∧ (geo k).H ≤ 128 * k ∧
    (geo k).W ^ 2 ≤ 2 ^ 24 * (2 ^ (5 * k) * (geo k).H) := by
  have lk : k.log2 < k := (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
  have low' : 2 ^ k.log2 ≤ k := Nat.log2_self_le (by omega)
  have high : k < 2 ^ (k.log2 + 1) := Nat.lt_log2_self
  generalize hu : expU k = u
  generalize ht : expT k = t
  have eu : u = k.log2 + 7 := hu.symm
  have et : t = (5 * k + u + 4) / 4 + 5 := by rw [← ht, expT, hu]
  have H1 : 64 * k < 2 ^ u := by
    rw [eu, show k.log2 + 7 = k.log2 + 1 + 6 by omega, Nat.pow_add]; omega
  have H2 : 2 ^ u ≤ 128 * k := by rw [eu, Nat.pow_add]; omega
  have ut : u ≤ t := by omega
  have gW : (geo k).W = 2 ^ (2 * t) := by
    show 2 ^ expT k * 2 ^ expT k = _
    rw [ht, ← Nat.pow_add]; congr 1; omega
  have gH : (geo k).H = 2 ^ u := by show 2 ^ expU k = _; rw [hu]
  have gR : (geo k).R = 2 ^ (2 * t - u) := by show 2 ^ (2 * expT k - expU k) = _; rw [hu, ht]
  have gs : (geo k).s = 2 ^ t := by show 2 ^ expT k = _; rw [ht]
  have gk : (geo k).k = k := rfl
  have gτ : (geo k).τ = 2 * t := by show 2 * expT k = _; rw [ht]
  have gα : (geo k).α = 4 * t := by show 4 * expT k = _; rw [ht]
  have gY : (geo k).Y = 2 ^ (2 * t) := by
    show (geo k).R * (geo k).H = _
    rw [gR, gH, ← Nat.pow_add]; congr 1; omega
  have gkk : (geo k).kk = 6 * t + 5 * k := by
    show (geo k).τ + 5 * (geo k).k + (geo k).α = _
    rw [gτ, gα, gk]; omega
  have half : (geo k).R = 2 * 2 ^ (2 * t - u - 1) := by
    rw [gR, show 2 * t - u = (2 * t - u - 1) + 1 by omega, Nat.pow_succ]
    rw [Nat.mul_comm, Nat.add_sub_cancel]
  have half' : (geo k).R / 2 = 2 ^ (2 * t - u - 1) := by rw [half]; exact Nat.mul_div_cancel_left _ (by decide)
  have room : 6 * t + 10 * k ≤ 2 ^ u := by omega
  have big : 8 * 2 ^ u ≤ 2 ^ (2 * t) := by
    rw [show 8 = 2 ^ 3 from rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have small : 64 * (geo k).R ≤ 2 ^ (2 * t) := by
    rw [gR, show 64 = 2 ^ 6 from rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have fit : 6 * (geo k).H + 2 ≤ (geo k).Y := by rw [gH, gY]; omega
  have ok : (geo k).Ok := by
    refine ⟨hk, by rw [gs]; exact Nat.two_pow_pos _, ?_, ⟨2 ^ (t - u), ?_⟩, by omega, by rw [gR]; exact Nat.two_pow_pos _, ?_, ?_, ?_, ?_⟩
    · rw [gs, show t = (t - 1) + 1 by omega, Nat.pow_succ]; exact Nat.mul_mod_left _ _
    · rw [gR, gs, ← Nat.pow_add]; congr 1; omega
    · rw [gkk, gH, gk]; omega
    · rw [gW, gτ]; exact Nat.le_refl _
    · rw [gR, gτ]; exact Nat.pow_le_pow_right (by decide) (by omega)
    · rw [gR, gW, gα, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨ok, by rw [gW, gY], fit, ?_, by rw [half']; exact Nat.two_pow_pos _, ?_, ?_, by rw [gH]; exact H1, by rw [gH]; exact H2, ?_⟩
  · rw [prog_length _ fit]
    have rh : ((geo k).R + 2) * (3 * (geo k).H + 2) = 3 * (geo k).Y + 2 * (geo k).R + 6 * (geo k).H + 4 := by
      show _ = 3 * ((geo k).R * (geo k).H) + _ + _ + _
      rw [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (geo k).R 3, Nat.mul_assoc]; omega
    have kkH := ok.kkH
    rw [rh]
    rw [gH] at kkH ⊢
    rw [gW, gY]
    omega
  · rw [half', gW, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [half', gW, gH, ← Nat.pow_mul, ← Nat.pow_add, show 2 * 2 ^ u = 2 ^ (u + 1) by rw [Nat.pow_succ, Nat.mul_comm], ← Nat.pow_add]
    congr 1; omega
  · rw [gW, gH, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- **The mesh automaton is cheap in every respect.** For every cross rule on `q ≥ 2` states some
grouping into `nx * ny` cells is simulated by blocks of side `W` in `121 W` steps, where the
block has order `log q` cells for each simulated cell, order `q^5 log q` cells in all, and
serves at most order `q^5` simulated cells. -/
theorem mesh_costs {q : Nat} (hq : 2 ≤ q) (f : Table q q) :
    ∃ (nx ny : Nat) (hx : 0 < nx) (hy : 0 < ny) (W : Nat),
      Runs (mesh 120).step (grouped hx hy (VN f).step) (W : Int) (121 * W) ∧
      W ^ 2 ≤ 512 * q.log2 * (nx * ny) ∧ W ^ 2 ≤ 2 ^ 37 * (q ^ 5 * q.log2) ∧ nx * ny ≤ 2 ^ 37 * q ^ 5 := by
  have bits' : 1 ≤ q.log2 := by
    apply Nat.le_of_not_lt
    rw [Nat.log2_lt (by omega)]; omega
  obtain ⟨ok, square, fit, len, half, tab, area, h1, h2, side⟩ := geo_facts (k := q.log2 + 1) (Nat.succ_pos _)
  have pow : 2 ^ (5 * (q.log2 + 1)) ≤ 32 * q ^ 5 := by
    have h : 2 ^ (q.log2 + 1) ≤ 2 * q := by rw [Nat.pow_succ]; have := Nat.log2_self_le (show q ≠ 0 by omega); omega
    have := Nat.pow_le_pow_left h 5
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm] at this
    exact this
  have q5 : q ^ 5 ≤ 2 ^ (5 * (q.log2 + 1)) := by
    rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) 5
  have run := mesh_runs (B := 120) ok square (Nat.le_of_lt Nat.lt_log2_self) fit (Nat.le_trans q5 tab) len half f
  have H2 : (geo (q.log2 + 1)).H ≤ 256 * q.log2 := by omega
  have whole : (geo (q.log2 + 1)).W ^ 2 ≤ 2 ^ 37 * (q ^ 5 * q.log2) := by
    have m := Nat.mul_le_mul pow H2
    have e : 32 * q ^ 5 * (256 * q.log2) = 2 ^ 13 * (q ^ 5 * q.log2) := by
      rw [Nat.mul_mul_mul_comm]
    rw [e] at m
    have := Nat.le_trans side (Nat.mul_le_mul_left (2 ^ 24) m)
    rwa [← Nat.mul_assoc, ← Nat.pow_add] at this
  refine ⟨_, _, ok.W, half, _, run, ?_, whole, ?_⟩
  · rw [area]
    exact Nat.mul_le_mul_right _ (by omega)
  · -- each simulated cell occupies more than `log q` cells
    rw [area] at whole
    apply (Nat.mul_le_mul_left_iff (show 0 < q.log2 from bits')).mp
    have e : q.log2 * (2 ^ 37 * q ^ 5) = 2 ^ 37 * (q ^ 5 * q.log2) := by ac_rfl
    rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) whole

#print axioms mesh_costs
end size
end CA.Mesh
