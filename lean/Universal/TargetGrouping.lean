import Universal.BlockLower
import Universal.Plane

/-! Grouping of the target.

`pack nx ny` reads an `nx × ny` rectangle of target cells as one cell. The
grouping of a global map is its conjugate by `pack`. An exact block simulation
of the grouping is an injective bulking simulation in which the target is
rescaled in space only.

The module proves three facts that do not depend on any particular host.

* The grouping of a cross rule is again a cross rule (`grouped_vn`).
* A simulation of a grouping transfers through every simulation of the
  simulating automaton, in particular to every universal host (`transfer`,
  `universal_host`).
* A block of side `W` over an alphabet of `a` symbols that encodes `nx × ny`
  cells of a `q`-symbol target has `q^(nx*ny) ≤ a^(W*W)`, even with drift
  (`area_lower`, `grouped_area_lower`). -/
namespace CA.TargetGrouping
open BlockLower

variable {S A B : Type} {nx ny : Nat}

/-- Entry `(i,j)` of packed cell `(X,Y)` is target cell `(nx*X+i, ny*Y+j)`. -/
def pack (nx ny : Nat) (c : Config S) : Config (Fin nx → Fin ny → S) :=
  fun X Y i j => c (nx * X + i.val) (ny * Y + j.val)

private theorem residue (n : Nat) (hn : 0 < n) (x : Int) : (x % (n : Int)).toNat < n := by
  have h1 := Int.emod_nonneg x (show (n : Int) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x (show (0 : Int) < n by omega)
  omega

def unpack (hx : 0 < nx) (hy : 0 < ny) (C : Config (Fin nx → Fin ny → S)) : Config S :=
  fun x y => C (x / nx) (y / ny) ⟨(x % (nx : Int)).toNat, residue nx hx x⟩
    ⟨(y % (ny : Int)).toNat, residue ny hy y⟩

private theorem split (n : Nat) (hn : 0 < n) (x : Int) :
    (n : Int) * (x / n) + ((x % (n : Int)).toNat : Int) = x := by
  have h1 := Int.emod_nonneg x (show (n : Int) ≠ 0 by omega)
  rw [Int.toNat_of_nonneg h1]
  exact Int.mul_ediv_add_emod x n

theorem unpack_pack (hx : 0 < nx) (hy : 0 < ny) (c : Config S) :
    unpack hx hy (pack nx ny c) = c := by
  funext x y
  simp only [unpack, pack, split nx hx x, split ny hy y]

private theorem locate (n : Nat) (X : Int) (i : Fin n) :
    ((n : Int) * X + i.val) / n = X ∧ ((n : Int) * X + i.val) % n = i.val := by
  have lo : (0 : Int) ≤ (i.val : Int) := Int.natCast_nonneg _
  have hi : (i.val : Int) < n := by have := i.isLt; omega
  have ne : (n : Int) ≠ 0 := by omega
  rw [Int.add_comm]
  exact ⟨by rw [Int.add_mul_ediv_left _ _ ne, Int.ediv_eq_zero_of_lt lo hi, Int.zero_add],
    by rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt lo hi]⟩

/-- Read one target cell of an unpacked configuration. -/
theorem unpack_at (hx : 0 < nx) (hy : 0 < ny) (C : Config (Fin nx → Fin ny → S))
    (X Y : Int) (i : Fin nx) (j : Fin ny) :
    unpack hx hy C (nx * X + i.val) (ny * Y + j.val) = C X Y i j := by
  obtain ⟨dx, mx⟩ := locate nx X i
  obtain ⟨dy, my⟩ := locate ny Y j
  have ex : (⟨(((nx : Int) * X + i.val) % nx).toNat, residue nx hx _⟩ : Fin nx) = i :=
    Fin.ext (by simp only [mx, Int.toNat_natCast])
  have ey : (⟨(((ny : Int) * Y + j.val) % ny).toNat, residue ny hy _⟩ : Fin ny) = j :=
    Fin.ext (by simp only [my, Int.toNat_natCast])
  simp only [unpack]
  rw [ex, ey, dx, dy]

theorem pack_unpack (hx : 0 < nx) (hy : 0 < ny) (C : Config (Fin nx → Fin ny → S)) :
    pack nx ny (unpack hx hy C) = C := by
  funext X Y i j
  exact unpack_at hx hy C X Y i j

/-- The `nx × ny` grouping of a global map. -/
def grouped (hx : 0 < nx) (hy : 0 < ny) (f : Config S → Config S) :
    Config (Fin nx → Fin ny → S) → Config (Fin nx → Fin ny → S) :=
  fun C => pack nx ny (f (unpack hx hy C))

theorem grouped_pack (hx : 0 < nx) (hy : 0 < ny) (f : Config S → Config S) (c : Config S) :
    grouped hx hy f (pack nx ny c) = pack nx ny (f c) := by
  simp only [grouped, unpack_pack]

/-- Iterating the grouping is the grouping of the iterate. -/
theorem iter_grouped (hx : 0 < nx) (hy : 0 < ny) (f : Config S → Config S) (n : Nat)
    (c : Config S) :
    iter (grouped hx hy f) n (pack nx ny c) = pack nx ny (iter f n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [iter, grouped_pack, ih, iter]

/-- An exact block simulation of a grouping, stated on target configurations:
the packed code `Φ` is injective on blocks and commutes with one target step. -/
theorem runs_grouped_iff (hx : 0 < nx) (hy : 0 < ny) {F : Config A → Config A}
    {f : Config S → Config S} {W : Int} {T : Nat} :
    Runs F (grouped hx hy f) W T ↔
      ∃ Φ : (Fin nx → Fin ny → S) → Int → Int → A, 0 < W ∧ 0 < T ∧ BlockInjective W Φ ∧
        ∀ c : Config S, iter F T (enc W Φ (pack nx ny c)) = enc W Φ (pack nx ny (f c)) := by
  constructor
  · rintro ⟨Φ, hW, hT, inj, run⟩
    exact ⟨Φ, hW, hT, inj, fun c => by rw [run, grouped_pack]⟩
  · rintro ⟨Φ, hW, hT, inj, run⟩
    refine ⟨Φ, hW, hT, inj, fun C => ?_⟩
    have h := run (unpack hx hy C)
    rwa [pack_unpack] at h

/-- A simulation of a grouping passes to every automaton that simulates the simulator.
Block sides and delays multiply. -/
theorem transfer (hx : 0 < nx) (hy : 0 < ny) {F : Config A → Config A} {G : Config B → Config B}
    {f : Config S → Config S} {s W : Int} {t T : Nat}
    (host : Runs F G s t) (run : Runs G (grouped hx hy f) W T) :
    Runs F (grouped hx hy f) (s * W) (t * T) :=
  host.trans run

/-- Every universal host simulates a fixed automaton `G` at one fixed cost `(s,t)`.
Each grouped simulation in `G` then gives one in the host, whatever the target,
the grouping and the block side. -/
theorem universal_host {F : Automaton A} (univ : IntrinsicallyUniversal F)
    {n : Nat} (G : Automaton (Fin n)) :
    ∃ (s : Int) (t : Nat), 0 < s ∧ 0 < t ∧
      ∀ {S : Type} {nx ny : Nat} (hx : 0 < nx) (hy : 0 < ny) (f : Config S → Config S)
        (W : Int) (T : Nat),
        Runs G.step (grouped hx hy f) W T → Runs F.step (grouped hx hy f) (s * W) (t * T) := by
  obtain ⟨s, t, host⟩ := univ n G
  have hs : 0 < s := by obtain ⟨_, h, _⟩ := host; exact h
  have ht : 0 < t := by obtain ⟨_, _, h, _⟩ := host; exact h
  exact ⟨s, t, hs, ht, fun hx hy f W T run => transfer hx hy host run⟩

/-- The pigeonhole bound for any exact block code, with or without drift:
distinct target symbols need distinct blocks. -/
theorem area_lower (a : Coded A) (b : Coded B) (full : BlockLower.Full b)
    {F : Config A → Config A} {G : Config B → Config B} {W : Int} {T : Nat} {dx dy : Int}
    (run : RunsDrift F G W T dx dy) : b.m ≤ a.m ^ (W.toNat * W.toNat) := by
  obtain ⟨φ, hW, _, inj, _⟩ := run
  let n := W.toNat
  let code : B → (Fin n → Fin n → A) := fun s i j => φ s i.val j.val
  have one : Function.Injective code := by
    intro s t e
    apply inj
    intro i j hi hi' hj hj'
    have h := congrFun (congrFun e ⟨i.toNat, by omega⟩) ⟨j.toNat, by omega⟩
    simpa only [code, Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj] using h
  have h := count full ((a.vector n).vector n) code one
  rwa [Coded.vector_size, Coded.vector_size, ← Nat.pow_mul] at h

/-- The packed alphabet of a `q`-symbol target, with its size. -/
def packed (q nx ny : Nat) : Coded (Fin nx → Fin ny → Fin q) :=
  ((Coded.fin q).vector ny).vector nx

theorem packed_full (q nx ny : Nat) : BlockLower.Full (packed q nx ny) :=
  full_vector (full_vector (show BlockLower.Full (Coded.fin q) from fun _ => rfl) ny) nx

theorem packed_size (q nx ny : Nat) : (packed q nx ny).m = q ^ (ny * nx) := by
  simp only [packed, Coded.vector_size, Coded.fin, ← Nat.pow_mul]

/-- **Amortised lower bound.** A block of side `W` that encodes an `nx × ny` group of
`q`-state cells over a host alphabet of `a.m` symbols satisfies `q^(nx*ny) ≤ a.m^(W*W)`:
at least `log q / log a.m` host cells per target cell, for every target rule,
every grouping, every delay and every drift. -/
theorem grouped_area_lower (a : Coded A) {q : Nat} (hx : 0 < nx) (hy : 0 < ny)
    {F : Config A → Config A} {f : Config (Fin q) → Config (Fin q)}
    {W : Int} {T : Nat} {dx dy : Int}
    (run : RunsDrift F (grouped hx hy f) W T dx dy) :
    q ^ (ny * nx) ≤ a.m ^ (W.toNat * W.toNat) := by
  have h := area_lower a (packed q nx ny) (packed_full q nx ny) run
  rwa [packed_size] at h

/-! The grouping of a cross rule is a cross rule on the packed alphabet. -/

/-- The local rule of the grouping: a cell on the rim of the rectangle reads the
adjacent packed cell. Arguments are centre, west, east, north, south. -/
def groupRule (hx : 0 < nx) (hy : 0 < ny) (f : S → S → S → S → S → S)
    (o w e n s : Fin nx → Fin ny → S) : Fin nx → Fin ny → S :=
  fun i j => f (o i j)
    (if h : i.val = 0 then w ⟨nx - 1, by omega⟩ j else o ⟨i.val - 1, by omega⟩ j)
    (if h : i.val + 1 = nx then e ⟨0, hx⟩ j else o ⟨i.val + 1, by omega⟩ j)
    (if h : j.val = 0 then n i ⟨ny - 1, by omega⟩ else o i ⟨j.val - 1, by omega⟩)
    (if h : j.val + 1 = ny then s i ⟨0, hy⟩ else o i ⟨j.val + 1, by omega⟩)

private theorem west_cell (hx : 0 < nx) (hy : 0 < ny) (C : Config (Fin nx → Fin ny → S))
    (X Y : Int) (i : Fin nx) (j : Fin ny) :
    unpack hx hy C (nx * X + i.val - 1) (ny * Y + j.val) =
      if _h : i.val = 0 then C (X - 1) Y ⟨nx - 1, by omega⟩ j
      else C X Y ⟨i.val - 1, by omega⟩ j := by
  split
  · rename_i h
    have e : (nx : Int) * X + i.val - 1 = nx * (X - 1) + ((⟨nx - 1, by omega⟩ : Fin nx).val : Int) := by
      rw [Int.mul_sub, Int.mul_one]
      simp only []
      omega
    rw [e, unpack_at]
  · rename_i h
    have e : (nx : Int) * X + i.val - 1 = nx * X + ((⟨i.val - 1, by omega⟩ : Fin nx).val : Int) := by
      simp only []
      omega
    rw [e, unpack_at]

private theorem east_cell (hx : 0 < nx) (hy : 0 < ny) (C : Config (Fin nx → Fin ny → S))
    (X Y : Int) (i : Fin nx) (j : Fin ny) :
    unpack hx hy C (nx * X + i.val + 1) (ny * Y + j.val) =
      if h : i.val + 1 = nx then C (X + 1) Y ⟨0, hx⟩ j
      else C X Y ⟨i.val + 1, by have := i.isLt; omega⟩ j := by
  split
  · rename_i h
    have e : (nx : Int) * X + i.val + 1 = nx * (X + 1) + ((⟨0, hx⟩ : Fin nx).val : Int) := by
      rw [Int.mul_add, Int.mul_one]
      simp only []
      omega
    rw [e, unpack_at]
  · rename_i h
    have e : (nx : Int) * X + i.val + 1 =
        nx * X + ((⟨i.val + 1, by have := i.isLt; omega⟩ : Fin nx).val : Int) := by
      simp only []
      omega
    rw [e, unpack_at]

private theorem north_cell (hx : 0 < nx) (hy : 0 < ny) (C : Config (Fin nx → Fin ny → S))
    (X Y : Int) (i : Fin nx) (j : Fin ny) :
    unpack hx hy C (nx * X + i.val) (ny * Y + j.val - 1) =
      if _h : j.val = 0 then C X (Y - 1) i ⟨ny - 1, by omega⟩
      else C X Y i ⟨j.val - 1, by omega⟩ := by
  split
  · rename_i h
    have e : (ny : Int) * Y + j.val - 1 = ny * (Y - 1) + ((⟨ny - 1, by omega⟩ : Fin ny).val : Int) := by
      rw [Int.mul_sub, Int.mul_one]
      simp only []
      omega
    rw [e, unpack_at]
  · rename_i h
    have e : (ny : Int) * Y + j.val - 1 = ny * Y + ((⟨j.val - 1, by omega⟩ : Fin ny).val : Int) := by
      simp only []
      omega
    rw [e, unpack_at]

private theorem south_cell (hx : 0 < nx) (hy : 0 < ny) (C : Config (Fin nx → Fin ny → S))
    (X Y : Int) (i : Fin nx) (j : Fin ny) :
    unpack hx hy C (nx * X + i.val) (ny * Y + j.val + 1) =
      if h : j.val + 1 = ny then C X (Y + 1) i ⟨0, hy⟩
      else C X Y i ⟨j.val + 1, by have := j.isLt; omega⟩ := by
  split
  · rename_i h
    have e : (ny : Int) * Y + j.val + 1 = ny * (Y + 1) + ((⟨0, hy⟩ : Fin ny).val : Int) := by
      rw [Int.mul_add, Int.mul_one]
      simp only []
      omega
    rw [e, unpack_at]
  · rename_i h
    have e : (ny : Int) * Y + j.val + 1 =
        ny * Y + ((⟨j.val + 1, by have := j.isLt; omega⟩ : Fin ny).val : Int) := by
      simp only []
      omega
    rw [e, unpack_at]

/-- The grouping of the cross rule `f` is the cross rule `groupRule f` on the packed
alphabet. For `S = Fin q` that alphabet has `q^(nx*ny)` symbols (`packed_size`). -/
theorem grouped_vn (hx : 0 < nx) (hy : 0 < ny) (f : S → S → S → S → S → S) :
    (VN (groupRule hx hy f)).step = grouped hx hy (VN f).step := by
  funext C X Y
  funext i j
  rw [VN_step]
  simp only [grouped, pack]
  rw [VN_step, unpack_at, west_cell, east_cell, north_cell, south_cell]
  simp only [groupRule]

#print axioms grouped_vn
#print axioms universal_host
#print axioms grouped_area_lower
#print axioms runs_grouped_iff
end CA.TargetGrouping
