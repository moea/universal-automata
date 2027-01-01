import Universal.TargetGrouping
import Universal.Typical.Count

/-! Simulations seen from a corner.

Fix a corner of the block lattice as the origin of both planes. The encoding of
a grouping then has three properties: it is injective, the cells of a quadrant
of the host depend only on the same quadrant of the target, and `g` steps of the
host, read with a translation, are `n` steps of the target. `CornerSim` records
these properties, and the lower bounds of `SlowdownLower` and `GroupedLower` use
nothing else. Block side and group size do not occur in them.

* If two configurations are encoded differently at a cell after some rounds, they
  differ in a quadrant that meets the backward light cone of the cell (`reach`).
* Two simulations by one automaton have commuting corrected maps. If their
  encodings agree on a configuration and on its first image, they agree along both
  orbits (`orbit_agree`). This is the commutation argument of Section 3.2 of
  the article. -/
namespace CA.Readout
open BlockLower TargetGrouping

variable {A S : Type}

def translate (dx dy : Int) (c : Config A) : Config A := fun x y => c (x + dx) (y + dy)

theorem iter_translate (F : Automaton A) (g : Nat) (dx dy : Int) (c : Config A) :
    iter F.step g (translate dx dy c) = translate dx dy (iter F.step g c) := by
  induction g generalizing c with
  | zero => rfl
  | succ g ih =>
    have move : F.step (translate dx dy c) = translate dx dy (F.step c) := by
      funext x y
      simp only [Automaton.step, translate, Int.add_right_comm x dx, Int.add_right_comm y dy]
    rw [iter, iter, move, ih]

/-- One round read in the translated frame. -/
def corrected (F : Automaton A) (g : Nat) (dx dy : Int) (c : Config A) : Config A :=
  translate dx dy (iter F.step g c)

theorem corrected_comm (F : Automaton A) (g g' : Nat) (dx dy dx' dy' : Int) (c : Config A) :
    corrected F g dx dy (corrected F g' dx' dy' c) =
    corrected F g' dx' dy' (corrected F g dx dy c) := by
  unfold corrected
  rw [iter_translate, iter_translate, ← iter_add, ← iter_add, Nat.add_comm g]
  funext x y
  simp only [translate, Int.add_right_comm x dx dx', Int.add_right_comm y dy dy']

theorem iter_succ_apply {α : Type} (f : α → α) (n : Nat) (a : α) :
    iter f (n + 1) a = f (iter f n a) := by
  rw [iter_add]
  rfl

/-- `k` rounds in the translated frame are `k g` steps and `k` translations. -/
theorem iter_corrected (F : Automaton A) (g : Nat) (dx dy : Int) (k : Nat) (c : Config A) :
    iter (corrected F g dx dy) k c = translate (k * dx) (k * dy) (iter F.step (k * g) c) := by
  induction k with
  | zero =>
    funext x y
    simp [iter, translate]
  | succ k ih =>
    rw [iter_succ_apply, ih, corrected, iter_translate, ← iter_add, Nat.succ_mul]
    funext x y
    simp only [translate, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul,
      Int.add_assoc, Int.add_comm dx, Int.add_comm dy]

/-- **Light cone.** After `g` steps a cell depends on the square of radius `R g`. -/
theorem cone {F : Automaton A} {R : Nat}
    (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R) (g : Nat)
    (c d : Config A) (x y : Int)
    (same : ∀ i j : Int, x - ↑(R * g) ≤ i → i ≤ x + ↑(R * g) →
      y - ↑(R * g) ≤ j → j ≤ y + ↑(R * g) → c i j = d i j) :
    iter F.step g c x y = iter F.step g d x y := by
  induction g generalizing x y with
  | zero => exact same x y (by omega) (by omega) (by omega) (by omega)
  | succ g ih =>
    rw [iter_succ_apply, iter_succ_apply]
    change F.rule _ = F.rule _
    apply congrArg F.rule
    funext k
    apply ih
    intro i j lo hi lo' hi'
    have := radius _ (List.get_mem F.nbhd k)
    apply same <;> rw [Nat.mul_succ] <;> omega

/-- **A simulation seen from a corner.** In `g` steps and up to a translation, `F` carries
out `n` steps of `f` on encoded configurations. The encoding respects the quadrants at the
origin. -/
structure CornerSim (F : Automaton A) (f : Config S → Config S) (g n : Nat) (dx dy : Int) where
  E : Config S → Config A
  inj : ∀ c c', (∀ x y, E c x y = E c' x y) → c = c'
  quad : ∀ c c' x y, (∀ u v, (0 ≤ u ↔ 0 ≤ x) → (0 ≤ v ↔ 0 ≤ y) → c u v = c' u v) →
    E c x y = E c' x y
  round : ∀ c, corrected F g dx dy (E c) = E (iter f n c)

variable {F : Automaton A} {f f' : Config S → Config S} {g g' n n' : Nat} {dx dy dx' dy' : Int}

theorem CornerSim.rounds (m : CornerSim F f g n dx dy) (k : Nat) (c : Config S) (x y : Int) :
    iter F.step (k * g) (m.E c) (x + k * dx) (y + k * dy) = m.E (iter f (k * n) c) x y := by
  have h : ∀ k, iter (corrected F g dx dy) k (m.E c) = m.E (iter f (k * n) c) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ k ih => rw [iter_succ_apply, ih, m.round, ← iter_add, Nat.succ_mul]
  rw [← h, iter_corrected]
  rfl

/-- **Causes lie in the light cone.** If the images of two configurations after `k` rounds
have different encodings at a cell, then the two configurations differ in a quadrant that
meets the square of radius `k R g` around the translated cell. -/
theorem CornerSim.reach (m : CornerSim F f g n dx dy) {R : Nat}
    (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R) (k : Nat) {c c' : Config S}
    {x y : Int} (ne : m.E (iter f (k * n) c) x y ≠ m.E (iter f (k * n) c') x y) :
    ∃ i j : Int, x + k * dx - ↑(R * (k * g)) ≤ i ∧ i ≤ x + k * dx + ↑(R * (k * g)) ∧
      y + k * dy - ↑(R * (k * g)) ≤ j ∧ j ≤ y + k * dy + ↑(R * (k * g)) ∧
      ∃ u v : Int, (0 ≤ u ↔ 0 ≤ i) ∧ (0 ≤ v ↔ 0 ≤ j) ∧ c u v ≠ c' u v := by
  apply Classical.byContradiction
  intro none
  apply ne
  rw [← m.rounds, ← m.rounds]
  apply cone radius
  intro i j h1 h2 h3 h4
  apply m.quad
  intro u v hu hv
  apply Classical.byContradiction
  intro differ
  exact none ⟨i, j, h1, h2, h3, h4, u, v, hu, hv, differ⟩

/-- **Commutation along an orbit.** Two simulations of possibly different targets, with
one target step for each round, that agree on the encodings of a configuration and of its
first images agree on the encodings of all later images, whatever their delays and drifts. -/
theorem orbit_agree (m : CornerSim F f g 1 dx dy) (m' : CornerSim F f' g' 1 dx' dy') (c : Config S)
    (h0 : m.E c = m'.E c) (h1 : m.E (f c) = m'.E (f' c)) (k : Nat) :
    m.E (iter f k c) = m'.E (iter f' k c) := by
  have px : ∀ k, corrected F g dx dy (m.E (iter f k c)) = m.E (iter f (k + 1) c) := by
    intro k
    rw [m.round, iter_add]
  have qy : ∀ k, corrected F g' dx' dy' (m'.E (iter f' k c)) = m'.E (iter f' (k + 1) c) := by
    intro k
    rw [m'.round, iter_add]
  have chain : ∀ k, m.E (iter f k c) = m'.E (iter f' k c) ∧
      m.E (iter f (k + 1) c) = m'.E (iter f' (k + 1) c) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      calc
        m.E (iter f (k + 1 + 1) c) = corrected F g dx dy (corrected F g' dx' dy' (m'.E (iter f' k c))) := by
          rw [qy, ← ih.2, px]
        _ = corrected F g' dx' dy' (corrected F g dx dy (m.E (iter f k c))) := by
          rw [corrected_comm, ih.1]
        _ = m'.E (iter f' (k + 1 + 1) c) := by rw [px, ih.2, qy]
  exact (chain k).1

private theorem iter_sub {S' : Type} {h : Config S' → Config S'} (ι : S → S')
    (sub : ∀ c : Config S, h (fun x y => ι (c x y)) = fun x y => ι (f c x y)) (n : Nat)
    (c : Config S) : iter h n (fun x y => ι (c x y)) = fun x y => ι (iter f n c x y) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [iter, sub, ih, iter]

/-- A simulation restricts to every subautomaton of its target. -/
def CornerSim.restrict {S' : Type} {h : Config S' → Config S'} (m : CornerSim F h g n dx dy)
    (ι : S → S') (inj : Function.Injective ι)
    (sub : ∀ c : Config S, h (fun x y => ι (c x y)) = fun x y => ι (f c x y)) :
    CornerSim F f g n dx dy where
  E c := m.E fun x y => ι (c x y)
  inj c c' e := by
    have same := m.inj _ _ e
    funext x y
    exact inj (congrFun (congrFun same x) y)
  quad c c' x y same := m.quad _ _ x y fun u v hu hv => congrArg ι (same u v hu hv)
  round c := by
    rw [m.round, iter_sub ι sub]

/-! Simulations of groupings. -/

variable {nx ny : Nat}

private theorem sign (n : Nat) {W : Int} (hW : 0 < W) (x : Int) (i : Fin n) :
    0 ≤ (n : Int) * (x / W) + i.val ↔ 0 ≤ x := by
  have hi := i.isLt
  constructor
  · intro h
    apply Int.not_lt.mp
    intro neg
    have q : x / W ≤ -1 := Int.le_sub_one_of_lt (Int.ediv_neg_of_neg_of_pos neg hW)
    have := Int.mul_le_mul_of_nonneg_left q (Int.natCast_nonneg n)
    omega
  · intro h
    have := Int.mul_nonneg (Int.natCast_nonneg n) (Int.ediv_nonneg h (Int.le_of_lt hW))
    omega

/-- Every exact simulation of a grouping, with any delay and drift, is a simulation seen
from the corner of four blocks, and its encoding is the block code of the packed
configuration. -/
theorem corner_of_runs (hx : 0 < nx) (hy : 0 < ny) {W : Int}
    (run : RunsDrift F.step (iter (grouped hx hy f) n) W g dx dy) :
    ∃ (φ : (Fin nx → Fin ny → S) → Config A) (m : CornerSim F f g n dx dy),
      0 < W ∧ ∀ c, m.E c = enc W φ (pack nx ny c) := by
  obtain ⟨φ, hW, _, inj, step⟩ := run
  refine ⟨φ, ⟨fun c => enc W φ (pack nx ny c), ?_, ?_, ?_⟩, hW, fun _ => rfl⟩
  · intro c c' e
    have same := decode hW inj (funext fun x => funext fun y => e x y)
    rw [← unpack_pack hx hy c, same, unpack_pack]
  · intro c c' x y same
    simp only [enc]
    congr 1
    funext i j
    exact same _ _ (sign nx hW x i) (sign ny hW y j)
  · intro c
    funext x y
    have e := step (pack nx ny c) x y
    rw [iter_grouped] at e
    exact e

#print axioms CornerSim.reach
#print axioms orbit_agree
#print axioms corner_of_runs
end CA.Readout
