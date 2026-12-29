import Halting
import Probe
import Strip54
import Rule54Lean.Checkpoint

/-! From a geometric description of all flights and collision intervals
to the three-cell test of Definition 2. The two trajectory hypotheses
are explicit in Geometry. They are not consequences of checkpoint readout alone. -/
namespace Detector
open Rule54 Rule54Lean SourceMachine Manifest

structure Bank where
  batch : Nat → List Word
  positive : ∀ p, 0 < (batch p).length

/-- The unused program remains intact through the front. Further east,
before the receivers, only records and empty slots are possible. -/
def Intact (s : Int → Word) (L R : Int) : Prop :=
  (∀ j, j ≤ L → s j = Layout.leftWord Stations.cycle j) ∧
  s L = subtractor 3 ∧ ∀ j, L < j → j < R → s j = [] ∨ ∃ m, s j = Checkpoint.markWord m

namespace Bank
variable (b : Bank)

def leading (p : Nat) := (List.range p).flatMap b.batch
def offset (p : Nat) : Int := (b.leading p).length
def cycle := b.leading 396

theorem increasing {i j : Nat} (h : i < j) : b.offset i < b.offset j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e : b.offset (j+1) = b.offset j + (b.batch j).length := by
      simp [offset, leading, List.range_succ]
    have pos := b.positive j
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|lt
    · omega
    · have := ih lt; omega

theorem tails (u : List Bool) :
    LeftPeriodic (Layout.bit b.cycle u) 3 (4*(b.offset 396 * Layout.P)) ∧
    RightPeriodic (Layout.bit b.cycle u) (4*(((u.length:Int)+1)*Layout.P)) (4*Layout.P) := by
  have pos := b.increasing (show 0<396 by decide)
  change (0:Int) < (b.cycle.length:Int) at pos
  exact Layout.bit_tails _ _ (by omega)

/-- The coordinates of the grid depend only on the fixed program. -/
def slot (z : Int) : Int := -(b.offset 98 + z*b.offset 396)
def cursor (p : Nat) (L : Int) : Prop :=
  p < 396 ∧ ∃ k : Int, L = -(b.offset p + k*b.offset 396)

theorem phase {p : Nat} {L : Int} (c : b.cursor p L) : (∃ z, L = b.slot z) ↔ p = 98 := by
  obtain ⟨hp,k,rfl⟩ := c
  constructor
  · rintro ⟨z,h⟩
    have eq := congrArg (fun a : Int => (-a) % b.offset 396) h
    have a := b.increasing hp
    have d := b.increasing (show 98<396 by decide)
    simp only [slot, Int.neg_neg, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (show 0 ≤ b.offset p by unfold offset; omega) a,
      Int.emod_eq_of_lt (show 0 ≤ b.offset 98 by unfold offset; omega) d] at eq
    by_cases lt : p < 98
    · have := b.increasing lt; omega
    by_cases gt : 98 < p
    · have := b.increasing gt; omega
    omega
  · rintro rfl; exact ⟨k,rfl⟩

def pop (u : List Bool) (i : Nat) := Weighted.run codedRules i (0,u)
def orbit (u : List Bool) (n : Nat) := ticks n (Layout.initial b.cycle u)

/-- Station origins at a read, from the first unused subtractor through
the record region. A record may be displaced by five digits. -/
def records (x : BRow) (L R : Int) :=
  x (origin L) = 12 ∧
  ∀ j, L < j → j < R → x (origin j) = 13 ∨ x (origin j) = 15

def preserved (x : BRow) (L R : Int) : Prop :=
  ∃ s, x = Grid.row s ∧ Grid.Parked s ∧ Intact s L R

/-- During a full-amplitude westward flight the first subtraction of
the current pop is still ahead. All earlier occupied slots are records. -/
def incoming (u : List Bool) (x : BRow) (a : Int) :=
  ∃ i L R, (pop u i).2.head? = some true ∧ b.cursor (pop u i).1 L ∧
    origin L ≤ a ∧ a < origin R ∧ preserved x L R ∧ records x L R

/-- Descriptions of possible grouped rows. No reference to the probes. -/
inductive View (u : List Bool) : BRow → Prop where
  | localStep {x n} : quiet x 40010 → n ≤ 131072 → View u (ticks n x)
  | eastward {x a w} : quiet x 4096 → (Manifest.east w).length ≤ 80000 → View u (fly x a (Manifest.east w))
  | short {x a w} : quiet x 4096 → w.length ≤ 9996 → View u (fly x a w)
  | full {x a} : quiet x 4096 → b.incoming u x a → View u (fly x a (B 1250))

/-- The final flight from the westernmost remaining record to the intact
bank traverses the gap at one digit per tick. Bounds allow displaced records. -/
def crossing (u : List Bool) (p : Nat) :=
  ∃ L t x hi lo, b.cursor p L ∧ x (origin L) = (12 : Nibble) ∧ (∃ R, preserved x L R) ∧
    origin (L+1) - 200000 ≤ hi ∧ lo ≤ origin L + 40005 ∧
    ∀ d : Nat, lo ≤ hi - d → b.orbit u (t+d) = fly x (hi-d) (B 1250)

structure Geometry (u : List Bool) : Prop where
  cover : ∀ t, b.View u (b.orbit u t)
  lastFlight : ∀ i, (pop u i).2.head? = some true → b.crossing u (pop u i).1

variable (gap : Gap)

theorem unique {u x j} (v : b.View u x) (hit : test gap x (b.slot j)) :
    ∃ i, signal (pop u i) := by
  have loGap := gap.lower
  have hiGap := gap.upper
  cases v with
  | localStep h n => exact (collision gap h n _ hit).elim
  | eastward h _ => exact (invisible gap h _ _ _ hit).elim
  | short h len =>
    have := (aligned gap h (by omega) hit).1
    omega
  | @full x a h data =>
    obtain ⟨i,L,R,one,c,lo,hi,_,_,rec⟩ := data
    have len := (train_shape 1249).1
    obtain ⟨_,anchor,hdr⟩ := aligned gap h (by exact Nat.le_of_eq len) hit
    have ends : L ≤ b.slot j ∧ b.slot j < R := by
      simp only [probe,origin,Layout.P] at lo hi anchor
      omega
    have eq : L = b.slot j := by
      apply Classical.byContradiction
      intro ne
      rcases rec _ (by omega : L < b.slot j) ends.2 with e|e <;> rw [e] at hdr
      · exact absurd hdr (show (13 : Nibble).getLsbD 0 ≠ false by decide)
      · exact absurd hdr (show (15 : Nibble).getLsbD 0 ≠ false by decide)
    exact ⟨i,(b.phase c).mp ⟨j,eq⟩,one⟩

theorem detect {u : List Bool} (geom : b.Geometry u) :
    (∃ i, signal (pop u i)) ↔ ∃ t j, test gap (b.orbit u t) (b.slot j) := by
  have loGap := gap.lower
  have hiGap := gap.upper
  constructor
  · rintro ⟨i,phase98,bit⟩
    obtain ⟨L,t,x,hi,lo,c,hdr,_,hr,hl,flight⟩ := geom.lastFlight i bit
    obtain ⟨j,eq⟩ := (b.phase c).mpr phase98
    let d := (hi-probe gap L).toNat
    have atProbe : hi - (d:Int) = probe gap L := by
      simp only [d,probe,origin,Layout.P] at hr ⊢
      omega
    refine ⟨t+d,j,?_⟩
    rw [←eq,flight d (by rw [atProbe]; unfold probe; omega),atProbe]
    exact recognise gap hdr
  · rintro ⟨t,j,hit⟩
    exact unique b gap (geom.cover t) hit

end Bank
end Detector
