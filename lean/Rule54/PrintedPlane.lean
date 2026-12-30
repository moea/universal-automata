import AlarmRectanglePrinter
import PrintedRectangles
import SquareTest

/-! The output contract for pattern occurrence (Theorem L and its square corollary).
Only bits cross the transducer's output port. Rectangles use the agreed
absolute residues, even when the left or upper cut is negative. -/
namespace CA.Weak.Literal
open Rectangles InstanceBinary Detector.Loader

/-- A deterministic one-work-tape transducer with a linear output bound. -/
structure WriterCost (f : Bits → Bits) : Prop where
  space : Detector.TM.TuringLogspace f
  output : ∃ B : Nat, ∀ v, (f v).length ≤ B * (v.length + 1)

theorem generated_cost {f : Bits → Bits} (h : Generates f) : WriterCost f := by
  refine ⟨h.printable.to_turing,?_⟩
  obtain ⟨p,c,ok⟩ := h
  refine ⟨c+1,fun v => ?_⟩
  have pos : 1 ≤ (c+1)*(v.length+1) := Nat.mul_pos (by omega) (by omega)
  exact (ok v _ (by rw [Nat.succ_mul]; omega) pos).bound pos

/-- The output is a literal serialization, with the count and each
endpoint, dimension and tile supplied by the writer. -/
def Tiled (cost : (Bits → Bits) → Prop) (c : Bits → Config Bool) : Prop :=
  ∃ rs : Bits → List Rectangle, cost (fun v => serialize (rs v)) ∧
    ∀ v, (rs v).length ≤ 5 ∧ ValidPartition (rs v) (c v)

/-- Decode a single finite rectangle as a bitmap of changes to a reference. -/
def flip (base : Config Bool) (patch : Rectangle) : Config Bool :=
  fun x y => if patch.covers x y then base x y ^^ patch.tile.read x y else base x y

/-- This bitmap has exactly one bit per cell of its finite supporting box. -/
structure Bitmap (base c : Config Bool) (patch : Rectangle) : Prop where
  valid : patch.tile.Valid
  finite : ∃ x y : Int, patch.left = some x ∧ patch.top = some y ∧
    patch.right = some (x + patch.tile.width) ∧ patch.bottom = some (y + patch.tile.height)
  exactPlane : flip base patch = c

/-- A second output convention for the 82 classes. The tiled reference is
chosen before reading any input, and the height bound is constant. -/
def Changes (cost : (Bits → Bits) → Prop) (c : Bits → Config Bool) : Prop :=
  ∃ (base : Config Bool) (reference : List Rectangle) (patch : Bits → Rectangle) (B : Nat),
    reference.length ≤ 5 ∧ ValidPartition reference base ∧
    cost (fun v => (patch v).bits) ∧
    ∀ v, Bitmap base (c v) (patch v) ∧ (patch v).tile.height ≤ B ∧
      (patch v).tile.width * (patch v).tile.height ≤ B * (v.length + 1)

/-- All observer data precede the input. Their positions and times may differ. -/
structure Observers where
  grid : Test
  sparse : List (Int × Int × Bool)
  side : Int
  square : Config Bool
  three : grid.Three
  distinct : (sparse.map fun p => (p.1,p.2.1)).Nodup
  nonempty : 0 < sparse.length
  budget : sparse.length ≤ 12
  positive : 0 < side

structure Detects (o : Observers) (r : Rule) (c : Config Bool) (P : Prop) : Prop where
  grid : P ↔ o.grid.onGrid r c
  anywhere : P ↔ ∃ (k : Nat) (x y : Int), ∀ p ∈ o.sparse,
    iter r.ca.step k c (x+p.1) (y+p.2.1) = p.2.2
  filled : P ↔ SquareHit r c o.side o.square

/-- A single encoder handles all serialized inputs. A malformed
description cannot pass any of the observers. -/
def TheoremLAt (k : Nat) (fixed : Prop) (r : Rule) : Prop :=
  ∃ (o : Observers) (c : Bits → Config Bool), o.sparse.length = k ∧
    Tiled WriterCost c ∧ (fixed → Changes WriterCost c) ∧
    ∀ xs, Detects o r (c xs) (haltingCode xs)

/-- The exact support size is recorded separately in ObserverCounts.sizes. -/
def TheoremL (fixed : Prop) (r : Rule) : Prop := ∃ k, TheoremLAt k fixed r

end CA.Weak.Literal
