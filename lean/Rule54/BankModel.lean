import EarlyRules
import LogspaceSchedule
import ShortLiteral

/-! # The four station banks

A seed choice fixes the ordinary production table and the initial queue.
A marker choice changes the production at the first halt and the portion
of the batch used to read it. The proofs below use neither a particular
station assembler nor a particular choice of seed. -/
namespace Detector.BankModel
open Rule54 Rule54Lean Manifest Weighted

inductive Seed where
  | direct
  | compact

inductive Marker where
  | long
  | short

structure Choice where
  seed : Seed
  marker : Marker

def Choice.original : Choice := ⟨.direct, .long⟩
def Choice.loader : Choice := ⟨.compact, .long⟩
def Choice.early : Choice := ⟨.direct, .short⟩
def Choice.combined : Choice := ⟨.compact, .short⟩

def Seed.rules : Seed → Rules
  | .direct => SourceMachine.codedRules
  | .compact => Loader.rules

def Seed.input : Seed → SourceMachine.State → SourceMachine.Tape → List Bool
  | .direct, s, t => Weighted.encode (SourceMachine.initial s t)
  | .compact, _, t => Loader.compact t (Loader.width t)

def Choice.rules (c : Choice) : Rules :=
  match c.marker with
  | .long => c.seed.rules
  | .short => EarlyMarker.replaceHalt c.seed.rules

/-- Shortening the marker preserves the first signal on every initial
queue. This applies equally to the direct table and to the loader. -/
theorem first_signal (c : Choice) (q : Queue) :
    (∃ j, signal (run c.rules j q)) ↔ ∃ j, signal (run c.seed.rules j q) := by
  rcases c with ⟨s, _ | _⟩
  · exact Iff.rfl
  · exact EarlyMarker.invariant _ _

def Choice.phase (c : Choice) (p : Nat) :=
  Weighted.encode (Weighted.emit c.rules (Weighted.phaseLetter p))

def Marker.emission : Marker → List Bool
  | .long => Literal.emission
  | .short => ShortLiteral.emission

/-- Only the marker matters at phase 98, regardless of the loader. -/
theorem phase98 (c : Choice) : c.phase 98 = c.marker.emission := by
  rcases c with ⟨_ | _, _ | _⟩ <;> rfl

def Marker.slot : Marker → Nat
  | .long => 106009
  | .short => 2049

def Marker.inspect (m : Marker) (w : Word) : Bool :=
  (w[2]?.getD 13).getLsbD (match m with | .long => 2 | .short => 3)

def Marker.size : Marker → Nat
  | .long => 165819
  | .short => 165534

def Marker.first : Marker → Int
  | .long => Literal.first
  | .short => ShortLiteral.first

def Marker.span : Marker → Nat
  | .long => 7114177158185
  | .short => 137539656746

def Marker.probes (m : Marker) : List (Int × Bool) :=
  [(m.first,false),(0,true),(12,false),(43,false),
   (4*8388608-4,true),(4*8388608,false),(4*8388608+39984-7,true),(4*8388608+39984+1,false)]

def Marker.batch (m : Marker) := Literal.expand 8 1242 m.emission

def Marker.digit (m : Marker) (i : Int) : Nibble :=
  if 8388608 ≤ i ∧ i < 8388608 + (B 1250).length then
    (B 1250)[(i-8388608).toNat]?.getD 13
  else
    Layout.atDigit (m.batch[(-(i/Grid.P)).toNat]?.getD []) (i%Grid.P)

def Marker.bit (m : Marker) : Row := ungroup m.digit
def Marker.target (m : Marker) (i : Fin m.span) := m.bit (m.first + i.val)

theorem long_target : Marker.long.target = Literal.target := rfl
theorem short_target : Marker.short.target = ShortLiteral.target := rfl

/-- The second cell west of the marker still lies in its own station,
for either marker. The eastern margin ends in the front slot. -/
theorem Marker.bounds (m : Marker) (i : Int)
    (l : m.first - 2 ≤ i) (r : i ≤ Literal.last + 1) :
    -(m.slot : Int) ≤ i/4/Grid.P ∧ i/4/Grid.P ≤ 0 := by
  cases m <;> simp only [first, slot, Literal.first, ShortLiteral.first, Literal.last,
    Grid.P, Layout.P] at * <;> omega

theorem Marker.fits (m : Marker) : m.slot < m.size := by cases m <;> decide

theorem Marker.width (m : Marker) : m.first + m.span = Literal.last + 1 := by
  cases m <;> decide

/-- The physical implementation must use the same production table
for the expanded stations and the sequence of elementary deletions.
The phase test includes the wrap from batch 395 to batch 0. -/
structure Implements (c : Choice)
    (phase : Nat → List Bool) (batch : Nat → List Word)
    (seed : SourceMachine.State → SourceMachine.Tape → List Bool)
    (row : SourceMachine.State → SourceMachine.Tape → Row)
    (pop : List Bool → Nat → Queue)
    (probes : List (Int × Bool)) (lo hi : Int) (length : Nat) : Prop where
  phases : ∀ p, phase p = c.phase p
  batches : ∀ p, batch p = Literal.expand 8 1242 (phase p)
  inputs : ∀ s t, seed s t = c.seed.input s t
  starts : ∀ s t, row s t = Layout.bit ((List.range 396).flatMap batch) (seed s t)
  deletions : ∀ q j, pop q j = run c.rules j (0,q)
  test : ∀ p, p < 396 → ∃ w, (batch p ++ batch ((p+1)%396))[c.marker.slot]? = some w ∧
    (c.marker.inspect w = false ↔ p = 98)
  samples : probes = c.marker.probes
  left : lo = c.marker.first
  right : hi = Literal.last
  width : length = c.marker.span

namespace Implements
variable {c : Choice} {phase batch seed row pop probes lo hi length}
    (h : Implements c phase batch seed row pop probes lo hi length)
include h

theorem batch98 : batch 98 = c.marker.batch := by
  rw [h.batches, h.phases, phase98]
  rfl

theorem reaches (q : List Bool) :
    (∃ j, signal (pop q j)) ↔ ∃ j, signal (run c.seed.rules j (0,q)) := by
  simp only [h.deletions]
  exact first_signal _ _

end Implements
end Detector.BankModel
