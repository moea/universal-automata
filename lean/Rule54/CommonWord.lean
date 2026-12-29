import UnrestrictedWords
import LiteralWord

/-! The original program and the compact loader both satisfy this proof.
Only their phase-98 production is used. The earlier-marker variant changes
that production and has its own target. -/
namespace Detector.Unrestricted
open Rule54 Rule54Lean Manifest Program

private theorem expansion (bs : List Bool) (d l : Nat) :
    Stations.stations d l bs = Literal.expand d l bs := by
  induction bs generalizing d l with
  | nil => rfl
  | cons b bs ih =>
    rw [Stations.stations, Literal.expand, ih]
    rfl

theorem batch_literal : bank.batch 98 = Literal.batch := by
  have e : Stations.phaseWord 98 = Literal.emission := rfl
  change Stations.stations 8 1242 (Stations.phaseWord 98) = _
  rw [e, expansion]
  rfl

set_option maxRecDepth 10000 in
theorem batch_length : Literal.batch.length = 165819 := by
  rw [← batch_literal]
  change (Stations.stations 8 1242 (Stations.phaseWord 98)).length = _
  rw [count_ok]
  decide +kernel

private theorem station (k : Int) (left : -106009 ≤ k) (right : k ≤ 0) :
    Layout.leftWord bank.cycle (-bank.offset 98 + k) =
      Literal.batch[(-k).toNat]?.getD [] := by
  let j := (-k).toNat
  have hj : j < Literal.batch.length := by rw [batch_length]; unfold j; omega
  have hp : j < (bank.batch 98).length := by rwa [batch_literal]
  have h := FreePhase.in_program (p := 98) (j := j) (w := Literal.batch[j]'hj) (by decide)
    (by rw [List.getElem?_append_left hp, batch_literal, List.getElem?_eq_getElem hj])
  rw [show -bank.offset 98 + k = -bank.offset 98 - (j : Int) by unfold j; omega,
      h, List.getElem?_eq_getElem hj]
  rfl

/-- Even the padding used in the planar transfers agrees. The proof compares
one arbitrary cell, without traversing a seven-trillion-bit string. -/
theorem padded_literal (i : Int) (l : Literal.first-1 ≤ i) (r : i ≤ Literal.last+1) :
    word i = Literal.bit i := by
  have bounds : -106009 ≤ i/4/Grid.P ∧ i/4/Grid.P ≤ 0 := by
    unfold Literal.first at l
    unfold Literal.last at r
    simp only [Grid.P, Layout.P]
    omega
  change (fly (Grid.row (fun k => Layout.leftWord bank.cycle (-bank.offset 98 + k)))
    gap (B 1250) (i/4)).getLsbD _ = (Literal.digit (i/4)).getLsbD _
  simp only [fly, Grid.row, Literal.digit, gap, station _ bounds.1 bounds.2]

theorem target_literal : target = Literal.target := by
  funext i
  have hi := i.isLt
  unfold length at hi
  exact padded_literal (Literal.first + i.val) (by omega)
    (by unfold Literal.first Literal.last; omega)

/-- A single statement with the same right-hand word in both builds.
The starting row is the output of the selected compiler. -/
theorem literal_occurrence {n : Nat} (M : Tag.Machine (Fin n))
    (z : Fin n × SourceMachine.Tape) :
    (∃ k, Tag.StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ (t : Nat) (Y : Int), ∀ j : Fin 7114177158185,
      Rule54.steps t (encoded M z).read (Y+j.val) = Literal.target j := by
  rw [← target_literal]
  exact three_words M z

end Detector.Unrestricted
