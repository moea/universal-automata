import UnrestrictedWords
import ShortDetector
import BankModel

/-! The target follows from a bank contract. Changing the seed or marker
only changes the choice below. The station comparison is uniform in the
phase, the batch and the tape. -/
namespace Detector.Unrestricted
open Rule54 Rule54Lean Manifest Program

abbrev profile : BankModel.Choice := .original

private theorem expansion (bs : List Bool) (d l : Nat) :
    Stations.stations d l bs = Literal.expand d l bs := by
  induction bs generalizing d l with
  | nil => rfl
  | cons b bs ih =>
    rw [Stations.stations, Literal.expand, ih]
    rfl

/-- Match the compiled bank, including the actual decoder and probes,
against the selected seed and marker. -/
theorem bank_implementation :
    BankModel.Implements profile Stations.phaseWord bank.batch Stations.seed
      Stations.bit Bank.pop Short.probes lo hi length where
  phases _ := rfl
  batches _ := expansion _ _ _
  inputs _ _ := rfl
  starts _ _ := rfl
  deletions _ _ := rfl
  test _ hp := FreePhase.phase_test hp
  samples := by decide
  left := by decide
  right := by decide
  width := by decide

theorem bank_signal (q : List Bool) :
    (∃ j, signal (Bank.pop q j)) ↔
      ∃ j, signal (Weighted.run profile.seed.rules j (0,q)) :=
  bank_implementation.reaches q

theorem batch_literal : bank.batch 98 = profile.marker.batch :=
  bank_implementation.batch98

set_option maxRecDepth 10000 in
private theorem batch_count (m : BankModel.Marker) :
    count 8 1242 m.emission = m.size := by
  cases m <;> decide +kernel

theorem batch_length : profile.marker.batch.length = profile.marker.size := by
  rw [← batch_literal]
  change (Stations.stations 8 1242 (Stations.phaseWord 98)).length = _
  rw [count_ok,bank_implementation.phases,BankModel.phase98,batch_count]

private theorem station (k : Int) (left : -(profile.marker.slot : Int) ≤ k) (right : k ≤ 0) :
    Layout.leftWord bank.cycle (-bank.offset 98 + k) =
      profile.marker.batch[(-k).toNat]?.getD [] := by
  let j := (-k).toNat
  have hj : j < profile.marker.batch.length := by
    rw [batch_length]
    have := profile.marker.fits
    unfold j
    omega
  have hp : j < (bank.batch 98).length := by rwa [batch_literal]
  have h := FreePhase.in_program (p := 98) (j := j) (w := profile.marker.batch[j]'hj) (by decide)
    (by rw [List.getElem?_append_left hp, batch_literal, List.getElem?_eq_getElem hj])
  rw [show -bank.offset 98 + k = -bank.offset 98 - (j : Int) by unfold j; omega,
      h, List.getElem?_eq_getElem hj]
  rfl

/-- Even the padding used in the planar transfers agrees. The proof compares
one arbitrary cell, without traversing the whole string. -/
theorem padded_literal (i : Int) (l : profile.marker.first-1 ≤ i) (r : i ≤ Literal.last+1) :
    word i = profile.marker.bit i := by
  have bounds := profile.marker.bounds i l r
  change (fly (Grid.row (fun k => Layout.leftWord bank.cycle (-bank.offset 98 + k)))
    gap (B 1250) (i/4)).getLsbD _ = (profile.marker.digit (i/4)).getLsbD _
  simp only [fly, Grid.row, BankModel.Marker.digit, gap, station _ bounds.1 bounds.2]

theorem target_literal : target = profile.marker.target := by
  funext i
  have hi : i.val < profile.marker.span := i.isLt
  have := profile.marker.width
  exact padded_literal (profile.marker.first + i.val) (by omega) (by omega)

/-- A single statement with the same right-hand word in both builds.
The starting row is the output of the selected compiler. -/
theorem literal_occurrence {n : Nat} (M : Tag.Machine (Fin n))
    (z : Fin n × SourceMachine.Tape) :
    (∃ k, Tag.StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ (t : Nat) (Y : Int), ∀ j : Fin profile.marker.span,
      Rule54.steps t (encoded M z).read (Y+j.val) = profile.marker.target j := by
  rw [← target_literal]
  exact three_words M z

end Detector.Unrestricted
