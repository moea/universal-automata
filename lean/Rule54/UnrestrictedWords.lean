import Unrestricted
import QueueTransfer

/-! Instantiated for each of the three station programs in a separate
Lean environment. The two tails have constant lengths. Only the middle
length depends on the encoded input. -/
namespace Detector.Unrestricted
open Rule54Lean SourceMachine U15Universal CA.Weak

variable {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape)

def encoded : Words := queueWords (Stations.seed 0 (UniversalCheckpoint.initialTape M z))

theorem read_encoded :
    (encoded M z).read = Stations.bit 0 (UniversalCheckpoint.initialTape M z) :=
  queue_read (Stations.seed 0 (UniversalCheckpoint.initialTape M z))

private theorem middle (u : List Bool) :
    (queueWords u).m = 67108864*(u.length+1)-4 := by
  change (4*(((u.length:Int)+1)*Layout.P)-4).toNat = _
  unfold Layout.P
  omega

theorem middle_length :
    (encoded M z).m =
      67108864*((Stations.seed 0 (UniversalCheckpoint.initialTape M z)).length+1)-4 :=
  middle (Stations.seed 0 (UniversalCheckpoint.initialTape M z))

theorem three_words :
    (∃ k, Tag.StopsIn (sourceStep M) k z) ↔
    ∃ (t : Nat) (Y : Int), ∀ i : Fin length,
      Rule54.steps t (encoded M z).read (Y+i.val) = target i := by
  rw [read_encoded]
  exact contiguous M z

end Detector.Unrestricted
