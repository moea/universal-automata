import Physical
import Rule54Native
import LogspaceSignal

namespace Detector
open Rule54Lean SourceMachine U15Universal Program
variable {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape)

theorem loaded_iff :
    (∃ k, Tag.StopsIn (sourceStep M) k z) ↔
    ∃ j, signal (Bank.pop (Stations.seed 0 (UniversalCheckpoint.initialTape M z)) j) :=
  Loader.Signal.halting_iff M z _ (Loader.width_spec _)

theorem full_geometry :
    bank.Geometry (Stations.seed 0 (UniversalCheckpoint.initialTape M z)) :=
  geometry NativeReplay.all_collisions.1 NativeReplay.all_collisions.2 _ _

end Detector
