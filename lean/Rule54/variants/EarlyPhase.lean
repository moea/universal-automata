import EarlyMarker
import Program

namespace Detector.FreePhase
open Rule54Lean Manifest Program

def bit8 (w : Word) : Bool := (w[2]?.getD 13).getLsbD 3

theorem phase_test {p : Nat} (hp : p < 396) :
    ∃ w, (bank.batch p ++ bank.batch ((p+1)%396))[2049]? = some w ∧
      (bit8 w = false ↔ p = 98) := by
  obtain ⟨w,h,e⟩ := EarlyMarker.phase_test hp
  change (bank.batch p)[2049]? = some w at h
  refine ⟨w,?_,e⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1,h]

end Detector.FreePhase
