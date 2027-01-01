import ZoneLogicStep

/-! # The gates of the occurrence counter -/
namespace CA.ZoneLine.Logic
open CA.Echo.Zone
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The five bits of the counter, for one mode and one value of `J` modulo four. -/
def CountAt (m : Mode) (j : Fin 4) : Prop :=
  ∀ (tA tB dum mrk her live r4 v : Bool) (n : Fin 18), (tA && dum) = false →
    let b := fun i => (cntN m tA tB dum mrk her (decide (j.val = 1)) r4 (!v) live n).val.testBit i
    next_c0 tA tB dum mrk (taken m tA her r4 (!v) && live) (mb m 0) (mb m 1) (mb m 2)
      (j.val.testBit 0) (j.val.testBit 1) (n.val.testBit 0) (n.val.testBit 1) (n.val.testBit 2)
      (n.val.testBit 3) (n.val.testBit 4) v = b 0 ∧
    next_c1 tA tB dum mrk (taken m tA her r4 (!v) && live) (mb m 0) (mb m 1) (mb m 2)
      (j.val.testBit 0) (j.val.testBit 1) (n.val.testBit 0) (n.val.testBit 1) (n.val.testBit 2)
      (n.val.testBit 3) (n.val.testBit 4) v = b 1 ∧
    next_c2 tA tB dum mrk (taken m tA her r4 (!v) && live) (mb m 0) (mb m 1) (mb m 2)
      (j.val.testBit 0) (j.val.testBit 1) (n.val.testBit 0) (n.val.testBit 1) (n.val.testBit 2)
      (n.val.testBit 3) (n.val.testBit 4) v = b 2 ∧
    next_c3 tA tB dum mrk (taken m tA her r4 (!v) && live) (mb m 0) (mb m 1) (mb m 2)
      (j.val.testBit 0) (j.val.testBit 1) (n.val.testBit 0) (n.val.testBit 1) (n.val.testBit 2)
      (n.val.testBit 3) (n.val.testBit 4) v = b 3 ∧
    next_c4 tA tB dum mrk (taken m tA her r4 (!v) && live) (mb m 0) (mb m 1) (mb m 2)
      (j.val.testBit 0) (j.val.testBit 1) (n.val.testBit 0) (n.val.testBit 1) (n.val.testBit 2)
      (n.val.testBit 3) (n.val.testBit 4) v = b 4

instance (m : Mode) (j : Fin 4) : Decidable (CountAt m j) := by unfold CountAt; infer_instance

/-- One kernel evaluation for each of the 32 cases. A single evaluation of all
of them needs more than twenty gigabytes. -/
theorem counter_ok (m : Mode) (j : Fin 4) : CountAt m j := by
  match j with
  | ⟨0,_⟩ => cases m <;> (show CountAt _ 0; decide +kernel)
  | ⟨1,_⟩ => cases m <;> (show CountAt _ 1; decide +kernel)
  | ⟨2,_⟩ => cases m <;> (show CountAt _ 2; decide +kernel)
  | ⟨3,_⟩ => cases m <;> (show CountAt _ 3; decide +kernel)

#print axioms counter_ok
end CA.ZoneLine.Logic
