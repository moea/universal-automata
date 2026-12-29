import Unrestricted
import DirectOccurrence

/-! A single encoder per host works with both the whole rectangle and
the 19 selected blocks. The pattern precedes the input quantifier. -/
namespace CA.Weak.Occurrence
open Rule54Lean Detector Detector.Unrestricted

def start (s : Stamp) (z : Instance) :=
  s.paint (queueWords (input z.machine (z.state,z.tape))).read

/-- One period across each of 19 blocks takes at most 456 host cells. -/
def Recognises (r : Rule) : Prop :=
  ∃ (s : Stamp) (p : Pattern), offsets.length * (p.g * p.h) ≤ 456 ∧
    ∀ z : Instance, (z.halts ↔ p.hit (fun i => i ∈ offsets) r (start s z)) ∧
                    (z.halts ↔ p.hit (fun _ => True) r (start s z))

theorem recognise {r : Rule} (h : Transfers Unrestricted.word lo hi r) : Recognises r := by
  obtain ⟨s,p,bound,h⟩ := h
  refine ⟨s,p,by rw [support.1]; omega,fun z => ?_⟩
  rw [start,queue_read]
  have g := full_geometry z.machine (z.state,z.tape)
  have e := halting_iff z.machine (z.state,z.tape)
  have test (mask : Int → Prop) (includes : ∀ i ∈ offsets, mask i) :
      z.halts ↔ p.hit mask r (s.paint (Layout.bit Program.bank.cycle
        (input z.machine (z.state,z.tape)))) := by
    apply h mask (includes 4 (by decide)) (includes 5 (by decide))
    · intro stop
      exact complete g (e.mp stop)
    · intro t X hit
      apply e.mpr
      apply sound g (t:=t) (X:=X)
      apply extract_sparse
      intro i hi
      obtain ⟨l,u⟩ := support.2.2 i hi
      exact hit i l u (includes i hi)
  exact ⟨test _ (fun _ hi => hi),test _ (fun _ _ => trivial)⟩

theorem unrestricted {n : Nat} (hn : n ∈ extra) :
    Recognises (Rule.ofNat n) ∧ Recognises (Rule.ofNat n).exch := by
  obtain ⟨h,f⟩ := direct (lo:=lo) (hi:=hi) (by decide) (by decide) front_bits hn
  exact ⟨recognise h,recognise f⟩

end CA.Weak.Occurrence
