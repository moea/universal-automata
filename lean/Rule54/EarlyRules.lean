import Halting

/-! Shorter reach for a *different* cyclic program. Replacing just the
appendant of the halt symbol has no effect until after the first hit.
The resulting rules agree with the original queue up to this event. -/
namespace Detector.EarlyMarker
open Rule54Lean SourceMachine Weighted

def replaceHalt (r : Rules) : Rules :=
  fun a => if a.val = 98 then ⟨[4], by decide⟩ else r a

theorem until_signal {r : Rules} {q : Queue} (no : ¬signal q) :
    step (replaceHalt r) q = step r q := by
  rcases q with ⟨p,_|⟨b,bs⟩⟩
  · rfl
  cases b
  · rfl
  have ne : p ≠ 98 := fun e => no ⟨e,rfl⟩
  by_cases h : p < 151
  · simp [step,emit,phaseLetter,h,source,replaceHalt,ne]
  · simp [step,emit,phaseLetter,h,source]

private theorem reaches {r s : Rules} (eq : ∀ q, ¬signal q → step r q = step s q)
    {q : Queue} {n : Nat} (hit : signal (run r n q)) :
    ∃ k, signal (run s k q) := by
  induction n generalizing q with
  | zero => exact ⟨0,hit⟩
  | succ n ih =>
    by_cases yes : signal q
    · exact ⟨0,yes⟩
    rw [Weighted.run,eq q yes] at hit
    obtain ⟨k,hk⟩ := ih hit
    exact ⟨k+1,hk⟩

theorem invariant (r : Rules) (q : Queue) :
    (∃ k, signal (run (replaceHalt r) k q)) ↔ ∃ k, signal (run r k q) :=
  ⟨fun ⟨_,h⟩ => reaches (fun _ nh => until_signal nh) h,
   fun ⟨_,h⟩ => reaches (fun _ nh => (until_signal nh).symm) h⟩

theorem halting {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    (∃ k, Tag.StopsIn (U15Universal.sourceStep M) k z) ↔
    ∃ j, signal (run (replaceHalt codedRules) j (0,input M z)) :=
  (halting_iff M z).trans (invariant _ _).symm

end Detector.EarlyMarker

abbrev Rule54Lean.SourceMachine.earlyRules :=
  Detector.EarlyMarker.replaceHalt Rule54Lean.SourceMachine.codedRules
