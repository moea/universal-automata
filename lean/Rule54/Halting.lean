import QueueDetector

namespace Detector
open Rule54Lean SourceMachine Tag U15Universal
open Weighted (Token project run run_add seed)

/-- Every defined interpreter step consumes at least one binary deletion,
and none of the intermediate deletions can fire the detector. -/
theorem advance {x y : Config State} {xs : List Token} {rail : Bool}
    (step : tmStep u15 x = some y) (rep : project xs = (x.word rail).map symbolCode) :
    ∃ n ys rail', 0 < n ∧ segment (start xs) (start ys) n ∧
      project ys = (y.word rail').map symbolCode := by
  cases e : u15 x.state x.bit with
  | none => simp [tmStep,e] at step
  | some t =>
    have eq : x.after t = y := by simpa [tmStep,e] using step
    subst y
    obtain ⟨m,z,firstSeg,mid,strict⟩ := (first x.state x.bit rail x.left x.right).scan rep
    obtain ⟨n,ys,secondSeg,out,_⟩ := (second _ _ _ _ t e).scan mid
    have pos : m ≠ 0 := by
      intro h
      have he := strict h
      cases hb : x.bit <;> simp [encoding,midway,colors,hb] at he
    refine ⟨m+n,ys,railNext t.dir,by omega,firstSeg.join secondSeg,?_⟩
    rcases t with ⟨w,d,j⟩
    cases d <;> exact out

theorem complete {x : Config State} {xs : List Token} {rail : Bool} {k : Nat}
    (stop : StopsIn (tmStep u15) k x) (rep : project xs = (x.word rail).map symbolCode) :
    ∃ n, seen (start xs) n := by
  induction stop generalizing xs rail with
  | stop h =>
    obtain ⟨b,w,clear⟩ := at_halt h rail
    obtain ⟨m,z,seg,hz,_⟩ := clear.scan rep
    obtain ⟨_,_,_,_,_,hit⟩ := pair hz
    obtain ⟨k,_,hs⟩ := hit.mpr rfl
    exact ⟨m+k, by unfold seen; rw [run_add,seg.1]; exact hs⟩
  | more h _ ih =>
    obtain ⟨m,z,r,_,seg,hz⟩ := advance h rep
    obtain ⟨k,hs⟩ := ih hz
    exact ⟨m+k, by unfold seen; rw [run_add,seg.1]; exact hs⟩

theorem sound {x : Config State} {xs : List Token} {rail : Bool} {n : Nat}
    (hit : seen (start xs) n) (rep : project xs = (x.word rail).map symbolCode) :
    ∃ k, StopsIn (tmStep u15) k x := by
  induction n using Nat.strongRecOn generalizing x xs rail with
  | ind n ih =>
    cases e : tmStep u15 x with
    | none => exact ⟨0,.stop e⟩
    | some y =>
      obtain ⟨m,z,r,pos,seg,hz⟩ := advance e rep
      have le : m ≤ n := Nat.le_of_not_lt fun h => seg.2 n h hit
      have hh : seen (start z) (n-m) := by
        unfold seen
        rw [←seg.1, ←run_add, Nat.add_sub_of_le le]
        exact hit
      obtain ⟨k,hk⟩ := ih (n-m) (by omega) hh hz
      exact ⟨k+1,.more e hk⟩

def input {n : Nat} (M : Machine (Fin n)) (z : Fin n × Tape) :=
  Weighted.encode (seed (((compile M 0 z).word false).map symbolCode))

/-- A test on the unmodified binary queue, with no interpreter clock,
source transition table or externally selected sample times in the test. -/
theorem halting_iff {n : Nat} (M : Machine (Fin n)) (z : Fin n × Tape) :
    (∃ k, StopsIn (sourceStep M) k z) ↔
    ∃ j, signal (run codedRules j (0,input M z)) := by
  rw [universal_simulation M z 0]
  have rep := Weighted.seed_project (((compile M 0 z).word false).map symbolCode)
  constructor
  · rintro ⟨k,h⟩
    exact complete h rep
  · rintro ⟨j,h⟩
    exact sound (n:=j) h rep

#print axioms halting_iff
end Detector
