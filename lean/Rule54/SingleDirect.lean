import Halting
import SingleSignal

/-! The same for the program of the interpreter with the changed production. -/
namespace Detector
open Rule54Lean SourceMachine Weighted Tag U15Universal

private theorem reach_final {x : Config State} {xs : List Token} {rail : Bool} {k : Nat}
    (stop : StopsIn (tmStep u15) k x) (rep : project xs = (x.word rail).map symbolCode) :
    ∃ n ys l r, segment (start xs) (start ys) n ∧ project ys = Single.final l r := by
  induction stop generalizing xs rail with
  | @stop x h =>
    have hm := u15_unique_halt x.state x.bit
    have e : u15 x.state x.bit = none := by simpa [tmStep] using h
    rw [e] at hm
    simp at hm
    obtain ⟨n,ys,seg,out,_⟩ := (first x.state x.bit rail x.left x.right).scan rep
    refine ⟨n,ys,x.left,x.right,seg,?_⟩
    have pairs (n : Nat) (a b : Symbol) :
        (copies n [a,b]).map symbolCode = copies n [symbolCode a,symbolCode b] := by
      induction n with
      | zero => rfl
      | succ n ih => rw [copies,List.map_append,ih]; rfl
    rw [out,hm.1,hm.2]
    unfold midway Single.final
    simp only [colors,List.map_append,pairs]
    rfl
  | more h _ ih =>
    obtain ⟨m,z,r,_,seg,hz⟩ := advance h rep
    obtain ⟨n,ys,l,r',seg',hy⟩ := ih hz
    exact ⟨m+n,ys,l,r',seg.join seg',hy⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem settled : Single.Settles earlyRules := by decide +kernel

theorem EarlyMarker.single {n : Nat} (M : Machine (Fin n)) (z : Fin n × Tape) :
    ∃ i, ∀ j, signal (run earlyRules j (0,input M z)) → j = i := by
  by_cases halts : ∃ k, StopsIn (sourceStep M) k z
  · rw [universal_simulation M z 0] at halts
    obtain ⟨k,h⟩ := halts
    have rep := Weighted.seed_project (((compile M 0 z).word false).map symbolCode)
    obtain ⟨m,zs,l,r,seg,word⟩ := reach_final h rep
    exact Single.at_most_one codedRules settled seg.1 seg.2 word
  · refine ⟨0,fun j sig => (halts ?_).elim⟩
    rw [halting_iff M z]
    exact (EarlyMarker.invariant _ _).mp ⟨j,sig⟩

end Detector
