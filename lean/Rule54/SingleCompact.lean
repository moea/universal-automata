import LogspaceSignal
import SingleSignal

/-! The loader and the interpreter reach the halt letter with the word of
SingleSignal, so the changed program has at most one signal. -/
namespace Detector.Loader.Signal
open Rule54Lean SourceMachine Weighted Tag U15Universal

theorem reach_final {x : Config State} {xs : List Token} {rail : Bool} {k : Nat}
    (stop : StopsIn (tmStep u15) k x) (rep : project xs = (x.word rail).map recode) :
    ∃ n ys l r, segment (queue xs) (queue ys) n ∧ project ys = Single.final l r := by
  induction stop generalizing xs rail with
  | @stop x h =>
    have hm := u15_unique_halt x.state x.bit
    have e : u15 x.state x.bit = none := by simpa [tmStep] using h
    rw [e] at hm
    simp at hm
    obtain ⟨n,ys,seg,out,_⟩ := clear_scan (first x.state x.bit rail x.left x.right) rep
    refine ⟨n,ys,x.left,x.right,seg,?_⟩
    have pairs (n : Nat) (a b : Symbol) :
        (copies n [a,b]).map recode = copies n [recode a,recode b] := by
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
private theorem settled : Single.Settles (EarlyMarker.replaceHalt Loader.rules) := by decide +kernel

theorem single {n : Nat} (M : Machine (Fin n)) (z : Fin n × Tape) :
    let t := UniversalCheckpoint.initialTape M z
    ∃ i, ∀ j, signal (run (EarlyMarker.replaceHalt Loader.rules) j (0,compact t (width t))) → j = i := by
  intro t
  by_cases halts : ∃ k, StopsIn (sourceStep M) k z
  · rw [universal_simulation M z 0] at halts
    obtain ⟨k,h⟩ := halts
    have s := planned_input t rfl (width t) (width_spec t)
    obtain ⟨m,ys,seg,hy,_⟩ := quiet_scan s (Weighted.seed_project _)
    have rep : project ys = ((compile M 0 z).word false).map recode := by
      rw [UniversalCheckpoint.compile_initial,hy,List.map_map]
      rfl
    obtain ⟨m',zs,l,r,seg',word⟩ := reach_final h rep
    have all := seg.join seg'
    exact Single.at_most_one Loader.rules settled all.1 all.2 word
  · refine ⟨0,fun j sig => (halts ?_).elim⟩
    rw [halting_iff M z _ (width_spec t)]
    exact (EarlyMarker.invariant _ _).mp ⟨j,sig⟩

end Detector.Loader.Signal
