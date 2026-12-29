import Halting
import Rule54Lean.UniversalCheckpoint
import LogspaceSchedule

/-! Track the phase-98 signal throughout the modified binary queue.
Adapt the scan and interpreter proofs of QueueDetector and Halting to
the new production table, including all steps of the loader prefix. -/
namespace Detector.Loader
open Rule54Lean

private theorem to_counted {u v : List Code} (h : Tag.Runs prod u v) :
    ∃ k, Weighted.TagRun rules k u v := by
  induction h with
  | refl => exact ⟨0,.refl _⟩
  | @cons u v w hs _ ih =>
    obtain ⟨k,hk⟩ := ih
    match u with
    | [] | [_] => contradiction
    | a::b::tail =>
      simp only [Tag.step, Option.some.injEq] at hs
      subst v
      exact ⟨k+1,.next a b tail hk⟩

/-- The modified binary queue reaches the folded interpreter with the same
projection. The protection invariant holds on the entire orbit. -/
theorem compact_queue {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × SourceMachine.Tape)
    (m : Nat) (hw : (UniversalCheckpoint.initialTape M z).right.length ≤ 2^m) :
    let t := UniversalCheckpoint.initialTape M z
    (∃ q ys, Weighted.run rules q (0,compact t m) = (0,Weighted.encode ys) ∧
      Weighted.project ys = ((SourceMachine.encode 0 t false).map SourceMachine.symbolCode).map fold) ∧
    (∀ a, 3 ≤ (Weighted.run rules a (0,compact t m)).2.count true) := by
  let t := UniversalCheckpoint.initialTape M z
  have s := planned_input t rfl m hw
  obtain ⟨k,hk⟩ := to_counted s.runs
  obtain ⟨q,ys,_,hq,hy⟩ := Weighted.simulate_prefixes rules hk _ (Weighted.seed_project _)
  exact ⟨⟨q,ys,hq,hy⟩, Weighted.guarded_orbit _ _⟩

#print axioms compact_queue
end Detector.Loader

namespace Detector.Loader.Signal
open Rule54Lean SourceMachine Weighted

def seen (s : Queue) (n : Nat) := signal (run Loader.rules n s)
def queue (xs : List Token) : Queue := (0, Weighted.encode xs)

private theorem phase98 (p : Nat) : phaseLetter p = some 98 ↔ p = 98 := by
  unfold phaseLetter
  split
  · simp [Fin.ext_iff]; rfl
  · rename_i h
    simp; omega

/-- A phase-98 emission occurs exactly at a successful test within this scan. -/
private theorem scan_iff (p : Nat) (pre post : List Bool) :
    some 98 ∈ (scan p pre).2 ↔ ∃ k < pre.length, seen (p, pre ++ post) k := by
  induction pre generalizing p post with
  | nil => simp [scan]
  | cons b bs ih =>
    have now : seen (p, (b::bs) ++ post) 0 ↔ p = 98 ∧ b = true := by
      simp [seen, run, signal]
    let tail := post ++ if b then Weighted.encode (emit Loader.rules (phaseLetter p)) else []
    have later (k : Nat) : seen (p, (b::bs) ++ post) (k+1) ↔
        seen (Weighted.next p, bs ++ tail) k := by
      simp [seen, run, step, tail, List.append_assoc]
    have splitTime : (∃ k < (b::bs).length, seen (p,(b::bs) ++ post) k) ↔
        (p = 98 ∧ b = true) ∨ ∃ k < bs.length, seen (Weighted.next p, bs ++ tail) k := by
      constructor
      · rintro ⟨_|k,hk,hs⟩
        · exact .inl (now.mp hs)
        · exact .inr ⟨k,Nat.lt_of_succ_lt_succ hk,(later k).mp hs⟩
      · rintro (h | ⟨k,hk,hs⟩)
        · exact ⟨0, by simp, now.mpr h⟩
        · exact ⟨k+1,Nat.succ_lt_succ hk,(later k).mpr hs⟩
    rw [splitTime, ←ih]
    cases b <;> simp [scan, eq_comm (a:=some (98 : Weighted.Letter)), phase98]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem real_scan : ∀ (a : Weighted.Letter) (active : Bool),
    scan (clock active) (Weighted.bits (.real a)) =
      (clock (!active), realEvents active a) := by decide +kernel

/-- A tag step consumes a positive number of bits. Exactly one of its
two real symbols can cause the signal. Padding can occur in either slot. -/
theorem pair {xs : List Token} {a b : Code} {w : List Code}
    (hx : project xs = (a::b::w)) :
    ∃ n ys, 0 < n ∧ run Loader.rules n (queue xs) = queue ys ∧
      project ys = w ++ Loader.prod a ∧
      ((∃ k < n, seen (queue xs) k) ↔ a = 98) := by
  obtain ⟨d,u,hx',hu⟩ := split_real xs a _ hx
  obtain ⟨f,z,hu',hz⟩ := split_real u b _ hu
  obtain ⟨es,he,se⟩ := scan_pads d true
  obtain ⟨fs,hf,sf⟩ := scan_pads f false
  let pre := Weighted.encode (d.map Token.pad) ++ Weighted.bits (.real a) ++
    Weighted.encode (f.map Token.pad) ++ Weighted.bits (.real b)
  let fired := es ++ [some a] ++ fs ++ [none]
  have scanEq : scan 0 pre = (0,fired) := by
    change scan (clock true) _ = _
    unfold pre
    rw [scan_append, scan_append (clock true), scan_append (clock true), he]
    simp only [real_scan, Bool.not_true, Bool.not_false, hf]
    rfl
  have eq : Weighted.encode xs = pre ++ Weighted.encode z := by
    simp [hx',hu',pre,Weighted.encode,List.append_assoc]
  refine ⟨pre.length,z ++ outputs Loader.rules fired,?_,?_,?_,?_⟩
  · simp [pre,Weighted.bits]; omega
  · unfold queue
    rw [eq,consume,scanEq,encode_append]
  · have h := silent Loader.rules es se
    have g := silent Loader.rules fs sf
    unfold outputs at h g
    simp [fired, outputs, h, g, Weighted.source, hz, Loader.rules]
  · unfold queue
    rw [eq,←scan_iff,scanEq]
    have ne : some 98 ∉ es := fun h => by cases se _ h
    have nf : some 98 ∉ fs := fun h => by cases sf _ h
    simp [fired, ne, nf, eq_comm (a:=(98:Code))]

def segment (s t : Queue) (n : Nat) : Prop :=
  run Loader.rules n s = t ∧ ∀ k < n, ¬seen s k

theorem segment.join {s t u : Queue} {m n : Nat} (h : segment s t m) (g : segment t u n) :
    segment s u (m+n) := by
  refine ⟨by rw [run_add,h.1,g.1],?_⟩
  intro k hk
  by_cases lt : k < m
  · exact h.2 k lt
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
  unfold seen
  rw [run_add,h.1]
  exact g.2 i (by omega)

theorem quiet_scan {u v : List Code} (h : Quiet u v) {xs : List Token}
    (hx : project xs = u) :
    ∃ n ys, segment (queue xs) (queue ys) n ∧ project ys = v ∧ (n=0 → u=v) := by
  induction h generalizing xs with
  | done => exact ⟨0,xs,⟨rfl,by simp⟩,hx,fun _ => rfl⟩
  | pop ne _ ih =>
    obtain ⟨m,z,hm,he,hz,hit⟩ := pair hx
    obtain ⟨n,ys,hs,hy,_⟩ := ih hz
    have seg : segment (queue xs) (queue z) m :=
      ⟨he, fun k hk sig => ne (hit.mp ⟨k,hk,sig⟩)⟩
    exact ⟨m+n,ys,seg.join hs,hy,by omega⟩

def recode (a : Symbol) := fold (symbolCode a)

private theorem recode_prod (a : Symbol) :
    Loader.prod (recode a) = (Detector.prod a).map recode := by
  rw [recode,(table _).2.1,at_code,List.map_map]
  rfl

private theorem recode_marker (a : Symbol) : recode a = 98 ↔ a = marker := by
  rw [recode,(table _).2.2]
  constructor
  · intro e
    have h := congrArg fromCode e
    rw [from_code] at h
    exact h
  · rintro rfl; rfl

private theorem clear_scan {u v : List Symbol} (h : Clear u v) {xs : List Token}
    (hx : project xs = u.map recode) :
    ∃ n ys, segment (queue xs) (queue ys) n ∧ project ys = v.map recode ∧ (n=0 → u=v) := by
  induction h generalizing xs with
  | done => exact ⟨0,xs,⟨rfl,by simp⟩,hx,fun _ => rfl⟩
  | @pop a b w v ne _ ih =>
    simp only [List.map_cons] at hx
    obtain ⟨m,z,hm,he,hz,hit⟩ := pair hx
    rw [recode_prod,←List.map_append] at hz
    obtain ⟨n,ys,hs,hy,_⟩ := ih hz
    have seg : segment (queue xs) (queue z) m :=
      ⟨he, fun k hk sig => ne ((recode_marker a).mp (hit.mp ⟨k,hk,sig⟩))⟩
    exact ⟨m+n,ys,seg.join hs,hy,by omega⟩

open Tag U15Universal
/-- Every defined interpreter step consumes at least one binary deletion,
and none of the intermediate deletions can fire the detector. -/
theorem advance {x y : Config State} {xs : List Token} {rail : Bool}
    (step : tmStep u15 x = some y) (rep : project xs = (x.word rail).map recode) :
    ∃ n ys rail', 0 < n ∧ segment (queue xs) (queue ys) n ∧
      project ys = (y.word rail').map recode := by
  cases e : u15 x.state x.bit with
  | none => simp [tmStep,e] at step
  | some t =>
    have eq : x.after t = y := by simpa [tmStep,e] using step
    subst y
    obtain ⟨m,z,firstSeg,mid,strict⟩ := clear_scan (first x.state x.bit rail x.left x.right) rep
    obtain ⟨n,ys,secondSeg,out,_⟩ := clear_scan (second _ _ _ _ t e) mid
    have pos : m ≠ 0 := by
      intro h
      have he := strict h
      cases hb : x.bit <;> simp [encoding,midway,colors,hb] at he
    refine ⟨m+n,ys,railNext t.dir,by omega,firstSeg.join secondSeg,?_⟩
    rcases t with ⟨w,d,j⟩
    cases d <;> exact out

theorem complete {x : Config State} {xs : List Token} {rail : Bool} {k : Nat}
    (stop : StopsIn (tmStep u15) k x) (rep : project xs = (x.word rail).map recode) :
    ∃ n, seen (queue xs) n := by
  induction stop generalizing xs rail with
  | stop h =>
    obtain ⟨b,w,clear⟩ := at_halt h rail
    obtain ⟨m,z,seg,hz,_⟩ := clear_scan clear rep
    simp only [List.map_cons] at hz
    obtain ⟨_,_,_,_,_,hit⟩ := pair hz
    obtain ⟨k,_,hs⟩ := hit.mpr rfl
    exact ⟨m+k, by unfold seen; rw [run_add,seg.1]; exact hs⟩
  | more h _ ih =>
    obtain ⟨m,z,r,_,seg,hz⟩ := advance h rep
    obtain ⟨k,hs⟩ := ih hz
    exact ⟨m+k, by unfold seen; rw [run_add,seg.1]; exact hs⟩

theorem sound {x : Config State} {xs : List Token} {rail : Bool} {n : Nat}
    (hit : seen (queue xs) n) (rep : project xs = (x.word rail).map recode) :
    ∃ k, StopsIn (tmStep u15) k x := by
  induction n using Nat.strongRecOn generalizing x xs rail with
  | ind n ih =>
    cases e : tmStep u15 x with
    | none => exact ⟨0,.stop e⟩
    | some y =>
      obtain ⟨m,z,r,pos,seg,hz⟩ := advance e rep
      have le : m ≤ n := Nat.le_of_not_lt fun h => seg.2 n h hit
      have hh : seen (queue z) (n-m) := by
        unfold seen
        rw [←seg.1, ←run_add, Nat.add_sub_of_le le]
        exact hit
      obtain ⟨k,hk⟩ := ih (n-m) (by omega) hh hz
      exact ⟨k+1,.more e hk⟩

/-- Include all binary deletions during loading and during the simulation. -/
theorem halting_iff {n : Nat} (M : Machine (Fin n)) (z : Fin n × Tape)
    (m : Nat) (hw : (UniversalCheckpoint.initialTape M z).right.length ≤ 2^m) :
    (∃ k, StopsIn (sourceStep M) k z) ↔
    ∃ j, signal (run Loader.rules j (0,compact (UniversalCheckpoint.initialTape M z) m)) := by
  rw [universal_simulation M z 0]
  let t := UniversalCheckpoint.initialTape M z
  have s := planned_input t rfl m hw
  obtain ⟨n,ys,seg,hy,_⟩ := quiet_scan s (Weighted.seed_project _)
  have rep : project ys = ((compile M 0 z).word false).map recode := by
    rw [UniversalCheckpoint.compile_initial,hy,List.map_map]
    rfl
  change segment (0,compact t m) (queue ys) n at seg
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨j,hj⟩ := complete h rep
    exact ⟨n+j,by rw [run_add,seg.1]; exact hj⟩
  · rintro ⟨j,hj⟩
    have le : n ≤ j := Nat.le_of_not_lt fun h => seg.2 j h hj
    apply sound (n:=j-n) _ rep
    unfold seen
    rw [←seg.1,←run_add,Nat.add_sub_of_le le]
    exact hj

#print axioms quiet_scan
#print axioms halting_iff
end Detector.Loader.Signal
namespace Detector.Loader
open Rule54Lean SourceMachine U15Universal U15BiTag U15Print Clockwise

private theorem tokens_zeros (k : Nat) :
    (tokens (List.replicate k false)).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tokens] at *
    rw [List.replicate_succ,List.flatMap_cons,List.length_append,ih]
    change 2 + _ = _
    omega

private theorem data_length {n : Nat} (w : List Bool) :
    (tokens (frames alphabet (controls n)
      (w.map fun b => .inl (.data (.bit b))))).length ≤ 48*w.length := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons b w ih =>
    unfold frames tokens at *
    rw [List.map_cons,List.flatMap_cons,List.flatMap_append,List.length_append]
    have size : (tokens (frame alphabet (controls n) (.inl (.data (.bit b))))).length ≤ 48 := by
      cases b <;> rw [frame] <;> decide
    unfold tokens at size
    rw [List.length_cons]
    omega

/-- The interpreter's right tape is linear in both tape rays. -/
theorem tape_upper {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) (t : Tape) :
    (UniversalCheckpoint.initialTape M (i,t)).right.length ≤
      48 * (t.left.length + t.right.length) + 480*n + 76 := by
  have len (w : List (Fin n)) : (w.flatMap U15Universal.row).length = 6*w.length := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
      exact Nat.add_comm _ _
  have ctl : (controls n).length = 6*n := by rw [controls,len,List.length_finRange]
  let e : Q (Fin n) := .seek i t.head
  have h : (tokens (frame alphabet (controls n) (.inr (some e)))).length ≤ 480*n := by
    have pos := List.idxOf_lt_length_of_mem (controls_mem e)
    rw [frame,tokens_zeros,nE]
    change 2*(10*(4*(_+1))) ≤ 480*n
    omega
  have a : (tokens (frame alphabet (controls n) (.inl .mark))).length = 8 := rfl
  have b : (tokens (frame alphabet (controls n) (.inl (.data .boundary)))).length = 68 := rfl
  have l := data_length (n:=n) t.left.reverse
  have r := data_length (n:=n) t.right
  rw [List.length_reverse] at l
  change (tokens (frames alphabet (controls n) (nwEncoding i t))).length ≤ _
  rw [nwEncoding_form,around]
  simp only [frames,tokens,List.map_append,List.map_map,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.length_append,
    List.length_nil,Function.comp_def] at *
  unfold e at h
  omega

#print axioms tape_upper
end Detector.Loader
