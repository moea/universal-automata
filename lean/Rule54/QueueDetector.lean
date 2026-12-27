import TagDetector

/-! Detect halting by the deleted bit and phase alone. We count every
individual binary deletion, including ones inside padding and discarded frames. -/
namespace Detector
open Rule54Lean SourceMachine Weighted

abbrev Queue := Nat × List Bool
def signal (s : Queue) : Prop := s.1 = 98 ∧ s.2.head? = some true
def seen (s : Queue) (n : Nat) := signal (run codedRules n s)
def start (xs : List Token) : Queue := (0, Weighted.encode xs)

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
    let tail := post ++ if b then Weighted.encode (emit codedRules (phaseLetter p)) else []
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
      (clock (!active), realEvents active a) := by decide

/-- A tag step consumes a positive number of bits. Exactly one of its
two real symbols can cause the signal. Padding can occur in either slot. -/
theorem pair {xs : List Token} {a b : Symbol} {w : List Symbol}
    (hx : project xs = ((a::b::w).map symbolCode)) :
    ∃ n ys, 0 < n ∧ run codedRules n (start xs) = start ys ∧
      project ys = (w ++ prod a).map symbolCode ∧
      ((∃ k < n, seen (start xs) k) ↔ a = marker) := by
  obtain ⟨d,u,hx',hu⟩ := split_real xs (symbolCode a) _ hx
  obtain ⟨f,z,hu',hz⟩ := split_real u (symbolCode b) _ hu
  obtain ⟨es,he,se⟩ := scan_pads d true
  obtain ⟨fs,hf,sf⟩ := scan_pads f false
  let pre := Weighted.encode (d.map Token.pad) ++ Weighted.bits (.real (symbolCode a)) ++
    Weighted.encode (f.map Token.pad) ++ Weighted.bits (.real (symbolCode b))
  let fired := es ++ [some (symbolCode a)] ++ fs ++ [none]
  have scanEq : scan 0 pre = (0,fired) := by
    change scan (clock true) _ = _
    unfold pre
    rw [scan_append, scan_append (clock true), scan_append (clock true), he]
    simp only [real_scan, Bool.not_true, Bool.not_false, hf]
    rfl
  have eq : Weighted.encode xs = pre ++ Weighted.encode z := by
    simp [hx',hu',pre,Weighted.encode,List.append_assoc]
  refine ⟨pre.length,z ++ outputs codedRules fired,?_,?_,?_,?_⟩
  · simp [pre,Weighted.bits]; omega
  · unfold start
    rw [eq,consume,scanEq,encode_append]
  · have h := silent codedRules es se
    have g := silent codedRules fs sf
    unfold outputs at h g
    simp [fired, outputs, h, g, source, hz, at_code, prod]
  · unfold start
    rw [eq,←scan_iff,scanEq]
    have ne : some 98 ∉ es := fun h => by cases se _ h
    have nf : some 98 ∉ fs := fun h => by cases sf _ h
    have code : (98 : Weighted.Letter) = symbolCode a ↔ a = marker := by
      constructor
      · intro e
        have h := congrArg fromCode e
        rw [from_code] at h
        exact h.symm
      · rintro rfl; rfl
    simp [fired, ne, nf, code]

def segment (s t : Queue) (n : Nat) : Prop :=
  run codedRules n s = t ∧ ∀ k < n, ¬seen s k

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

theorem Clear.scan {u v : List Symbol} (h : Clear u v) {xs : List Token}
    (hx : project xs = u.map symbolCode) :
    ∃ n ys, segment (start xs) (start ys) n ∧ project ys = v.map symbolCode ∧ (n=0 → u=v) := by
  induction h generalizing xs with
  | done => exact ⟨0,xs,⟨rfl,by simp⟩,hx,fun _ => rfl⟩
  | pop ne _ ih =>
    obtain ⟨m,z,hm,he,hz,hit⟩ := pair hx
    obtain ⟨n,ys,hs,hy,_⟩ := ih hz
    have seg : segment (start xs) (start z) m :=
      ⟨he, fun k hk sig => ne (hit.mp ⟨k,hk,sig⟩)⟩
    exact ⟨m+n,ys,seg.join hs,hy,by omega⟩

end Detector
