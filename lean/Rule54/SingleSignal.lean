import EarlyRules

/-! After the changed production the queue can no longer select the halt
letter, so a run has at most one signal. The argument follows single
frames, since fewer than two letters may be left between pads. -/
namespace Detector.Single
open Rule54Lean Weighted

/-- Letters of the frames that start at phase zero, if the first frame does
so exactly when active is true. -/
def selected : Bool → List Token → List Letter
  | _, [] => []
  | active, .pad _ :: xs => selected active xs
  | active, .real a :: xs => (if active then [a] else []) ++ selected (!active) xs

private theorem selected_sub (active : Bool) (xs : List Token) :
    ∀ a ∈ selected active xs, a ∈ project xs := by
  induction xs generalizing active with
  | nil => intro a h; exact h
  | cons t xs ih =>
    intro a h
    cases t with
    | pad l => exact ih active a h
    | real b =>
      change a ∈ b :: project xs
      cases active with
      | false => exact List.mem_cons_of_mem _ (ih true a (by simpa [selected] using h))
      | true =>
        rcases List.mem_cons.mp (by simpa [selected] using h) with rfl | h
        · exact .head _
        · exact List.mem_cons_of_mem _ (ih false a h)

private theorem selected_append {S : Letter → Prop} {active : Bool} {xs ys : List Token}
    (h : ∀ a ∈ selected active xs, S a) (k : ∀ a ∈ project ys, S a) :
    ∀ a ∈ selected active (xs++ys), S a := by
  induction xs generalizing active with
  | nil => exact fun a ha => k a (selected_sub active ys a ha)
  | cons t xs ih =>
    cases t with
    | pad l => exact ih (active:=active) h
    | real b =>
      intro a ha
      rcases List.mem_append.mp ha with m | m
      · exact h a (List.mem_append_left _ m)
      · exact ih (active:=!active) (fun a ha => h a (List.mem_append_right _ ha)) a m

private theorem signal_scan (r : Rules) (pre post : List Bool) (p k : Nat) (hk : k < pre.length)
    (h : signal (run r k (p,pre++post))) : some 98 ∈ (scan p pre).2 := by
  induction k generalizing p pre post with
  | zero =>
    cases pre with
    | nil => exact absurd hk (Nat.not_lt_zero _)
    | cons b bs =>
      obtain ⟨rfl,one⟩ := h
      have : b = true := by simpa [run] using one
      subst b
      exact .head _
  | succ k ih =>
    cases pre with
    | nil => exact absurd hk (Nat.not_lt_zero _)
    | cons b bs =>
      rw [scan]
      refine List.mem_append_right _ (ih bs (post ++ if b then encode (emit r (phaseLetter p)) else [])
        (next p) (by simpa using hk) ?_)
      simpa [run,step,List.append_assoc] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem real_scan : ∀ (a : Letter) (active : Bool),
    scan (clock active) (bits (.real a)) = (clock (!active),realEvents active a) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem pad_scan : ∀ (l : Size) (active : Bool),
    scan (clock active) (bits (.pad l)) = (clock active,List.replicate (needed l) none) := by
  decide +kernel

private theorem frame_length (t : Token) : 0 < (bits t).length := by
  cases t with
  | real a => simp [bits]; omega
  | pad l => simp only [bits,List.length_append,List.length_replicate]; omega

/-- Once every selected letter lies in a closed set without the halt letter,
there is no further signal. -/
theorem quiet_tail (r : Rules) {S : Letter → Prop} (closed : ∀ a, S a → ∀ b ∈ (r a).val, S b)
    (no : ¬S 98) (n : Nat) : ∀ (active : Bool) (xs : List Token),
    (∀ a ∈ selected active xs, S a) → ¬signal (run r n (clock active,encode xs)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro active xs h sig
    cases xs with
    | nil =>
      have still (n : Nat) (p : Nat) : run r n (p,[]) = (p,[]) := by
        induction n with
        | zero => rfl
        | succ n ih => rw [run,step]; exact ih
      rw [show encode [] = [] from rfl,still] at sig
      exact absurd sig.2 (by simp)
    | cons t xs =>
      have pos := frame_length t
      rw [show encode (t::xs) = bits t ++ encode xs from rfl] at sig
      by_cases early : n < (bits t).length
      · have m := signal_scan r _ _ _ n early sig
        cases t with
        | pad l => rw [pad_scan] at m; exact Option.some_ne_none _ (List.eq_of_mem_replicate m)
        | real a =>
          rw [real_scan] at m
          cases active with
          | false => simp [realEvents] at m
          | true =>
            have e : (98:Letter) = a := by simpa [realEvents] using m
            exact no (e ▸ h a (.head _))
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
      rw [run_add,consume] at sig
      cases t with
      | pad l =>
        rw [pad_scan,← encode_append] at sig
        refine ih k (by omega) active _ (selected_append (xs:=xs) h ?_) sig
        intro a ha
        rw [silent r _ (fun e he => List.eq_of_mem_replicate he)] at ha
        cases ha
      | real a =>
        rw [real_scan,← encode_append] at sig
        refine ih k (by omega) (!active) _ (selected_append (xs:=xs)
          (fun b hb => h b (List.mem_append_right _ hb)) ?_) sig
        intro b hb
        cases active with
        | false =>
          have e : project (outputs r (realEvents false a)) = [] := silent r _ (by simp [realEvents])
          rw [e] at hb; cases hb
        | true =>
          have e : project (outputs r (realEvents true a)) = (r a).val := by
            simp [realEvents,outputs,source]
          rw [e] at hb
          exact closed a (h a (.head _)) b hb

/-- The phase advances by one at each read. -/
private theorem phase_at (r : Rules) (pre post : List Bool) (p k : Nat) (hp : p < 396)
    (hk : k ≤ pre.length) : (run r k (p,pre++post)).1 = (p+k)%396 := by
  induction k generalizing p pre post with
  | zero => rw [run,Nat.add_zero,Nat.mod_eq_of_lt hp]
  | succ k ih =>
    cases pre with
    | nil => exact absurd hk (Nat.not_succ_le_zero _)
    | cons b bs =>
      have e : run r (k+1) (p,(b::bs)++post) =
          run r k (next p,bs++(post++if b then encode (emit r (phaseLetter p)) else [])) := by
        simp [run,step,List.append_assoc]
      rw [e,ih _ _ (next p) (show next p < 396 from Nat.mod_lt _ (by decide)) (by simpa using hk)]
      unfold next; omega

private theorem signal_scan_at (r : Rules) (pre post : List Bool) (p k : Nat)
    (hk : p < 396 ∧ k < pre.length) (h : signal (run r k (p,pre++post))) : (p+k)%396 = 98 := by
  rw [← phase_at r pre post p k hk.1 (by omega)]; exact h.1

set_option maxRecDepth 10000 in
/-- The halt letter at the head, and a tail whose other selected letters are
harmless. The signal comes at the one of this letter. -/
theorem single_from (r : Rules) {S : Letter → Prop} (closed : ∀ a, S a → ∀ b ∈ (r a).val, S b)
    (no : ¬S 98) (first : ∀ b ∈ (r 98).val, S b) (d : List Size) (ys : List Token)
    (h : ∀ a ∈ selected false ys, S a) (n : Nat)
    (sig : signal (run r n (0,encode (d.map Token.pad ++ .real 98 :: ys)))) :
    n = (encode (d.map Token.pad)).length+98 := by
  obtain ⟨es,hs,se⟩ := scan_pads d true
  rw [encode_append] at sig
  change signal (run r n (clock true,_)) at sig
  by_cases early : n < (encode (d.map Token.pad)).length
  · have m := signal_scan r _ _ _ n early sig
    rw [hs] at m
    exact absurd (se _ m) (by simp)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
  congr 1
  have e : encode (outputs r es) = encode ((outputs r es).map id) := by simp
  rw [run_add,consume,hs] at sig
  change signal (run r k (clock true,(bits (.real 98) ++ encode ys) ++ encode (outputs r es))) at sig
  rw [List.append_assoc,← encode_append] at sig
  have quiet : project (outputs r es) = [] := silent r es se
  by_cases inside : k < (bits (.real 98)).length
  · have s := signal_scan_at r (bits (.real 98)) (encode (ys ++ outputs r es)) 0 k
      ⟨by decide,inside⟩ sig
    rw [show (bits (.real 98)).length = 198 by decide +kernel] at inside
    have only : ∀ k < 198, (0+k)%396 = 98 → k = 98 := by decide +kernel
    exact only k inside s
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt inside)
    rw [run_add,consume,real_scan,← encode_append] at sig
    refine (quiet_tail r closed no m false _ (selected_append (selected_append h ?_) ?_) sig).elim
    · intro a ha; rw [quiet] at ha; cases ha
    · intro a ha
      have e : project (outputs r (realEvents true 98)) = (r 98).val := by
        simp [realEvents,outputs,source]
      rw [e] at ha
      exact first a ha

/-- Letters that can still occur after the changed production. -/
def grow (r : Rules) (l : List Letter) : List Letter := (l ++ l.flatMap fun a => (r a).val).eraseDups
def harmless (r : Rules) : List Letter := Nat.rec [0,4,99,100] (fun _ l => grow r l) 24

/-- The finite condition on a production table. -/
def Settles (r : Rules) : Prop :=
  (∀ a ∈ harmless r, ∀ b ∈ (r a).val, b ∈ harmless r) ∧ 98 ∉ harmless r ∧
  (∀ b ∈ (r 98).val, b ∈ harmless r) ∧ ∀ a ∈ ([0,99,100] : List Letter), a ∈ harmless r

instance (r : Rules) : Decidable (Settles r) := by unfold Settles; infer_instance

/-- The word in which the halt letter stands first, with the colours of
state nine. The letters in even positions are never selected. -/
def final (l m : Nat) : List Letter :=
  [98,95] ++ Tag.copies l [99,96] ++ [0,0] ++ Tag.copies m [100,97]

private theorem final_selected {ys : List Token} {l m : Nat}
    (h : project ys = (final l m).tail) :
    ∀ a ∈ selected false ys, a ∈ ([0,99,100] : List Letter) := by
  -- positions alternate along the projection, whatever the pads
  have alternate : ∀ (w : List Letter) (active : Bool) (ys : List Token), project ys = w →
      selected active ys = selected active (w.map Token.real) := by
    intro w active ys e
    subst e
    induction ys generalizing active with
    | nil => rfl
    | cons t ys ih =>
      cases t with
      | pad n => exact ih active
      | real a => change _ ++ _ = _ ++ _; rw [ih]; rfl
  rw [alternate _ _ _ h]
  have pairs (n : Nat) (a b : Letter) (w : List Token) (S : List Letter) (ha : a ∈ S)
      (hw : ∀ c ∈ selected true w, c ∈ S) :
      ∀ c ∈ selected true ((Tag.copies n [a,b]).map Token.real ++ w), c ∈ S := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      intro c hc
      change c ∈ [a] ++ ([] ++ selected true ((Tag.copies n [a,b]).map Token.real ++ w)) at hc
      rcases List.mem_append.mp hc with k | k
      · rw [List.mem_singleton.mp k]; exact ha
      · exact ih c k
  have tail : (final l m).tail.map Token.real =
      .real 95 :: ((Tag.copies l [99,96]).map Token.real ++
        (.real 0 :: .real 0 :: ((Tag.copies m [100,97]).map Token.real ++ []))) := by
    simp [final]
  rw [tail]
  change ∀ a ∈ [] ++ selected true _, _
  rw [List.nil_append]
  refine pairs l 99 96 _ _ (by decide) ?_
  intro c hc
  change c ∈ [0] ++ ([] ++ selected true _) at hc
  rcases List.mem_append.mp hc with k | k
  · rw [List.mem_singleton.mp k]; decide
  · exact pairs m 100 97 [] _ (by decide) (by intro c hc; cases hc) c k

open EarlyMarker in
/-- A run that reaches the final word without a signal has exactly one. -/
theorem at_most_one (r : Rules) (settled : Settles (replaceHalt r)) {q : Queue} {m : Nat}
    {xs : List Token} {l k : Nat} (reach : run r m q = (0,encode xs))
    (before : ∀ i < m, ¬signal (run r i q)) (word : project xs = final l k) :
    ∃ i, ∀ j, signal (run (replaceHalt r) j q) → j = i := by
  have same : ∀ i ≤ m, run (replaceHalt r) i q = run r i q := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [run_add,run_add,ih (by omega)]
      exact until_signal (before i (by omega))
  obtain ⟨d,ys,hx,hy⟩ := split_real xs 98 (final l k).tail word
  refine ⟨m+((encode (d.map Token.pad)).length+98),fun j sig => ?_⟩
  have late : m ≤ j := by
    by_cases c : j < m
    · rw [same j (by omega)] at sig; exact (before j c sig).elim
    · omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le late
  rw [run_add,same m (Nat.le_refl _),reach,hx] at sig
  congr 1
  exact single_from (replaceHalt r) (S:=(· ∈ harmless (replaceHalt r))) settled.1 settled.2.1
    settled.2.2.1 d ys (fun a ha => settled.2.2.2 a (final_selected hy a ha)) i sig

end Detector.Single
