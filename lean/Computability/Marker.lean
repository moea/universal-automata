import Computability.Strong

/-! # Four horizontal cells on either uniform background

The occurrence problem takes arbitrary lists of signed coordinates.
To switch the uniform background, advance the marked start by one tick
and list the new exceptions. Since the constructed starts have no match
at time zero, the shift preserves the answer. -/

namespace CA.Effective
open Gate Strong Weak.InstanceBinary Primrec

namespace Marker

/- Each site can affect only the five sites whose neighbourhood contains it. -/
private def affected (p : Point) : Sites :=
  vonNeumann.map fun d => (p.1 - d.1, p.2 - d.2)

private theorem affected_prim : Primrec affected := by
  have sub : Primrec₂ fun x y : ℤ => x - y := by
    have inv : Primrec (fun y : ℤ => -y) :=
      (difference.comp negPart_int toNat_int).of_eq fun y => by omega
    exact (add_int.comp fst (inv.comp snd)).to₂.of_eq fun x y => (sub_eq_add_neg x y).symm
  exact list_map (const vonNeumann) (to₂ <|
    (sub.comp (fst.comp fst) (fst.comp snd)).pair (sub.comp (snd.comp fst) (snd.comp snd)))

/-- After one update of a finite set of ones, record the zeros in the
new all-one background. Duplicates need not be removed. -/
def nextSites (h : Host) (s : Sites) : Sites :=
  (s.flatMap affected).filter fun p => !run h.number 1 (draw s) p.1 p.2

theorem nextSites_length (h : Host) (s : Sites) : (nextSites h s).length ≤ 5 * s.length := by
  have size : (s.flatMap affected).length = 5 * s.length := by
    induction s with
    | nil => rfl
    | cons p s ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ,
        show (affected p).length = 5 from rfl, Nat.add_comm]
  exact (List.length_filter_le _ _).trans size.le

theorem nextSites_prim (h : Host) : Primrec (nextSites h) := by
  have step := (eval_prim (Rule.ofNat h.number).ca draw draw_prim).comp
    (fst.pair ((const 1).pair snd))
  unfold nextSites
  simp only [← List.filterMap_eq_filter]
  apply listFilterMap (list_flatMap Primrec.id (affected_prim.comp₂ Primrec₂.right))
  exact to₂ <| Primrec.ite (Primrec.eq.comp (Primrec.not.comp step) (const true))
    (option_some.comp snd) (const none)

theorem nextSites_step (h : Host) (s : Sites) :
    neg (draw (nextSites h s)) = (Rule.ofNat h.number).ca.step (draw s) := by
  funext x y
  have outside (far : (x,y) ∉ s.flatMap affected) : run h.number 1 (draw s) x y = true := by
    let A := (Rule.ofNat h.number).ca
    have quiet : (fun i => draw s (x + (A.nbhd.get i).1) (y + (A.nbhd.get i).2)) =
        fun _ => false := by
      funext i
      apply decide_eq_false
      intro mem
      apply far
      exact List.mem_flatMap.mpr ⟨_,mem,List.mem_map.mpr
        ⟨A.nbhd.get i, List.get_mem _ _, by simp⟩⟩
    change A.rule _ = true
    rw [quiet]
    unfold A
    cases h <;> decide
  change (!decide ((x,y) ∈ nextSites h s)) = run h.number 1 (draw s) x y
  by_cases mem : (x,y) ∈ s.flatMap affected
  · simp [nextSites,mem]
  · simp [nextSites,mem,outside mem]

theorem nextSites_exchange (h : Host) (s : Sites) :
    draw (nextSites h s) = (Rule.ofNat h.exchange).ca.step (neg (draw s)) := by
  rw [h.exchange_rule, Rule.step_exch, ← nextSites_step]
  funext x y
  exact (Bool.not_not _).symm

/-- A fixed four-site pattern can be searched for without any promise
on the start, the time of the first match or its spatial alignment. -/
theorem hit_re (r : ℕ) (L : ℤ) (b : Bool) (seed : Sites → Scene)
    (hs : Primrec₂ fun s (p : Point) => seed s p.1 p.2) :
    REPred (fun s => ∃ t, MarkerHit r L b (seed s) t) := by
  let pattern : List (ℤ × ℤ × Bool) := [(0,0,b), (L,0,!b), (2*L,0,!b), (3*L,0,b)]
  refine (occurrence_re (Rule.ofNat r).ca seed hs pattern).of_eq ?_
  intro s
  simp [MarkerHit, run, pattern]

private theorem advance {r : ℕ} {L : ℤ} {b : Bool} {c : Scene}
    (zero : ¬ MarkerHit r L b c 0) :
    (∃ t, MarkerHit r L b c t) ↔ ∃ t, MarkerHit r L b ((Rule.ofNat r).ca.step c) t := by
  constructor
  · rintro ⟨_ | t, matchAt⟩
    · exact (zero matchAt).elim
    · exact ⟨t,matchAt⟩
  · rintro ⟨t,matchAt⟩
    exact ⟨t+1,matchAt⟩

/-- Both exchanged rules use the same list of exceptions after the shift.
Each rule keeps its original pattern on the opposite background. -/
theorem shifted {h : Host} {L : ℤ} {s : Sites} {halts : Prop}
    (m : MarkerReduction h L s halts) :
    (halts ↔ ∃ t, MarkerHit h.number L true (neg (draw (nextSites h s))) t) ∧
    (halts ↔ ∃ t, MarkerHit h.exchange L false (draw (nextSites h s)) t) := by
  constructor
  · rw [nextSites_step]
    exact m.base.trans (advance m.zero)
  · rw [nextSites_exchange]
    exact m.dual.trans (advance m.zeroDual)

end Marker

open Rule54Lean Tag Marker

/-- For each sufficiently large odd spacing and each host, the same
13 entries prefix every serialized instance. A single recognizer for K
works at all these spacings on both hosts. Both primitive recursive
functions produce the actual ordered lists. -/
theorem marker_reduction :
    ∃ (D : ℤ) (n : ℕ) (M : Machine (Fin n)) (q : Fin n) (w : ℕ → Bits), Primrec w ∧
    ∀ L : ℤ, D < L → L % 2 = 1 → ∀ h : Host, ∃ m : Sites, m.length = 13 ∧
      Primrec (fun xs => m ++ binarySites .serial h xs) ∧
      (∀ xs, MarkerReduction h L (m ++ binarySites .serial h xs) (haltingCode xs)) ∧
      let f := fun i => m ++ sites .serial h M (q,inputTape (w i))
      Primrec f ∧ ∀ i, MarkerReduction h L (f i) (K i) := by
  obtain ⟨D,install⟩ := Strong.marker_large
  obtain ⟨n,M,q,w,hw,hM⟩ := fixed_machine
  refine ⟨D,n,M,q,w,hw,fun L large odd h => ?_⟩
  obtain ⟨m,size,hm⟩ := install L large odd h
  refine ⟨m,size,list_append.comp (const m) (binarySites_prim .serial h), marker_binary hm, ?_, ?_⟩
  · have tape := (const ([] : Bits)).pair ((list_headI.comp hw).pair (list_tail.comp hw))
    exact list_append.comp (const m) (((tape_sites_prim .serial h M q).comp tape).of_eq fun _ => rfl)
  · intro i
    rw [hM i]
    exact hm _ _

/-- Unrestricted horizontal 1001, or 0110 on the exchange, at any fixed
sufficiently large odd spacing. The input is any finite list of exceptions
to the indicated background. All four predicates include time zero. -/
theorem marker_complete :
    ∃ D : ℤ, ∀ L : ℤ, D < L → L % 2 = 1 → ∀ h : Host,
      CEComplete (fun s : Sites => ∃ t, MarkerHit h.number L true (draw s) t) ∧
      CEComplete (fun s : Sites => ∃ t, MarkerHit h.number L true (neg (draw s)) t) ∧
      CEComplete (fun s : Sites => ∃ t, MarkerHit h.exchange L false (neg (draw s)) t) ∧
      CEComplete (fun s : Sites => ∃ t, MarkerHit h.exchange L false (draw s) t) := by
  obtain ⟨D,n,M,q,w,_,hosts⟩ := marker_reduction
  refine ⟨D,fun L large odd h => ?_⟩
  obtain ⟨m,_,_,_,hf,correct⟩ := hosts L large odd h
  let f := fun i => m ++ sites .serial h M (q,inputTape (w i))
  have hg := ((nextSites_prim h).comp hf).to_comp
  exact ⟨complete_of_K (hit_re _ _ _ draw draw_prim) f hf.to_comp fun i => (correct i).base,
    complete_of_K (hit_re _ _ _ _ dual_prim) _ hg fun i => (shifted (correct i)).1,
    complete_of_K (hit_re _ _ _ _ dual_prim) f hf.to_comp fun i => (correct i).dual,
    complete_of_K (hit_re _ _ _ draw draw_prim) _ hg fun i => (shifted (correct i)).2⟩

end CA.Effective

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 300000

run_cmd do
  let roots := #[``CA.Effective.Marker.nextSites_prim, ``CA.Effective.Marker.nextSites_length,
    ``CA.Effective.Marker.nextSites_step, ``CA.Effective.Marker.nextSites_exchange,
    ``CA.Effective.Marker.hit_re, ``CA.Effective.Marker.shifted,
    ``CA.Effective.marker_reduction, ``CA.Effective.marker_complete]
  let (_, proof) := ((roots.forM CollectAxioms.collect).run (← getEnv)).run {}
  for ax in proof.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Checked {roots.size} marker roots with axioms {proof.axioms}"
