import Computability.Source
import Computability.Compiler
import Computability.Packets

/-! # One computable reduction for both sampling schedules

For each fixed machine even the exact list constructor is primitive
recursive in the two tape lists and the scanned bit. Composing with the
fixed recognizer for K gives the same reduction for both polarities. -/
namespace CA.Effective
open Rule54Lean Tag Gate Strong Weak.InstanceBinary Primrec

theorem tape_sites_prim (l : Layout) (h : Host) {n : ℕ} (M : Machine (Fin n)) (q : Fin n) :
    Primrec (fun t : Bits × Bool × Bits => sites l h M (q,⟨t.1,t.2.1,t.2.2⟩)) := by
  obtain ⟨f,hf,he⟩ := sites_prim l h
  exact (hf.comp (compiler_prim M q)).of_eq fun _ => he M _

/-- A single function from indices to site lists. This records the shared
witness, including its first-hit guarantee, before taking projections. -/
theorem site_reduction (l : Layout) (h : Host) :
    ∃ f : ℕ → Sites, Primrec f ∧ ∀ i, Reduction h.number h.exchange (f i) (K i) := by
  obtain ⟨n,M,q,w,hw,hM⟩ := fixed_machine
  refine ⟨fun i => sites l h M (q,inputTape (w i)), ?_, ?_⟩
  · have g := (const ([] : Bits)).pair ((list_headI.comp hw).pair (list_tail.comp hw))
    exact ((tape_sites_prim l h M q).comp g).of_eq fun i => rfl
  · intro i
    rw [hM i]
    exact correct l h M (q,inputTape (w i))

/-- The target predicates quantify over all finite starts, including
noncanonical lists and time-zero hits. -/
theorem complete_for (h : Host) :
    CEComplete (fun s : Sites => ∃ t, run h.number (2*t) (draw s) 0 0 = true) ∧
    CEComplete (fun s : Sites => ∃ t, run h.number t (draw s) 0 0 = true) ∧
    CEComplete (fun s : Sites => ∃ t, run h.exchange (2*t) (neg (draw s)) 0 0 = false) ∧
    CEComplete (fun s : Sites => ∃ t, run h.exchange t (neg (draw s)) 0 0 = false) := by
  obtain ⟨f,hf,hf'⟩ := site_reduction .serial h
  exact ⟨complete_of_K (origin_re h.number 2) f hf.to_comp fun i => (hf' i).even,
    complete_of_K (any_tick_re h.number) f hf.to_comp fun i => (hf' i).anyTick,
    complete_of_K (dual_origin_re h.exchange 2) f hf.to_comp fun i => (hf' i).evenDual,
    complete_of_K (dual_any_tick_re h.exchange) f hf.to_comp fun i => (hf' i).anyTickDual⟩

theorem rule453_complete :
    CEComplete (fun s : List (ℤ × ℤ) =>
      ∃ t : ℕ, iter (Rule.ofNat 453).ca.step t (draw s) 0 0 = true) :=
  (complete_for .r453).2.1

theorem rule461_complete :
    CEComplete (fun s : List (ℤ × ℤ) =>
      ∃ t : ℕ, iter (Rule.ofNat 461).ca.step t (draw s) 0 0 = true) :=
  (complete_for .r461).2.1

end CA.Effective
