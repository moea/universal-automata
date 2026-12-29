import Logic
import SerialObserve

/-! Closing the circuit supplies every signal required by the planar
    installation. The arguments to each reduction are just the source
    machine and its input. -/
namespace CA.SerialLine.Planar
open Rule54Lean Tag SourceMachine U15Universal
open Gate Gate.Node Gate.Node.System
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

theorem pins : PinsOK M z :=
  Logic.outputs hostRule (delay M z) (Stream15.input M z) (large _) (enabled M z)
    (by decide) (Loader.width_pos M z) rfl rfl

theorem autonomous :
    Autonomous (row M z) (memory M z) (word M z).train :=
  installed M z (pins M z)

theorem any_tick :
    (∃ n, StopsIn (sourceStep M) n z) ↔
    ∃ t, run hostRule t (draw (anySites M z)) 0 0 = true :=
  unrestricted M z (pins M z)

theorem any_tick_dual :
    (∃ n, StopsIn (sourceStep M) n z) ↔
    ∃ t, run dualRule t (neg (draw (anySites M z))) 0 0 = false := by
  rw [any_tick]
  apply exists_congr
  intro t
  unfold run
  rw [exchange,Rule.iter_exch]
  simp [neg]

theorem first_time (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z)) :
    let g := draw (anySites M z)
    run hostRule (time M z n) g 0 0 = true ∧
    ∀ k, k < time M z n → run hostRule k g 0 0 = false :=
  at_time M z (pins M z) n stops

theorem first_time_dual (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z)) :
    let g := neg (draw (anySites M z))
    run dualRule (time M z n) g 0 0 = false ∧
    ∀ k, k < time M z n → run dualRule k g 0 0 = true := by
  obtain ⟨hit,dark⟩ := first_time M z n stops
  have eq (k : Nat) : run dualRule k (neg (draw (anySites M z))) =
      neg (run hostRule k (draw (anySites M z))) := by
    unfold run
    rw [exchange,Rule.iter_exch]
  constructor
  · rw [eq,neg,hit]; rfl
  · intro k lt
    rw [eq,neg,dark k lt]; rfl

/-- The first hit occurs ten ticks after nominal entry. Every earlier
tick, including the odd ticks of the live background, is dark. -/
theorem first_even :
    (∃ k, StopsIn (sourceStep M) k z) ↔
    ∃ t, run hostRule (2*t) (draw (anySites M z)) 0 0 = true ∧
      ∀ j, j < 2*t → run hostRule j (draw (anySites M z)) 0 0 = false := by
  constructor
  · intro h
    obtain ⟨n,stop⟩ := (universal_simulation M z 0).mp h
    refine ⟨time M z n / 2, ?_⟩
    rw [show 2*(time M z n / 2) = time M z n by dsimp only [time]; omega]
    exact first_time M z n stop
  · rintro ⟨t,hit,_⟩
    exact (any_tick M z).mpr ⟨2*t,hit⟩

/-- Sampling only even ticks works on the same list. -/
theorem even :
    (∃ k, StopsIn (sourceStep M) k z) ↔
    ∃ t, run hostRule (2*t) (draw (anySites M z)) 0 0 = true := by
  constructor
  · intro h
    obtain ⟨t,hit,_⟩ := (first_even M z).mp h
    exact ⟨t,hit⟩
  · rintro ⟨t,hit⟩
    exact (any_tick M z).mpr ⟨2*t,hit⟩

theorem even_dual :
    (∃ k, StopsIn (sourceStep M) k z) ↔
    ∃ t, run dualRule (2*t) (neg (draw (anySites M z))) 0 0 = false :=
  (even M z).trans (conjugate _).symm

end CA.SerialLine.Planar
