import HitTimes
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

theorem pins : PinsOK M z := by
  intro q
  obtain ⟨start,load,reply,probe,halt,write⟩ :=
    Logic.outputs hostRule (delay M z) (Stream15.input M z) (large _) (enabled M z)
      (by decide) (Loader.width_pos M z) rfl rfl q
  exact ⟨start,load,reply,probe,halt,write⟩

theorem autonomous :
    Autonomous (row M z) (memory M z) (word M z).train :=
  installed M z (pins M z)

theorem any_tick :
    (∃ n, StopsIn (sourceStep M) n z) ↔
    ∃ t, run hostRule t (draw (anySites M z)) 0 0 = true :=
  unrestricted M z (pins M z)

theorem any_tick_dual :
    (∃ n, StopsIn (sourceStep M) n z) ↔
    ∃ t, run dualRule t (neg (draw (anySites M z))) 0 0 = false :=
  HitTimes.any_dual exchange (any_tick M z)

theorem first_time (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z)) :
    let g := draw (anySites M z)
    run hostRule (time M z n) g 0 0 = true ∧
    ∀ k, k < time M z n → run hostRule k g 0 0 = false :=
  at_time M z (pins M z) n stops

theorem first_time_dual (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z)) :
    let g := neg (draw (anySites M z))
    run dualRule (time M z n) g 0 0 = false ∧
    ∀ k, k < time M z n → run dualRule k g 0 0 = true :=
  HitTimes.first_dual exchange (first_time M z n stops)

/-- The first hit occurs ten ticks after nominal entry. Every earlier
tick, including the odd ticks of the live background, is dark. -/
theorem first_even :
    (∃ k, StopsIn (sourceStep M) k z) ↔
    ∃ t, run hostRule (2*t) (draw (anySites M z)) 0 0 = true ∧
      ∀ j, j < 2*t → run hostRule j (draw (anySites M z)) 0 0 = false :=
  HitTimes.first_even (time M z) (universal_simulation M z 0) (first_time M z)
    (by intro n; dsimp only [time]; omega) (any_tick M z)

/-- Sampling only even ticks works on the same list. -/
theorem even :
    (∃ k, StopsIn (sourceStep M) k z) ↔
    ∃ t, run hostRule (2*t) (draw (anySites M z)) 0 0 = true :=
  HitTimes.even (first_even M z) (any_tick M z)

theorem even_dual :
    (∃ k, StopsIn (sourceStep M) k z) ↔
    ∃ t, run dualRule (2*t) (neg (draw (anySites M z))) 0 0 = false :=
  (even M z).trans (conjugate _).symm

end CA.SerialLine.Planar
