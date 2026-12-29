import AnyTick

/-! Elapsed physical time from the finite list, counted in terms of the
compiled interpreter's successful steps. Source-machine time can differ. -/
namespace CA.AnyTick
open Rule54Lean Tag SourceMachine U15Universal
open Gate Gate.Node Gate.Node.System
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

/-- n is the number of transitions of the compiled 15-state machine. -/
def tick (n : Nat) :=
  let m := Stream15.Hardware.delay (Stream15.input M z).row.length
  2*(2^176 * (2 * 2^(m+n)) + 33096 * 2^160 + 16) + 10

theorem first_time (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z)) :
    let g := draw (sites M z)
    run hostRule (tick M z n) g 0 0 = true ∧
    ∀ k, k < tick M z n → run hostRule k g 0 0 = false := by
  let p := program M z
  have stop : StopsIn Stream15.advance n p.x :=
    (Stream15.exact_time n _ _ (Stream15.enough (compile M 0 z))).mpr stops
  have pulse (q : Nat) :
      (station p.run).a q = true ↔ ∃ j, StopsIn Stream15.advance j p.x ∧ q = p.checkAt j :=
    p.fires_at (Stream15.Hardware.delay_ok _) rfl q
  have first : before (station p.run) (atSlot (station p.run) (p.checkAt n)) := by
    intro q on
    obtain ⟨j,h,rfl⟩ := (pulse q).mp on
    rw [stop_unique h stop]
    exact Nat.le_refl _
  have result := first_hit p.run p.traffic p.train (physical M z) (p.checkAt n)
    ((pulse _).mpr ⟨n,stop,rfl⟩) first
  intro g
  have at_origin (k : Nat) :
      run hostRule k g 0 0 = run hostRule k (start p.run p.traffic p.train) aim.1 aim.2 := by
    rw [show g=draw (sites M z) from rfl,new_encoder,run_shift,shift]
    simp only [Int.sub_neg,Int.zero_add]
    rfl
  refine ⟨(at_origin _).trans result.1, ?_⟩
  intro k lt
  exact (at_origin k).trans (result.2 k lt)

theorem first_time_dual (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z)) :
    let g := neg (draw (sites M z))
    run dualRule (tick M z n) g 0 0 = false ∧
    ∀ k, k < tick M z n → run dualRule k g 0 0 = true := by
  obtain ⟨hit,dark⟩ := first_time M z n stops
  have eq (k : Nat) : run dualRule k (neg (draw (sites M z))) =
      neg (run hostRule k (draw (sites M z))) := by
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
    ∃ t, run hostRule (2*t) (draw (sites M z)) 0 0 = true ∧
      ∀ j, j < 2*t → run hostRule j (draw (sites M z)) 0 0 = false := by
  constructor
  · intro h
    obtain ⟨n,stop⟩ := (universal_simulation M z 0).mp h
    refine ⟨tick M z n / 2, ?_⟩
    rw [show 2*(tick M z n / 2) = tick M z n by dsimp only [tick]; omega]
    exact first_time M z n stop
  · rintro ⟨t,hit,_⟩
    exact (rule M z).mpr ⟨2*t,hit⟩

/-- Sampling only even ticks works on the same list. -/
theorem common_even :
    (∃ k, StopsIn (sourceStep M) k z) ↔
    ∃ t, run hostRule (2*t) (draw (sites M z)) 0 0 = true := by
  constructor
  · intro h
    obtain ⟨t,hit,_⟩ := (first_even M z).mp h
    exact ⟨t,hit⟩
  · rintro ⟨t,hit⟩
    exact (rule M z).mpr ⟨2*t,hit⟩

theorem common_even_dual :
    (∃ k, StopsIn (sourceStep M) k z) ↔
    ∃ t, run dualRule (2*t) (neg (draw (sites M z))) 0 0 = false :=
  (common_even M z).trans (conjugate _).symm

#print axioms first_time
#print axioms first_time_dual
end CA.AnyTick
