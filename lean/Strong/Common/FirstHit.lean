import AnyTick

/-! Elapsed physical time from the finite list, counted in terms of the
compiled interpreter's successful steps. Source-machine time can differ. -/
namespace CA.AnyTick
open Rule54Lean Tag SourceMachine U15Universal
open Gate Gate.Node Gate.Node.System
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

private theorem unique {X : Type} {f : X → Option X} {x : X} {i j : Nat}
    (a : StopsIn f i x) (b : StopsIn f j x) : i=j := by
  induction a generalizing j with
  | stop h =>
    cases b with
    | stop => rfl
    | more e _ => simp [h] at e
  | more h _ ih =>
    cases b with
    | stop e => simp [h] at e
    | more e rest =>
      rw [h] at e
      cases e
      exact congrArg Nat.succ (ih rest)

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

/-- n is the number of transitions of the compiled 15-state machine. -/
def tick (n : Nat) :=
  let m := Stream15.Hardware.delay (Stream15.input M z).row.length
  2*(2^176 * (2 * 2^(m+n)) + 33096 * 2^160 + 16) + 9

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
    rw [unique h stop]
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

#print axioms first_time
#print axioms first_time_dual
end CA.AnyTick
