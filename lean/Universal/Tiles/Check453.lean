import Universal.Tiles.T453

/-! Simulation of U in rule 453. Check all 128 local trajectories in
the kernel. Splitting the goals by initial picture bounds the peak size
of the packed reductions. -/

namespace CA.R453
open BlinkTiles

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem read_pass : ∀ i j h v, scans tiles .pass i j h v = true := by decide +kernel
theorem read_gate : ∀ i j h v, scans tiles .gate i j h v = true := by decide +kernel

theorem run_gate_false_false : ∀ h v a b, test .gate false false h v a b = true := by
  intro h v
  cases h <;> cases v <;> decide +kernel

theorem run_gate_false_true : ∀ h v a b, test .gate false true h v a b = true := by
  intro h v
  cases h <;> cases v <;> decide +kernel

theorem run_gate_true_false : ∀ h v a b, test .gate true false h v a b = true := by
  intro h v
  cases h <;> cases v <;> decide +kernel

theorem run_gate_true_true : ∀ h v a b, test .gate true true h v a b = true := by
  intro h v
  cases h <;> cases v <;> decide +kernel

theorem run_gate : ∀ i j h v a b, test .gate i j h v a b = true := by
  intro i j
  cases i <;> cases j
  · exact run_gate_false_false
  · exact run_gate_false_true
  · exact run_gate_true_false
  · exact run_gate_true_true

theorem run_pass_false_false : ∀ h v a b, test .pass false false h v a b = true := by
  intro h v
  cases h <;> cases v <;> decide +kernel

theorem run_pass_false_true : ∀ h v a b, test .pass false true h v a b = true := by
  intro h v
  cases h <;> cases v <;> decide +kernel

theorem run_pass_true_false : ∀ h v a b, test .pass true false h v a b = true := by
  intro h v
  cases h <;> cases v <;> decide +kernel

theorem run_pass_true_true : ∀ h v a b, test .pass true true h v a b = true := by
  intro h v
  cases h <;> cases v <;> decide +kernel

theorem run_pass : ∀ i j h v a b, test .pass i j h v a b = true := by
  intro i j
  cases i <;> cases j
  · exact run_pass_false_false
  · exact run_pass_false_true
  · exact run_pass_true_false
  · exact run_pass_true_true

/-- The exact grouping factor is two on each axis. -/
theorem runs : Runs (Rule.ofNat 453).ca.step (Street Planar.out).step (2*tiles.W) tiles.G :=
  runs_U tiles film _ (by decide) (by decide)
    (fun | .pass => run_pass | .gate => run_gate)
    (distinguishes tiles (fun | .pass => read_pass | .gate => read_gate))

#print axioms runs
end CA.R453
