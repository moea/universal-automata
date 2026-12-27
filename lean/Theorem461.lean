import Universal.Tiles.T461
import TheoremA

/-! The blinking case of Theorem A. Check all 128 local trajectories in
the kernel. Splitting the goals by initial picture bounds the peak size
of the packed reductions. -/

namespace CA.R461
open BlinkTiles

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem read_pass : ∀ i j h v, scans tiles .pass i j h v = true := by decide +kernel
theorem read_gate : ∀ i j h v, scans tiles .gate i j h v = true := by decide +kernel

theorem run_pass : ∀ i j h v a b, test .pass i j h v a b = true := by
  intro i j h v
  cases i <;> cases j <;> cases h <;> cases v <;> decide +kernel
theorem run_gate : ∀ i j h v a b, test .gate i j h v a b = true := by
  intro i j h v
  cases i <;> cases j <;> cases h <;> cases v <;> decide +kernel

/-- The exact grouping factor is two on each axis. -/
theorem runs : Runs (Rule.ofNat 461).ca.step (Street Planar.out).step (2*tiles.W) tiles.G :=
  runs_U tiles film _ (by decide) (by decide)
    (fun | .pass => run_pass | .gate => run_gate)
    (distinguishes tiles (fun | .pass => read_pass | .gate => read_gate))

theorem universal461 : IntrinsicallyUniversal (Rule.ofNat 461).ca :=
  planar_universal.of_simulates runs.sim

theorem exchange : (Rule.ofNat 461).exch = Rule.ofNat 1227 := by
  have eq : ∀ f g : Fin 6 → Bool, (∀ i, f i = g i) → f = g :=
    fun _ _ h => funext h
  unfold Rule.exch Rule.ofNat
  congr 1 <;> apply eq <;> decide

theorem universal1227 : IntrinsicallyUniversal (Rule.ofNat 1227).ca :=
  exchange ▸ universal461.exch

#print axioms universal461
#print axioms universal1227
end CA.R461

namespace CA

/-- Theorem A including the blinking class. -/
def allIntrinsic : List Nat := 461 :: rulesA

theorem theorem_A_all : ∀ r ∈ allIntrinsic, IntrinsicallyUniversal (Rule.ofNat r).ca ∧
    IntrinsicallyUniversal (Rule.ofNat r).exch.ca := by
  intro r hr
  rcases List.mem_cons.mp hr with h | h
  · subst r
    exact ⟨R461.universal461, R461.universal461.exch⟩
  · exact theorem_A r h

#print axioms theorem_A_all

end CA
