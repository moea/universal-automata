/-
Theorem A: ten rules with two states and four neighbours are intrinsically universal (Definition 1).
Each rule simulates the street automaton U (Universal/Tiles), U simulates the street automaton with crossings (Universal/Crossing), and that one simulates every cellular automaton of the plane (Universal/Macro, Plane, Radius).
-/
import Universal.Crossing
import Universal.Rules
import Universal.Tiles.T3312
import Universal.Tiles.T3320
import Universal.Tiles.T3728
import Universal.Tiles.T3736
import Universal.Tiles.T3760
import Universal.Tiles.T3768
import Universal.Tiles.T3792
import Universal.Tiles.T3800
import Universal.Tiles.T3824
import Universal.Tiles.T3832
namespace CA

def rulesA : List Nat := [3312, 3320, 3728, 3736, 3760, 3768, 3792, 3800, 3824, 3832]

/-- **Theorem A**, for the ten rules and their exchanges of live and dead. -/
theorem theorem_A : ∀ r ∈ rulesA, IntrinsicallyUniversal (Rule.ofNat r).ca ∧ IntrinsicallyUniversal (Rule.ofNat r).exch.ca := by
  suffices h : ∀ r ∈ rulesA, IntrinsicallyUniversal (Rule.ofNat r).ca from fun r hr => ⟨h r hr, (h r hr).exch⟩
  intro r hr
  simp only [rulesA, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact planar_universal.of_simulates T3312.simulates_U
  · exact planar_universal.of_simulates T3320.simulates_U
  · exact planar_universal.of_simulates T3728.simulates_U
  · exact planar_universal.of_simulates T3736.simulates_U
  · exact planar_universal.of_simulates T3760.simulates_U
  · exact planar_universal.of_simulates T3768.simulates_U
  · exact planar_universal.of_simulates T3792.simulates_U
  · exact planar_universal.of_simulates T3800.simulates_U
  · exact planar_universal.of_simulates T3824.simulates_U
  · exact planar_universal.of_simulates T3832.simulates_U

#print axioms theorem_A
end CA
