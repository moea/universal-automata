/-
Theorem A: thirteen rules with two states and four neighbours are intrinsically universal (Definition 1).
Each rule simulates the street automaton U (Universal/Tiles), U simulates the street automaton with crossings (Universal/Crossing), and that one simulates every cellular automaton of the plane (Universal/Macro, Plane, Radius).
-/
import Theorem252
import Theorem453
import Theorem461
import Universal.Catalogue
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

/-- Each wire simulation supplies its own rule number. The projection to
`rulesA` also checks that the catalogue contains precisely these witnesses. -/
private def wireSimulations : List {r : Nat // Simulates (Rule.ofNat r).ca (Street Planar.out)} := [
  ⟨_, T3312.simulates_U⟩,
  ⟨_, T3320.simulates_U⟩,
  ⟨_, T3728.simulates_U⟩,
  ⟨_, T3736.simulates_U⟩,
  ⟨_, T3760.simulates_U⟩,
  ⟨_, T3768.simulates_U⟩,
  ⟨_, T3792.simulates_U⟩,
  ⟨_, T3800.simulates_U⟩,
  ⟨_, T3824.simulates_U⟩,
  ⟨_, T3832.simulates_U⟩]

/-- **Theorem A**, for the ten stationary constructions and their exchanges of live and dead. -/
theorem theorem_A : ∀ r ∈ rulesA, IntrinsicallyUniversal (Rule.ofNat r).ca ∧
    IntrinsicallyUniversal (Rule.ofNat r).exch.ca := by
  intro r hr
  have index : wireSimulations.map Subtype.val = rulesA := rfl
  rw [← index, List.mem_map] at hr
  obtain ⟨w, _, rfl⟩ := hr
  have h := planar_universal.of_simulates w.property
  exact ⟨h, h.exch⟩

/-- Three particle constructions followed by the ten wire constructions. -/
def allIntrinsic : List Nat := 252 :: 453 :: 461 :: rulesA

/-- Extend the wire check `exchange_numbers` to the full list. Each class
contributes two distinct rule numbers, with no overlap between classes. -/
theorem table_A :
    let exchanged := allIntrinsic.map (fun n => (Rule.ofNat n).exch.number)
    let numbered := allIntrinsic ++ exchanged
    exchanged = [3087, 1739, 1227, 3852, 3340, 3940, 3428, 3876, 3364, 3908, 3396, 3844, 3332] ∧
    allIntrinsic.length = 13 ∧ numbered.length = 26 ∧ numbered.Nodup := by decide

theorem theorem_A_all : ∀ r ∈ allIntrinsic, IntrinsicallyUniversal (Rule.ofNat r).ca ∧
    IntrinsicallyUniversal (Rule.ofNat r).exch.ca := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨R252Tiles.universal252, R252Tiles.universal252.exch⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨R453.universal453, R453.universal453.exch⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨R461.universal461, R461.universal461.exch⟩
  exact theorem_A r hr

/-- Section 7, including the grouping factor of two in Banks' rule. -/
theorem banks_binary_exact (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2) :
    Runs (Rule.ofNat 3824).ca.step (VN f).step 175812 716184 :=
  T3824.runs_U.trans (planar_binary_exact f)

#print axioms banks_binary_exact
#print axioms theorem_A
#print axioms table_A
#print axioms theorem_A_all
end CA
