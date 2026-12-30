import Universal.Crossing
import Theorem252.Read
import Theorem252.RunPass11

/-! End-to-end square, shift-free intrinsic universality of the planar
von Neumann rule 252 and its state exchange, using the street automaton. -/
namespace CA.R252Tiles

/-- Arbitrary type, orientation, old bits and incoming bits. -/
theorem runs_local : ∀ k i j h v a b,
    BlinkTiles.run tiles film (Rule.ofNat 252) k i j h v a b = true := by
  intro k i j h v a b
  cases k <;> cases i <;> cases j <;> cases a <;> cases b
  · exact run_pass0000 h v
  · exact run_pass0001 h v
  · exact run_pass0010 h v
  · exact run_pass0011 h v
  · exact run_pass0100 h v
  · exact run_pass0101 h v
  · exact run_pass0110 h v
  · exact run_pass0111 h v
  · exact run_pass1000 h v
  · exact run_pass1001 h v
  · exact run_pass1010 h v
  · exact run_pass1011 h v
  · exact run_pass1100 h v
  · exact run_pass1101 h v
  · exact run_pass1110 h v
  · exact run_pass1111 h v
  · exact run_gate0000 h v
  · exact run_gate0001 h v
  · exact run_gate0010 h v
  · exact run_gate0011 h v
  · exact run_gate0100 h v
  · exact run_gate0101 h v
  · exact run_gate0110 h v
  · exact run_gate0111 h v
  · exact run_gate1000 h v
  · exact run_gate1001 h v
  · exact run_gate1010 h v
  · exact run_gate1011 h v
  · exact run_gate1100 h v
  · exact run_gate1101 h v
  · exact run_gate1110 h v
  · exact run_gate1111 h v

/-- One cell of U consists of four 640-by-640 oriented tiles. -/
theorem runs : Runs (Rule.ofNat 252).ca.step (Street Planar.out).step 1280 1860 :=
  BlinkTiles.runs_U tiles film _ (by decide) (by decide) runs_local
    (BlinkTiles.distinguishes tiles reads)

/-- Explicit cost when the target is a binary automaton on the cross,
    via the general two-wave compiler for U. -/
theorem binary_cross (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2) :
    Runs (Rule.ofNat 252).ca.step (VN f).step 832000 7812000 :=
  runs.trans (planar_binary_exact f)

theorem universal252 : IntrinsicallyUniversal (Rule.ofNat 252).ca :=
  planar_street_universal.of_simulates runs.sim

theorem universal3087 : IntrinsicallyUniversal (Rule.ofNat 3087).ca :=
  exchange ▸ universal252.exch

#print axioms runs
#print axioms binary_cross
#print axioms universal252
#print axioms universal3087
end CA.R252Tiles
