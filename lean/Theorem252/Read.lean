import Theorem252.Data
namespace CA.R252Tiles
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 5000000

/-- Three fixed sites per orientation recover the old bits and the tile kind. -/
theorem reads : ∀ k i j h v, BlinkTiles.scans tiles k i j h v = true := by
  intro k
  cases k <;> decide +kernel

theorem exchange : (Rule.ofNat 252).exch = Rule.ofNat 3087 := by
  have eq : ∀ f g : Fin 6 → Bool, (∀ i, f i = g i) → f = g :=
    fun _ _ h => funext h
  unfold Rule.exch Rule.ofNat
  congr 1 <;> apply eq <;> decide

#print axioms reads
#print axioms planar_universal
end CA.R252Tiles
