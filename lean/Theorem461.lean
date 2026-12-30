import Universal.Tiles.Check461
import Universal.Crossing

namespace CA.R461

theorem universal461 : IntrinsicallyUniversal (Rule.ofNat 461).ca :=
  planar_street_universal.of_simulates runs.sim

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
