import Universal.Tiles.Check453
import Universal.Crossing

namespace CA.R453

theorem universal453 : IntrinsicallyUniversal (Rule.ofNat 453).ca :=
  planar_street_universal.of_simulates runs.sim

theorem exchange : (Rule.ofNat 453).exch = Rule.ofNat 1739 := by
  have eq : ∀ f g : Fin 6 → Bool, (∀ i, f i = g i) → f = g :=
    fun _ _ h => funext h
  unfold Rule.exch Rule.ofNat
  congr 1 <;> apply eq <;> decide

theorem universal1739 : IntrinsicallyUniversal (Rule.ofNat 1739).ca :=
  exchange ▸ universal453.exch

#print axioms universal453
#print axioms universal1739
end CA.R453
