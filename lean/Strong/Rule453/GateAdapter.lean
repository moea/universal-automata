import GateArms

/-! The compact 453 delay corrector combines a fork with a half-turned
veto. Their overlap is checked by direct whole-plane evolution. -/
namespace CA.Gate
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option exponentiation.threshold 5000

def adapterRest453 : Sites := forkRest453 ++ pose (5,13) .half vetoRest453
def adapter453Alt : Sites := fork453Alt ++ pose (5,13) .half veto453Alt

theorem adapter453Phase :
    run 453 2 (draw adapterRest453) = draw adapter453Alt := by
  apply checked _ _ (20,20) _ _ (by decide)
  decide +kernel

theorem adapterIdle453 :
    run 453 4 (draw adapterRest453) = draw adapterRest453 := by
  apply checked _ _ (20,20) _ _ (by decide)
  decide +kernel

theorem wideAdapter453 (b : Bool) :
    run 453 96 (draw (adapterRest453 ++ packet (0,0) .eye b)) =
      draw (adapterRest453 ++ packet (45,31) .eye b) := by
  apply checked _ _ (20,20) _ _ (by decide)
  cases b <;> decide +kernel

theorem wideAdapter453Local (b : Bool) :
    Localized 453 96 (20,20) (adapterRest453 ++ packet (0,0) .eye b) := by
  apply limit _ _ _ _ (by decide)
  cases b <;> decide +kernel

#print axioms adapter453Phase
#print axioms adapterIdle453
#print axioms wideAdapter453
#print axioms wideAdapter453Local
end CA.Gate
