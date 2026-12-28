import GateBounds
/-! Every one of these devices stays inside its stated physical
Manhattan ball at every intervening tick, including the odd phases. -/
namespace CA.Gate
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option exponentiation.threshold 5000

theorem veto453_local (a b : Bool) :
    Localized 453 48 (-1,-8) (vetoRest453 ++ packet (-12,-12) .eye a ++ packet (-10,6) .Y b) := by
  apply limit _ _ _ _ (by decide)
  cases a <;> cases b <;> decide +kernel
#print axioms veto453_local

theorem fork453_local (b : Bool) :
    Localized 453 96 (20,20) (forkRest453 ++ packet (0,0) .eye b) := by
  apply limit _ _ _ _ (by decide)
  cases b <;> decide +kernel
#print axioms fork453_local

theorem veto461_local (a b : Bool) :
    Localized 461 48 (0,0) (vetoRest461 ++ packet (-13,-15) .swap a ++ packet (-13,7) .ccw b) := by
  apply limit _ _ _ _ (by decide)
  cases a <;> cases b <;> decide +kernel
#print axioms veto461_local

theorem fork461_local (b : Bool) :
    Localized 461 40 (0,0) (forkRest461 ++ packet (-10,-3) .eye b) := by
  apply limit _ _ _ _ (by decide)
  cases b <;> decide +kernel
#print axioms fork461_local

theorem adapter461_local (b : Bool) :
    Localized 461 40 (0,0) (adapterRest461 ++ packet (-10,-3) .eye b) := by
  apply limit _ _ _ _ (by decide)
  cases b <;> decide +kernel
#print axioms adapter461_local

theorem bendH_local (r : Nat) (hr : r ∈ [453,461]) (b : Bool) :
    Localized r 44 (-10,-11) (turnRest ++ packet (-10,-11) .eye b) := by
  apply limit _ _ _ _ hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> cases b <;> decide +kernel
#print axioms bendH_local

theorem bendU_local (r : Nat) (hr : r ∈ [453,461]) (b : Bool) :
    Localized r 48 (-13,-8) (liftRest ++ packet (-13,-8) .eye b) := by
  apply limit _ _ _ _ hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> cases b <;> decide +kernel
#print axioms bendU_local

theorem bendD_local (r : Nat) (hr : r ∈ [453,461]) (b : Bool) :
    Localized r 48 (-14,-15) (turnRest ++ onBit b (pose (-14,-15) .eye J)) := by
  apply limit _ _ _ _ hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> cases b <;> decide +kernel
#print axioms bendD_local

end CA.Gate
