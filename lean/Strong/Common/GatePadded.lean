import GateBounds

/-! Absorb the close approaches to the compact 461 splitter into its
checked gate. Each extended arm accounts for 14 diagonal flight steps. -/
namespace CA.Gate
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option exponentiation.threshold 5000

def wideInput (b : Bool) := packet (-24,-17) .eye b
def wideSide (b : Bool) := packet (-27,6) .X b
def wideStraight (b : Bool) := packet (4,25) .swap b

theorem wideFork (b : Bool) :
    run 461 96 (draw (forkRest461 ++ wideInput b)) =
      draw (forkRest461 ++ wideSide b ++ wideStraight b) := by
  apply checked _ _ (0,0) _ _ (by decide)
  cases b <;> decide +kernel

theorem wideAdapter (b : Bool) :
    run 461 96 (draw (adapterRest461 ++ wideInput b)) =
      draw (adapterRest461 ++ wideSide b) := by
  apply checked _ _ (0,0) _ _ (by decide)
  cases b <;> decide +kernel

theorem wideForkLocal (b : Bool) :
    Localized 461 96 (0,0) (forkRest461 ++ wideInput b) := by
  apply limit _ _ _ _ (by decide)
  cases b <;> decide +kernel

theorem wideAdapterLocal (b : Bool) :
    Localized 461 96 (0,0) (adapterRest461 ++ wideInput b) := by
  apply limit _ _ _ _ (by decide)
  cases b <;> decide +kernel

#print axioms wideFork
#print axioms wideAdapter
#print axioms wideForkLocal
#print axioms wideAdapterLocal
end CA.Gate
