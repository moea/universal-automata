import GateRay

/-! Simultaneous incoming or outgoing free rays remain pairwise
independent at every distance and in both even rest phases. -/
namespace CA.Gate

set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option exponentiation.threshold 5000

def fork461Alt : Sites := [
  (-18,9),(-17,8),(-17,10),(-16,9),(-16,11),(-15,8),(-15,10),(-15,12),
  (-14,-13),(-14,-11),(-14,9),(-14,11),(-13,-14),(-13,-12),(-13,-10),(-12,-13),
  (-12,-11),(-11,-14),(-11,-12),(-10,-13),(-7,-6),(-6,-7),(-6,-5),(-5,-6),
  (-5,-4),(-4,-7),(-4,-5),(-4,1),(-3,-6),(-3,-4),(-3,-3),(-3,0),
  (-3,2),(-3,4),(-2,-4),(-2,-2),(-2,1),(-2,3),(-2,5),(-1,-5),
  (-1,-3),(-1,-1),(-1,0),(-1,2),(-1,4),(-1,6),(0,-6),(0,-4),
  (0,-2),(0,1),(0,3),(0,5),(0,7),(1,-7),(1,-5),(1,-3),
  (1,-1),(1,0),(1,2),(1,4),(1,6),(2,-6),(2,-4),(2,-2),
  (2,0),(2,1),(2,3),(2,5),(2,7),(3,-5),(3,-3),(3,-1),
  (3,2),(3,4),(3,6),(4,-4),(4,-2),(4,0),(4,1),(4,3),
  (4,5),(5,-3),(5,-1),(5,0),(5,2),(5,4),(6,-2),(6,0),
  (6,1),(6,3),(7,0),(7,2),(8,1)]

theorem fork461Phase :
    run 461 2 (draw forkRest461) = draw fork461Alt := by
  apply checked _ _ (0,0) _ _ (by decide)
  decide +kernel
#print axioms fork461Phase

theorem fork461In (phase : Bool) :
    Isolated (if phase then fork461Alt else forkRest461)
      ⟨.nw, wideInput true⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms fork461In

theorem fork461Out (phase : Bool) :
    Isolated (if phase then fork461Alt else forkRest461)
      ⟨.sw, wideSide true⟩ ⟨.se, wideStraight true⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms fork461Out

def adapter461Alt : Sites := [
  (-18,9),(-17,8),(-17,10),(-16,9),(-16,11),(-15,8),(-15,10),(-15,12),
  (-14,-13),(-14,-11),(-14,9),(-14,11),(-13,-14),(-13,-12),(-13,-10),(-12,-13),
  (-12,-11),(-11,-14),(-11,-12),(-10,-13),(-10,13),(-10,15),(-9,12),(-9,14),
  (-9,16),(-8,13),(-8,15),(-7,-6),(-6,-7),(-6,-5),(-5,-6),(-5,-4),
  (-4,-7),(-4,-5),(-4,1),(-3,-6),(-3,-4),(-3,-3),(-3,0),(-3,2),
  (-3,4),(-2,-4),(-2,-2),(-2,1),(-2,3),(-2,5),(-1,-5),(-1,-3),
  (-1,-1),(-1,0),(-1,2),(-1,4),(-1,6),(0,-6),(0,-4),(0,-2),
  (0,1),(0,3),(0,5),(0,7),(1,-7),(1,-5),(1,-3),(1,-1),
  (1,0),(1,2),(1,4),(1,6),(2,-6),(2,-4),(2,-2),(2,0),
  (2,1),(2,3),(2,5),(2,7),(3,-5),(3,-3),(3,-1),(3,2),
  (3,4),(3,6),(4,-4),(4,-2),(4,0),(4,1),(4,3),(4,5),
  (5,-3),(5,-1),(5,0),(5,2),(5,4),(6,-2),(6,0),(6,1),
  (6,3),(7,0),(7,2),(8,1)]

theorem adapter461Phase :
    run 461 2 (draw adapterRest461) = draw adapter461Alt := by
  apply checked _ _ (0,0) _ _ (by decide)
  decide +kernel
#print axioms adapter461Phase

theorem adapter461In (phase : Bool) :
    Isolated (if phase then adapter461Alt else adapterRest461)
      ⟨.nw, wideInput true⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms adapter461In

theorem adapter461Out (phase : Bool) :
    Isolated (if phase then adapter461Alt else adapterRest461)
      ⟨.sw, wideSide true⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms adapter461Out

def veto461Alt : Sites := [
  (-1,-1),(-1,1),(0,-2),(0,0),(0,2),(1,-1),(1,1)]

theorem veto461Phase :
    run 461 2 (draw vetoRest461) = draw veto461Alt := by
  apply checked _ _ (0,0) _ _ (by decide)
  decide +kernel
#print axioms veto461Phase

theorem veto461In (phase : Bool) :
    Isolated (if phase then veto461Alt else vetoRest461)
      ⟨.nw, packet (-13,-15) .swap true⟩ ⟨.sw, packet (-13,7) .ccw true⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms veto461In

theorem veto461Out (phase : Bool) :
    Isolated (if phase then veto461Alt else vetoRest461)
      ⟨.ne, packet (11,-17) .ccw true⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms veto461Out

def veto453Alt : Sites := [
  (-3,1),(-2,-2),(-2,0),(-2,2),(-1,-3),(-1,-1),(-1,1),(-1,3),
  (0,-4),(0,-2),(0,0),(0,2),(0,4),(1,-3),(1,-1),(1,1),
  (1,3),(2,-2),(2,0),(2,2),(3,-1),(3,1)]

theorem veto453Phase :
    run 453 2 (draw vetoRest453) = draw veto453Alt := by
  apply checked _ _ (-1,-8) _ _ (by decide)
  decide +kernel
#print axioms veto453Phase

theorem veto453In (phase : Bool) :
    Isolated (if phase then veto453Alt else vetoRest453)
      ⟨.nw, packet (-12,-12) .eye true⟩ ⟨.sw, packet (-10,6) .Y true⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms veto453In

theorem veto453Out (phase : Bool) :
    Isolated (if phase then veto453Alt else vetoRest453)
      ⟨.ne, packet (10,-16) .Y true⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms veto453Out

def fork453Alt : Sites := [
  (10,17),(10,19),(11,16),(11,18),(11,20),(12,17),(12,19),(12,21),
  (13,13),(13,15),(13,18),(13,20),(13,22),(14,2),(14,12),(14,14),
  (14,16),(14,19),(14,21),(14,23),(15,1),(15,3),(15,11),(15,13),
  (15,15),(15,17),(15,18),(15,20),(15,22),(16,0),(16,2),(16,10),
  (16,12),(16,14),(16,16),(16,19),(16,21),(17,-1),(17,1),(17,3),
  (17,9),(17,11),(17,13),(17,15),(17,17),(17,18),(17,20),(17,22),
  (18,-3),(18,0),(18,2),(18,10),(18,12),(18,14),(18,16),(18,18),
  (18,20),(18,21),(19,-4),(19,-2),(19,11),(19,13),(19,15),(19,17),
  (19,19),(19,21),(20,-5),(20,-3),(20,-1),(20,12),(20,14),(20,16),
  (20,18),(20,20),(21,-6),(21,-4),(21,-2),(21,0),(21,13),(21,15),
  (21,17),(21,19),(21,21),(22,-7),(22,-5),(22,-3),(22,-1),(22,4),
  (22,6),(22,14),(22,16),(22,18),(22,20),(23,-8),(23,-6),(23,-4),
  (23,-2),(23,3),(23,5),(23,7),(23,15),(23,17),(23,19),(24,-7),
  (24,-5),(24,-3),(24,4),(24,6),(24,16),(24,18),(25,-6),(25,-4),
  (25,3),(25,5),(26,-5),(26,4)]

theorem fork453Phase :
    run 453 2 (draw forkRest453) = draw fork453Alt := by
  apply checked _ _ (20,20) _ _ (by decide)
  decide +kernel
#print axioms fork453Phase

theorem fork453In (phase : Bool) :
    Isolated (if phase then fork453Alt else forkRest453)
      ⟨.nw, packet (0,0) .eye true⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms fork453In

theorem fork453Out (phase : Bool) :
    Isolated (if phase then fork453Alt else forkRest453)
      ⟨.sw, packet (-5,27) .X true⟩ ⟨.se, packet (45,31) .eye true⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms fork453Out

def h453Alt : Sites := [
  (1,2),(1,4),(2,1),(2,3),(2,5),(3,2),(3,4),(4,1),
  (4,3),(5,2)]

theorem h453Phase :
    run 453 2 (draw turnRest) = draw h453Alt := by
  apply checked _ _ (-10,-11) _ _ (by decide)
  decide +kernel
#print axioms h453Phase

theorem h453In (phase : Bool) :
    Isolated (if phase then h453Alt else turnRest)
      ⟨.nw, packet (-10,-11) .eye true⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms h453In

theorem h453Out (phase : Bool) :
    Isolated (if phase then h453Alt else turnRest)
      ⟨.ne, packet (10,-9) .Y true⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms h453Out

def u453Alt : Sites := [
  (0,5),(1,2),(1,4),(1,6),(2,1),(2,3),(2,5),(3,2),
  (3,4),(3,6),(4,1),(4,3),(4,5),(5,2)]

theorem u453Phase :
    run 453 2 (draw liftRest) = draw u453Alt := by
  apply checked _ _ (-13,-8) _ _ (by decide)
  decide +kernel
#print axioms u453Phase

theorem u453In (phase : Bool) :
    Isolated (if phase then u453Alt else liftRest)
      ⟨.nw, packet (-13,-8) .eye true⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms u453In

theorem u453Out (phase : Bool) :
    Isolated (if phase then u453Alt else liftRest)
      ⟨.sw, pose (-11,12) .cw J⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms u453Out

def d453Alt : Sites := [
  (1,2),(1,4),(2,1),(2,3),(2,5),(3,2),(3,4),(4,1),
  (4,3),(5,2)]

theorem d453Phase :
    run 453 2 (draw turnRest) = draw d453Alt := by
  apply checked _ _ (-14,-15) _ _ (by decide)
  decide +kernel
#print axioms d453Phase

theorem d453In (phase : Bool) :
    Isolated (if phase then d453Alt else turnRest)
      ⟨.nw, pose (-14,-15) .eye J⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms d453In

theorem d453Out (phase : Bool) :
    Isolated (if phase then d453Alt else turnRest)
      ⟨.ne, packet (8,-7) .Y true⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms d453Out

def h461Alt : Sites := [
  (1,2),(1,4),(2,1),(2,3),(2,5),(3,2),(3,4),(4,1),
  (4,3),(5,2)]

theorem h461Phase :
    run 461 2 (draw turnRest) = draw h461Alt := by
  apply checked _ _ (-10,-11) _ _ (by decide)
  decide +kernel
#print axioms h461Phase

theorem h461In (phase : Bool) :
    Isolated (if phase then h461Alt else turnRest)
      ⟨.nw, packet (-10,-11) .eye true⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms h461In

theorem h461Out (phase : Bool) :
    Isolated (if phase then h461Alt else turnRest)
      ⟨.ne, packet (10,-9) .Y true⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms h461Out

def u461Alt : Sites := [
  (0,5),(1,2),(1,4),(1,6),(2,1),(2,3),(2,5),(3,2),
  (3,4),(3,6),(4,1),(4,3),(4,5),(5,2)]

theorem u461Phase :
    run 461 2 (draw liftRest) = draw u461Alt := by
  apply checked _ _ (-13,-8) _ _ (by decide)
  decide +kernel
#print axioms u461Phase

theorem u461In (phase : Bool) :
    Isolated (if phase then u461Alt else liftRest)
      ⟨.nw, packet (-13,-8) .eye true⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms u461In

theorem u461Out (phase : Bool) :
    Isolated (if phase then u461Alt else liftRest)
      ⟨.sw, pose (-11,12) .cw J⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms u461Out

def d461Alt : Sites := [
  (1,2),(1,4),(2,1),(2,3),(2,5),(3,2),(3,4),(4,1),
  (4,3),(5,2)]

theorem d461Phase :
    run 461 2 (draw turnRest) = draw d461Alt := by
  apply checked _ _ (-14,-15) _ _ (by decide)
  decide +kernel
#print axioms d461Phase

theorem d461In (phase : Bool) :
    Isolated (if phase then d461Alt else turnRest)
      ⟨.nw, pose (-14,-15) .eye J⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms d461In

theorem d461Out (phase : Bool) :
    Isolated (if phase then d461Alt else turnRest)
      ⟨.ne, packet (8,-7) .Y true⟩ ⟨.se, []⟩ := by
  apply safe_rays
  cases phase <;> decide +kernel
#print axioms d461Out

end CA.Gate
