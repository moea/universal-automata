import GateScene

/-! Physical input and output identities on the complete plane.
Coordinates increase east and south. Durations are physical ticks.
Each theorem quantifies over all possible input bits. -/
namespace CA.Gate

inductive Frame where
  | eye | swap | ccw | cw | X | Y | half | anti
  deriving DecidableEq

def Frame.act (m : Frame) (x y : Int) : Point :=
  match m with
  | .eye  => (x,y)
  | .swap => (y,x)
  | .ccw  => (y,-x)
  | .cw   => (-y,x)
  | .X    => (-x,y)
  | .Y    => (x,-y)
  | .half => (-x,-y)
  | .anti => (-y,-x)

def pose (p : Point) (m : Frame) (s : Sites) : Sites :=
  s.map fun a => let b := m.act a.1 a.2
                 (p.1+b.1,p.2+b.2)

def onBit (b : Bool) (s : Sites) : Sites := if b then s else []

set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option exponentiation.threshold 5000

def H : Sites := [
  (0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4)]

def J : Sites := [
  (0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),
  (4,5),(5,4),(5,6)]

def vetoRest461 : Sites := [
  (-2,0),(-1,-1),(-1,1),(0,0),(1,-1),(1,1),(2,0)]

def forkRest461 : Sites := [
  (-17,8),(-17,10),(-16,7),(-16,9),(-16,11),(-15,-12),(-15,8),(-15,10),
  (-14,-13),(-14,-11),(-14,9),(-14,11),(-13,-14),(-13,-12),(-13,10),(-12,-15),
  (-12,-13),(-12,-11),(-11,-14),(-11,-12),(-6,-7),(-6,-5),(-5,-8),(-5,-6),
  (-5,-4),(-4,-7),(-4,-5),(-4,-3),(-4,3),(-3,-6),(-3,-4),(-3,0),
  (-3,2),(-3,4),(-2,-5),(-2,-4),(-2,-2),(-2,-1),(-2,1),(-2,3),
  (-2,5),(-1,-5),(-1,-3),(-1,-1),(-1,0),(-1,2),(-1,4),(-1,6),
  (0,-6),(0,-4),(0,-2),(0,1),(0,3),(0,5),(0,7),(1,-5),
  (1,-3),(1,-1),(1,0),(1,2),(1,4),(1,6),(1,8),(2,-6),
  (2,-4),(2,-2),(2,0),(2,1),(2,3),(2,5),(2,7),(3,-5),
  (3,-3),(3,-1),(3,2),(3,4),(3,6),(4,-4),(4,-2),(4,0),
  (4,1),(4,3),(4,5),(5,-3),(5,-1),(5,0),(5,2),(5,4),
  (6,-2),(6,-1),(6,0),(6,1),(6,3),(7,-1),(7,0),(7,2)]

def adapterRest461 : Sites := [
  (-17,8),(-17,10),(-16,7),(-16,9),(-16,11),(-15,-12),(-15,8),(-15,10),
  (-14,-13),(-14,-11),(-14,9),(-14,11),(-13,-14),(-13,-12),(-13,10),(-12,-15),
  (-12,-13),(-12,-11),(-11,-14),(-11,-12),(-11,14),(-10,13),(-10,15),(-9,14),
  (-8,13),(-8,15),(-7,14),(-6,-7),(-6,-5),(-5,-8),(-5,-6),(-5,-4),
  (-4,-7),(-4,-5),(-4,-3),(-4,3),(-3,-6),(-3,-4),(-3,0),(-3,2),
  (-3,4),(-2,-5),(-2,-4),(-2,-2),(-2,-1),(-2,1),(-2,3),(-2,5),
  (-1,-5),(-1,-3),(-1,-1),(-1,0),(-1,2),(-1,4),(-1,6),(0,-6),
  (0,-4),(0,-2),(0,1),(0,3),(0,5),(0,7),(1,-5),(1,-3),
  (1,-1),(1,0),(1,2),(1,4),(1,6),(1,8),(2,-6),(2,-4),
  (2,-2),(2,0),(2,1),(2,3),(2,5),(2,7),(3,-5),(3,-3),
  (3,-1),(3,2),(3,4),(3,6),(4,-4),(4,-2),(4,0),(4,1),
  (4,3),(4,5),(5,-3),(5,-1),(5,0),(5,2),(5,4),(6,-2),
  (6,-1),(6,0),(6,1),(6,3),(7,-1),(7,0),(7,2)]

def vetoRest453 : Sites := [
  (-3,-1),(-2,-2),(-2,0),(-2,2),(-1,-3),(-1,-1),(-1,1),(-1,3),
  (0,-2),(0,0),(0,2),(1,-3),(1,-1),(1,1),(1,3),(2,-2),
  (2,0),(2,2),(3,-1),(3,1),(4,0)]

def forkRest453 : Sites := [
  (9,18),(10,17),(10,19),(11,18),(11,20),(12,14),(12,17),(12,19),
  (12,21),(13,13),(13,15),(13,18),(13,20),(13,22),(14,12),(14,14),
  (14,16),(14,19),(14,21),(15,1),(15,3),(15,11),(15,13),(15,15),
  (15,17),(15,18),(15,20),(15,22),(16,0),(16,2),(16,4),(16,10),
  (16,12),(16,14),(16,16),(16,19),(16,21),(16,23),(17,1),(17,3),
  (17,11),(17,13),(17,15),(17,17),(17,18),(17,20),(17,22),(18,0),
  (18,2),(18,10),(18,12),(18,14),(18,16),(18,18),(18,20),(19,-4),
  (19,-2),(19,1),(19,11),(19,13),(19,15),(19,17),(19,19),(19,21),
  (20,-5),(20,-3),(20,-1),(20,12),(20,14),(20,16),(20,18),(20,20),
  (20,22),(21,-6),(21,-4),(21,-2),(21,5),(21,13),(21,15),(21,17),
  (21,19),(21,21),(22,-7),(22,-5),(22,-3),(22,-1),(22,4),(22,6),
  (22,14),(22,16),(22,18),(22,20),(23,-6),(23,-4),(23,-2),(23,3),
  (23,5),(23,15),(23,17),(23,19),(24,-7),(24,-5),(24,-3),(24,2),
  (24,4),(24,6),(24,16),(24,18),(25,-6),(25,-4),(25,3),(25,5),
  (25,17)]

def turnRest : Sites := [
  (0,3),(1,2),(1,4),(2,1),(2,3),(3,0),(3,2),(3,4),
  (4,1),(4,3)]

def liftRest : Sites := [
  (0,3),(1,2),(1,4),(1,6),(2,1),(2,3),(2,5),(2,7),
  (3,0),(3,2),(3,4),(3,6),(4,1),(4,3),(4,5),(5,4)]

def packet (p : Point) (m : Frame) (b : Bool) := onBit b (pose p m H)

theorem vetoIdle453  :
    run 453 4 (draw (vetoRest453)) =
      draw (vetoRest453) := by
  apply checked _ _ (0,0) _ _ (by decide)
  decide +kernel

theorem forkIdle453  :
    run 453 4 (draw (forkRest453)) =
      draw (forkRest453) := by
  apply checked _ _ (20,20) _ _ (by decide)
  decide +kernel

theorem vetoIdle461  :
    run 461 4 (draw (vetoRest461)) =
      draw (vetoRest461) := by
  apply checked _ _ (0,0) _ _ (by decide)
  decide +kernel

theorem forkIdle461  :
    run 461 4 (draw (forkRest461)) =
      draw (forkRest461) := by
  apply checked _ _ (0,0) _ _ (by decide)
  decide +kernel

theorem adapterIdle461  :
    run 461 4 (draw (adapterRest461)) =
      draw (adapterRest461) := by
  apply checked _ _ (0,0) _ _ (by decide)
  decide +kernel

theorem veto461 (a b : Bool) :
    run 461 48 (draw (vetoRest461 ++ packet (-13,-15) .swap a ++ packet (-13,7) .ccw b)) =
      draw (vetoRest461 ++ packet (11,-17) .ccw (b && !a)) := by
  apply checked _ _ (0,0) _ _ (by decide)
  cases a <;> cases b <;> decide +kernel

theorem veto453 (a b : Bool) :
    run 453 48 (draw (vetoRest453 ++ packet (-12,-12) .eye a ++ packet (-10,6) .Y b)) =
      draw (vetoRest453 ++ packet (10,-16) .Y (a && !b)) := by
  apply checked _ _ (0,0) _ _ (by decide)
  cases a <;> cases b <;> decide +kernel

theorem fork461 (b : Bool) :
    run 461 40 (draw (forkRest461 ++ packet (-10,-3) .eye b)) =
      draw (forkRest461 ++ packet (-13,-8) .X b ++ packet (-10,11) .swap b) := by
  apply checked _ _ (0,0) _ _ (by decide)
  cases b <;> decide +kernel

theorem adapter461 (b : Bool) :
    run 461 40 (draw (adapterRest461 ++ packet (-10,-3) .eye b)) =
      draw (adapterRest461 ++ packet (-13,-8) .X b) := by
  apply checked _ _ (0,0) _ _ (by decide)
  cases b <;> decide +kernel

theorem fork453 (b : Bool) :
    run 453 96 (draw (forkRest453 ++ packet (0,0) .eye b)) =
      draw (forkRest453 ++ packet (-5,27) .X b ++ packet (45,31) .eye b) := by
  apply checked _ _ (20,20) _ _ (by decide)
  cases b <;> decide +kernel

theorem turnRestIdle (r : Nat) (hr : r ∈ [453,461]) :
    run r 4 (draw (turnRest)) =
      draw (turnRest) := by
  apply checked _ _ (0,0) _ _ hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> decide +kernel

theorem liftRestIdle (r : Nat) (hr : r ∈ [453,461]) :
    run r 4 (draw (liftRest)) =
      draw (liftRest) := by
  apply checked _ _ (0,0) _ _ hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> decide +kernel

theorem bendH (r : Nat) (hr : r ∈ [453,461]) (b : Bool) :
    run r 44 (draw (turnRest ++ packet (-10,-11) .eye b)) =
      draw (turnRest ++ packet (10,-9) .Y b) := by
  apply checked _ _ (0,0) _ _ hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> cases b <;> decide +kernel

theorem bendU (r : Nat) (hr : r ∈ [453,461]) (b : Bool) :
    run r 48 (draw (liftRest ++ packet (-13,-8) .eye b)) =
      draw (liftRest ++ onBit b (pose (-11,12) .cw J)) := by
  apply checked _ _ (0,0) _ _ hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> cases b <;> decide +kernel

theorem bendD (r : Nat) (hr : r ∈ [453,461]) (b : Bool) :
    run r 48 (draw (turnRest ++ onBit b (pose (-14,-15) .eye J))) =
      draw (turnRest ++ packet (8,-7) .Y b) := by
  apply checked _ _ (0,0) _ _ hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> cases b <;> decide +kernel

theorem freeH (r : Nat) (hr : r ∈ [453,461]) (m : Frame) :
    run r 2 (draw (pose (0,0) m H)) =
      draw (pose (m.act 1 1) m H) := by
  apply checked _ _ (0,0) _ _ hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> cases m <;> decide +kernel

theorem freeJ (r : Nat) (hr : r ∈ [453,461]) (m : Frame) :
    run r 2 (draw (pose (0,0) m J)) =
      draw (pose (m.act 1 1) m J) := by
  apply checked _ _ (0,0) _ _ hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> cases m <;> decide +kernel

#print axioms vetoIdle453
#print axioms forkIdle453
#print axioms vetoIdle461
#print axioms forkIdle461
#print axioms adapterIdle461
#print axioms veto461
#print axioms veto453
#print axioms fork461
#print axioms adapter461
#print axioms fork453
#print axioms turnRestIdle
#print axioms liftRestIdle
#print axioms bendH
#print axioms bendU
#print axioms bendD
#print axioms freeH
#print axioms freeJ
end CA.Gate
