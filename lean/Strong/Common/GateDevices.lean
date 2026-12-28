import GateBuild
import GateLocal

/-! All device trajectories include arbitrary free rays on both sides of
the timed interaction. The first bit is the sole input of unary devices. -/
namespace CA.Gate
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option exponentiation.threshold 5000
def crossEmpty : Socket := ⟨(0,0),.Y,[]⟩

def specVeto461 : Plan where
  r := 461
  len := 24
  center := (0,0)
  rest := vetoRest461
  alt := veto461Alt
  inputs := fun a b => (pulse (-13,-15) .swap a,pulse (-13,7) .ccw b)
  outputs := fun a b => (pulse (11,-17) .ccw (b && !a),unused)

def devVeto461 : Device :=
  construct specVeto461 0 (by decide) (by decide) (by decide)
    veto461Phase (vetoIdle461)
    (by intro a b k; exact Fin.elim0 k)
    (by intro a b k; exact Fin.elim0 k)
    (by decide +kernel)
    (by decide +kernel)
    (by intro a b; apply checked _ _ (0,0) _ _ (by decide); cases a <;> cases b <;> decide +kernel)
    (by intro a b; apply limit _ _ _ _ (by decide); cases a <;> cases b <;> decide +kernel)
#print axioms devVeto461

def specVeto453 : Plan where
  r := 453
  len := 24
  center := (-1,-8)
  rest := vetoRest453
  alt := veto453Alt
  inputs := fun a b => (pulse (-12,-12) .eye a,pulse (-10,6) .Y b)
  outputs := fun a b => (pulse (10,-16) .Y (a && !b),unused)

def devVeto453 : Device :=
  construct specVeto453 0 (by decide) (by decide) (by decide)
    veto453Phase (vetoIdle453)
    (by intro a b k; exact Fin.elim0 k)
    (by intro a b k; exact Fin.elim0 k)
    (by decide +kernel)
    (by decide +kernel)
    (by intro a b; apply checked _ _ (-1,-8) _ _ (by decide); cases a <;> cases b <;> decide +kernel)
    (by intro a b; apply limit _ _ _ _ (by decide); cases a <;> cases b <;> decide +kernel)
#print axioms devVeto453

def specFork461 : Plan where
  r := 461
  len := 20
  center := (0,0)
  rest := forkRest461
  alt := fork461Alt
  inputs := fun a _ => (pulse (-10,-3) .eye a,crossEmpty)
  outputs := fun a _ => (pulse (-13,-8) .X a,pulse (-10,11) .swap a)

def devFork461 : Device :=
  construct specFork461 14 (by decide) (by decide) (by decide)
    fork461Phase (forkIdle461)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by intro a b; apply checked _ _ (0,0) _ _ (by decide); cases a <;> cases b <;> decide +kernel)
    (by intro a b; apply limit _ _ _ _ (by decide); cases a <;> cases b <;> decide +kernel)
#print axioms devFork461

def specAdapter461 : Plan where
  r := 461
  len := 20
  center := (0,0)
  rest := adapterRest461
  alt := adapter461Alt
  inputs := fun a _ => (pulse (-10,-3) .eye a,crossEmpty)
  outputs := fun a _ => (pulse (-13,-8) .X a,unused)

def devAdapter461 : Device :=
  construct specAdapter461 14 (by decide) (by decide) (by decide)
    adapter461Phase (adapterIdle461)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by intro a b; apply checked _ _ (0,0) _ _ (by decide); cases a <;> cases b <;> decide +kernel)
    (by intro a b; apply limit _ _ _ _ (by decide); cases a <;> cases b <;> decide +kernel)
#print axioms devAdapter461

def specFork453 : Plan where
  r := 453
  len := 48
  center := (20,20)
  rest := forkRest453
  alt := fork453Alt
  inputs := fun a _ => (pulse (0,0) .eye a,crossEmpty)
  outputs := fun a _ => (pulse (-5,27) .X a,pulse (45,31) .eye a)

def devFork453 : Device :=
  construct specFork453 0 (by decide) (by decide) (by decide)
    fork453Phase (forkIdle453)
    (by intro a b k; exact Fin.elim0 k)
    (by intro a b k; exact Fin.elim0 k)
    (by decide +kernel)
    (by decide +kernel)
    (by intro a b; apply checked _ _ (20,20) _ _ (by decide); cases a <;> cases b <;> decide +kernel)
    (by intro a b; apply limit _ _ _ _ (by decide); cases a <;> cases b <;> decide +kernel)
#print axioms devFork453

def specH453 : Plan where
  r := 453
  len := 22
  center := (-10,-11)
  rest := turnRest
  alt := h453Alt
  inputs := fun a _ => (pulse (-10,-11) .eye a,crossEmpty)
  outputs := fun a _ => (pulse (10,-9) .Y a,unused)

def devH453 : Device :=
  construct specH453 0 (by decide) (by decide) (by decide)
    h453Phase (turnRestIdle 453 (by decide))
    (by intro a b k; exact Fin.elim0 k)
    (by intro a b k; exact Fin.elim0 k)
    (by decide +kernel)
    (by decide +kernel)
    (by intro a b; apply checked _ _ (-10,-11) _ _ (by decide); cases a <;> cases b <;> decide +kernel)
    (by intro a b; apply limit _ _ _ _ (by decide); cases a <;> cases b <;> decide +kernel)
#print axioms devH453

def specU453 : Plan where
  r := 453
  len := 24
  center := (-13,-8)
  rest := liftRest
  alt := u453Alt
  inputs := fun a _ => (pulse (-13,-8) .eye a,crossEmpty)
  outputs := fun a _ => (extended (-11,12) .cw a,unused)

def devU453 : Device :=
  construct specU453 0 (by decide) (by decide) (by decide)
    u453Phase (liftRestIdle 453 (by decide))
    (by intro a b k; exact Fin.elim0 k)
    (by intro a b k; exact Fin.elim0 k)
    (by decide +kernel)
    (by decide +kernel)
    (by intro a b; apply checked _ _ (-13,-8) _ _ (by decide); cases a <;> cases b <;> decide +kernel)
    (by intro a b; apply limit _ _ _ _ (by decide); cases a <;> cases b <;> decide +kernel)
#print axioms devU453

def specD453 : Plan where
  r := 453
  len := 24
  center := (-14,-15)
  rest := turnRest
  alt := d453Alt
  inputs := fun a _ => (extended (-14,-15) .eye a,crossEmpty)
  outputs := fun a _ => (pulse (8,-7) .Y a,unused)

def devD453 : Device :=
  construct specD453 0 (by decide) (by decide) (by decide)
    d453Phase (turnRestIdle 453 (by decide))
    (by intro a b k; exact Fin.elim0 k)
    (by intro a b k; exact Fin.elim0 k)
    (by decide +kernel)
    (by decide +kernel)
    (by intro a b; apply checked _ _ (-14,-15) _ _ (by decide); cases a <;> cases b <;> decide +kernel)
    (by intro a b; apply limit _ _ _ _ (by decide); cases a <;> cases b <;> decide +kernel)
#print axioms devD453

def specH461 : Plan where
  r := 461
  len := 22
  center := (-10,-11)
  rest := turnRest
  alt := h461Alt
  inputs := fun a _ => (pulse (-10,-11) .eye a,crossEmpty)
  outputs := fun a _ => (pulse (10,-9) .Y a,unused)

def devH461 : Device :=
  construct specH461 0 (by decide) (by decide) (by decide)
    h461Phase (turnRestIdle 461 (by decide))
    (by intro a b k; exact Fin.elim0 k)
    (by intro a b k; exact Fin.elim0 k)
    (by decide +kernel)
    (by decide +kernel)
    (by intro a b; apply checked _ _ (-10,-11) _ _ (by decide); cases a <;> cases b <;> decide +kernel)
    (by intro a b; apply limit _ _ _ _ (by decide); cases a <;> cases b <;> decide +kernel)
#print axioms devH461

def specU461 : Plan where
  r := 461
  len := 24
  center := (-13,-8)
  rest := liftRest
  alt := u461Alt
  inputs := fun a _ => (pulse (-13,-8) .eye a,crossEmpty)
  outputs := fun a _ => (extended (-11,12) .cw a,unused)

def devU461 : Device :=
  construct specU461 0 (by decide) (by decide) (by decide)
    u461Phase (liftRestIdle 461 (by decide))
    (by intro a b k; exact Fin.elim0 k)
    (by intro a b k; exact Fin.elim0 k)
    (by decide +kernel)
    (by decide +kernel)
    (by intro a b; apply checked _ _ (-13,-8) _ _ (by decide); cases a <;> cases b <;> decide +kernel)
    (by intro a b; apply limit _ _ _ _ (by decide); cases a <;> cases b <;> decide +kernel)
#print axioms devU461

def specD461 : Plan where
  r := 461
  len := 24
  center := (-14,-15)
  rest := turnRest
  alt := d461Alt
  inputs := fun a _ => (extended (-14,-15) .eye a,crossEmpty)
  outputs := fun a _ => (pulse (8,-7) .Y a,unused)

def devD461 : Device :=
  construct specD461 0 (by decide) (by decide) (by decide)
    d461Phase (turnRestIdle 461 (by decide))
    (by intro a b k; exact Fin.elim0 k)
    (by intro a b k; exact Fin.elim0 k)
    (by decide +kernel)
    (by decide +kernel)
    (by intro a b; apply checked _ _ (-14,-15) _ _ (by decide); cases a <;> cases b <;> decide +kernel)
    (by intro a b; apply limit _ _ _ _ (by decide); cases a <;> cases b <;> decide +kernel)
#print axioms devD461

end CA.Gate
