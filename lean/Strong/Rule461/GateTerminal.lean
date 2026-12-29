import TerminalTiming

/-! The clock and veto ports in the 461 layout. -/
namespace CA.Gate.Node.Station
open Assembly
variable (n : Station)

/-- The loaded clock generator has one H packet already in flight at
virtual t=-16. No other part needs to emit it. -/
theorem clock_start (hc : n.c = .fork) (when0 : n.offset = 0) (h : n.a 0 = true) :
    n.startAt 0 = draw (pose n.p .eye (forkRest461 ++ pose (-26,-19) .eye H)) := by
  rw [n.preload when0,hc,h]
  rfl

theorem clock_out (hc : n.c = .fork) (q : Nat) :
    n.exitPins q = n.pins (pulse (-13,-8) .X (n.a q),
      pulse (-10,11) .swap (n.a q)) 108 := by
  unfold exitPins
  rw [hc]
  rfl

theorem veto_out (hc : n.c = .veto) (q : Nat) :
    n.exitPins q = n.pins (pulse (11,-17) .ccw (n.b q && !(n.a q)), unused) 104 := by
  unfold exitPins
  rw [hc]
  rfl

theorem detector_no_out (hc : n.c = .veto) (hb : ∀ q, n.b q = false) (t : Nat) :
    n.outAt t = empty := by
  unfold outAt
  rw [n.veto_out hc,hb]
  split <;> rfl

#print axioms clock_start
#print axioms detector_no_out
end CA.Gate.Node.Station
