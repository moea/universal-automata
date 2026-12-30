import GatePanel

namespace CA.Gate.Node.Row
open Assembly Fabric

theorem boot (a : Run) : front (part a 0) 0 =
    draw (pose (position (translate 1) 0 .fork) .eye
      (forkRest453 ++ pose (-16,-16) .eye H)) := by
  exact Station.clock_start ((cell 0).station a.s) rfl rfl rfl

#print axioms boot
end CA.Gate.Node.Row
