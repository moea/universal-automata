import ZoneLogicStep

/-! # The gates of the control registers

One lemma for each group of registers and for the output pins: the gates
that feed them compute the functions of `ZoneLogicStep`. The gates see the
named signals of the circuit as free parameters and the kernel evaluates
every case, one mode at a time to bound its memory. Where the circuit uses that two phase tests never hold
together, the lemma says so. -/
namespace CA.ZoneLine.Logic
open CA.Echo.Zone
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000


theorem reset_ok : ∀ (m : Mode) (tA her live r4 v : Bool),
    ev_reset tA her (!live) (mb m 0) (mb m 1) (mb m 2) r4 v = (taken m tA her r4 (!v) && live) ∧
    out_halt tA her (!live) (mb m 0) (mb m 1) (mb m 2) r4 v = (taken m tA her r4 (!v) && !live) := by
  intro m; cases m <;> decide +kernel

theorem mode0_ok : ∀ (m : Mode) (clk tim tA tB mrk her c1 p1 live r4 v f : Bool) (j : Fin 4),
    next_m0 clk tim tA tB mrk her c1 p1 (!live) (taken m tA her r4 (!v) && live)
      (mb m 0) (mb m 1) (mb m 2) (j.val.testBit 0) (j.val.testBit 1) r4 f v =
    mb (modeN m clk tim tA tB mrk her c1 p1 (decide (j.val = 1)) r4 (!v) live f) 0 := by
  intro m; cases m <;> decide +kernel

theorem mode1_ok : ∀ (m : Mode) (clk tim tA tB mrk her c1 p1 live r4 v f : Bool) (j : Fin 4),
    next_m1 clk tim tA tB mrk her c1 p1 (!live)
      (mb m 0) (mb m 1) (mb m 2) (j.val.testBit 0) (j.val.testBit 1) r4 v =
    mb (modeN m clk tim tA tB mrk her c1 p1 (decide (j.val = 1)) r4 (!v) live f) 1 := by
  intro m; cases m <;> decide +kernel

theorem mode2_ok : ∀ (m : Mode) (clk tim tA tB mrk her c1 p1 live r4 v f : Bool) (j : Fin 4),
    next_m2 tA tB mrk her c1 p1 (!live) (taken m tA her r4 (!v) && live)
      (mb m 0) (mb m 1) (mb m 2) (j.val.testBit 0) (j.val.testBit 1) r4 v =
    mb (modeN m clk tim tA tB mrk her c1 p1 (decide (j.val = 1)) r4 (!v) live f) 2 := by
  intro m; cases m <;> decide +kernel

theorem zone_ok : ∀ (m : Mode) (clk v : Bool) (g : Fin 3) (j : Fin 4),
    next_z0 clk (mb m 0) (mb m 1) (mb m 2) (g.val.testBit 0) (g.val.testBit 1) v =
      (gN m clk (!v) g).val.testBit 0 ∧
    next_z1 clk (mb m 0) (mb m 1) (mb m 2) (g.val.testBit 0) (g.val.testBit 1) v =
      (gN m clk (!v) g).val.testBit 1 ∧
    next_j0 clk (mb m 0) (mb m 1) (mb m 2) (j.val.testBit 0) v =
      (jN m clk (!v) j).val.testBit 0 ∧
    next_j1 clk (mb m 0) (mb m 1) (mb m 2) (j.val.testBit 0) (j.val.testBit 1) v =
      (jN m clk (!v) j).val.testBit 1 := by
  intro m; cases m <;> decide +kernel

theorem flags_ok : ∀ (m : Mode) (tA stp wat her live r4 v x : Bool), (wat && her) = false →
    next_cur her (!live) (taken m tA her r4 (!v) && live) (mb m 0) (mb m 1) (mb m 2) x r4 v =
      curN m tA her r4 (!v) live x ∧
    next_stop tA stp wat her (!live) (mb m 0) (mb m 1) (mb m 2) x r4 v =
      stopN m tA stp wat her r4 (!v) live x ∧
    next_gen0 tA her (!live) (mb m 0) (mb m 1) (mb m 2) x r4 v =
      g0N m tA her r4 (!v) live x := by
  intro m; cases m <;> decide +kernel

theorem parks_ok : ∀ (m : Mode) (tA her live r4 v cur stop : Bool) (j : Fin 4) (n : Fin 6),
    next_pc0 tA her (!live) (mb m 0) (mb m 1) (mb m 2) (j.val.testBit 0) (j.val.testBit 1) cur stop
      (n.val.testBit 0) (n.val.testBit 1) (n.val.testBit 2) r4 v =
      (pcN m tA her r4 (!v) live cur stop j n).val.testBit 0 ∧
    next_pc1 tA her (!live) (mb m 0) (mb m 1) (mb m 2) (j.val.testBit 0) (j.val.testBit 1)
      (n.val.testBit 0) (n.val.testBit 1) (n.val.testBit 2) r4 v =
      (pcN m tA her r4 (!v) live cur stop j n).val.testBit 1 ∧
    next_pc2 tA her (!live) (mb m 0) (mb m 1) (mb m 2) (j.val.testBit 0) (j.val.testBit 1) cur stop
      (n.val.testBit 0) (n.val.testBit 1) (n.val.testBit 2) r4 v =
      (pcN m tA her r4 (!v) live cur stop j n).val.testBit 2 := by
  intro m; cases m <;> decide +kernel

theorem shift_ok : ∀ (m : Mode) (mrk wat c1 v s r : Bool),
    next_r0 mrk wat c1 (mb m 0) (mb m 1) (mb m 2) r v = rN m mrk wat c1 (!v) r ∧
    next_r1 mrk wat c1 (mb m 0) (mb m 1) (mb m 2) s r = rN m mrk wat c1 s r ∧
    next_r2 mrk wat c1 (mb m 0) (mb m 1) (mb m 2) s r = rN m mrk wat c1 s r ∧
    next_r3 mrk wat c1 (mb m 0) (mb m 1) (mb m 2) s r = rN m mrk wat c1 s r ∧
    next_r4 mrk wat c1 (mb m 0) (mb m 1) (mb m 2) s r = rN m mrk wat c1 s r := by
  intro m; cases m <;> decide +kernel

/-- The write of the next slot, before the loader is added. -/
def writeN (m : Mode) (tim dum mrk prk wrt c1 l2 : Bool) (n : Fin 6) : Bool :=
  (match m with
    | .armed => tim
    | .wait2 => c1 && dum
    | .pend => c1 && (mrk || (decide (n.val = 1 ∨ n.val = 5) && prk))
    | _ => false) || (wrt && l2)

theorem write_ok : ∀ (m : Mode) (tim dum mrk prk wrt c1 l2 l : Bool) (n : Fin 6),
    out_write tim dum mrk prk wrt c1 (mb m 0) (mb m 1) (mb m 2)
      (n.val.testBit 0) (n.val.testBit 1) l2 l = (l || writeN m tim dum mrk prk wrt c1 l2 n) := by
  intro m; cases m <;> decide +kernel

#print axioms reset_ok
#print axioms mode0_ok
#print axioms flags_ok
#print axioms parks_ok
#print axioms write_ok
end CA.ZoneLine.Logic
