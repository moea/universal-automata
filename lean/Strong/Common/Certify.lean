import Board
import FSM
namespace CA.Board
open Rule54Lean Tag SourceMachine
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def code (a b c d : Bool) := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat
def rom (a b c d x : Bool) (f : Move State → Bool) : Bool :=
  if h : code a b c d < 15 then
    ((u15 ⟨code a b c d,h⟩ x).map f).getD false
  else false

theorem node_edge (e : Env) : (v16 e) = ((e 4) && !(e 5) && !(e 49)) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate p2 true) true))) = (p2 && !p1 && !p0) := by decide +kernel
  exact ok (e 49) (e 5) (e 4)
theorem node_halt (e : Env) : (v98 e) = ((v16 e) && decide (code (e 6) (e 7) (e 8) (e 9) = 9) && (e 10)) := by
  have ok : ∀ (p0 p1 p2 p3 p4 p5 : Bool),
    (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) = (p5 && decide (code p3 p2 p1 p0 = 9) && p4) := by decide +kernel
  exact ok (e 9) (e 8) (e 7) (e 6) (e 10) (v16 e)
theorem node_begin (e : Env) : (v107 e) = ((v16 e) && !(v98 e)) := by
  have ok : ∀ (p0 p1 : Bool),
    (gate p0 p1) = (p1 && !p0) := by decide +kernel
  exact ok (v98 e) (v16 e)
theorem node_t0 (e : Env) : (v152 e) = ((v16 e) && rom (e 6) (e 7) (e 8) (e 9) (e 10) (fun z => z.next.val.testBit 0)) := by
  have ok : ∀ (p0 p1 p2 p3 p4 p5 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) = (p5 && rom p3 p2 p1 p0 p4 (fun z => z.next.val.testBit 0)) := by decide +kernel
  exact ok (e 9) (e 8) (e 7) (e 6) (e 10) (v16 e)
theorem node_t1 (e : Env) : (v204 e) = ((v16 e) && rom (e 6) (e 7) (e 8) (e 9) (e 10) (fun z => z.next.val.testBit 1)) := by
  have ok : ∀ (p0 p1 p2 p3 p4 p5 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) = (p5 && rom p3 p2 p1 p0 p4 (fun z => z.next.val.testBit 1)) := by decide +kernel
  exact ok (e 9) (e 8) (e 7) (e 6) (e 10) (v16 e)
theorem node_t2 (e : Env) : (v246 e) = ((v16 e) && rom (e 6) (e 7) (e 8) (e 9) (e 10) (fun z => z.next.val.testBit 2)) := by
  have ok : ∀ (p0 p1 p2 p3 p4 p5 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) = (p5 && rom p3 p2 p1 p0 p4 (fun z => z.next.val.testBit 2)) := by decide +kernel
  exact ok (e 9) (e 8) (e 7) (e 6) (e 10) (v16 e)
theorem node_t3 (e : Env) : (v284 e) = ((v16 e) && rom (e 6) (e 7) (e 8) (e 9) (e 10) (fun z => z.next.val.testBit 3)) := by
  have ok : ∀ (p0 p1 p2 p3 p4 p5 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) = (p5 && rom p3 p2 p1 p0 p4 (fun z => z.next.val.testBit 3)) := by decide +kernel
  exact ok (e 9) (e 8) (e 7) (e 6) (e 10) (v16 e)
theorem node_direction (e : Env) : (v338 e) = ((v16 e) && rom (e 6) (e 7) (e 8) (e 9) (e 10) (fun z => decide (z.dir = .right))) := by
  have ok : ∀ (p0 p1 p2 p3 p4 p5 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) = (p5 && rom p3 p2 p1 p0 p4 (fun z => decide (z.dir = .right))) := by decide +kernel
  exact ok (e 9) (e 8) (e 7) (e 6) (e 10) (v16 e)
theorem node_write (e : Env) : (v530 e) = ((v16 e) && rom (e 6) (e 7) (e 8) (e 9) (e 10) (fun z => z.write)) := by
  have ok : ∀ (p0 p1 p2 p3 p4 p5 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate (gate p0 true) true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate p2 true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate (gate p2 true) true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) (gate (gate p2 true) (gate (gate (gate p3 true) true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) true)) true) = (p5 && rom p3 p2 p1 p0 p4 (fun z => z.write)) := by decide +kernel
  exact ok (e 9) (e 8) (e 7) (e 6) (e 10) (v16 e)
theorem node_listen (e : Env) : (v358 e) = ((e 4) && !(e 5) && !(v16 e) && (if (e 11) then (e 3) else (e 2))) := by
  have ok : ∀ (p0 p1 p2 p3 p4 p5 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) true) (gate (gate (gate p3 true) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true)))) = (p5 && !p4 && !p3 && (if p1 then p0 else p2)) := by decide +kernel
  exact ok (e 3) (e 11) (e 2) (v16 e) (e 5) (e 4)
theorem node_seen (e : Env) : (v367 e) = (!(if (e 11) then (e 54) else (e 55))) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) true) = (!(if p1 then p0 else p2)) := by decide +kernel
  exact ok (e 54) (e 11) (e 55)
theorem node_end (e : Env) : (v376 e) = (!(if (e 11) then (e 56) else (e 57))) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) true) = (!(if p1 then p0 else p2)) := by decide +kernel
  exact ok (e 56) (e 11) (e 57)
theorem node_lo (e : Env) : (v385 e) = (!(if (e 11) then (e 58) else (e 59))) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) true) = (!(if p1 then p0 else p2)) := by decide +kernel
  exact ok (e 58) (e 11) (e 59)
theorem node_hi (e : Env) : (v394 e) = (!(if (e 11) then (e 60) else (e 61))) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) true) = (!(if p1 then p0 else p2)) := by decide +kernel
  exact ok (e 60) (e 11) (e 61)
theorem node_grab (e : Env) : (v405 e) = ((v358 e) && (v367 e) && ((e 13) || (e 14))) := by
  have ok : ∀ (p0 p1 p2 p3 : Bool),
    (gate (gate (gate (gate (gate (gate p0 true) true) (gate p1 true)) true) true) (gate (gate p2 true) (gate (gate p3 true) true))) = (p3 && p2 && (p0 || p1)) := by decide +kernel
  exact ok (e 13) (e 14) (v367 e) (v358 e)
theorem node_start (e : Env) : (v407 e) = ((e 13) && (v405 e)) := by
  have ok : ∀ (p0 p1 : Bool),
    (gate (gate p0 true) (gate (gate p1 true) true)) = (p1 && p0) := by decide +kernel
  exact ok (v405 e) (e 13)
theorem node_cmdV (e : Env) : (v560 e) = ((v358 e) && (((e 14) && (v367 e)) || (e 15) || (e 16) || (e 17))) := by
  have ok : ∀ (p0 p1 p2 p3 p4 p5 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate p2 true)) true) (gate p3 true)) true) (gate p4 true)) true) true) (gate (gate p5 true) true)) = (p5 && ((p1 && p0) || p2 || p3 || p4)) := by decide +kernel
  exact ok (v367 e) (e 14) (e 15) (e 16) (e 17) (v358 e)
theorem node_cmdE (e : Env) : (v563 e) = ((v560 e) && (e 17)) := by
  have ok : ∀ (p0 p1 : Bool),
    (gate (gate p0 true) (gate (gate p1 true) true)) = (p0 && p1) := by decide +kernel
  exact ok (v560 e) (e 17)
theorem node_cmdL (e : Env) : (v576 e) = ((v560 e) && !(e 17) && (if (e 12) then (e 19) else ((e 14) && (v385 e)))) := by
  have ok : ∀ (p0 p1 p2 p3 p4 p5 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 (gate (gate p2 true) (gate (gate p3 true) true))) true)) true) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) = (p5 && !p4 && (if p1 then p0 else (p3 && p2))) := by decide +kernel
  exact ok (e 19) (e 12) (v385 e) (e 14) (e 17) (v560 e)
theorem node_cmdR (e : Env) : (v587 e) = ((v560 e) && !(e 17) && (if (e 12) then ((e 14) && (v394 e)) else (e 19))) := by
  have ok : ∀ (p0 p1 p2 p3 p4 p5 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) (gate (gate p2 true) true)) true) true) (gate (gate p2 p3) true)) true) true) (gate (gate (gate p4 true) true) (gate (gate p5 true) true))) = (p5 && !p4 && (if p2 then (p1 && p0) else p3)) := by decide +kernel
  exact ok (v394 e) (e 14) (e 12) (e 19) (e 17) (v560 e)
theorem reg_p1 (e : Env) : feedback e 2 = (!((e 2) || (e 3))) := by
  have ok : ∀ (p0 p1 : Bool),
    (gate (gate (gate (gate (gate p0 true) true) (gate p1 true)) true) true) = (!(p0 || p1)) := by decide +kernel
  exact ok (e 2) (e 3)
theorem reg_p2 (e : Env) : feedback e 3 = ((e 2)) := by
  rfl
theorem reg_armed (e : Env) : feedback e 4 = ((e 4) || (e 48)) := by
  have ok : ∀ (p0 p1 : Bool),
    (gate (gate (gate (gate p0 true) true) (gate p1 true)) true) = (p0 || p1) := by decide +kernel
  exact ok (e 4) (e 48)
theorem reg_stopped (e : Env) : feedback e 5 = ((e 5) || (v98 e)) := by
  have ok : ∀ (p0 p1 : Bool),
    (gate (gate (gate (gate p0 true) true) (gate p1 true)) true) = (p0 || p1) := by decide +kernel
  exact ok (e 5) (v98 e)
theorem reg_q0 (e : Env) : feedback e 6 = (if (e 48) then (e 50) else if (v107 e) then (v152 e) else (e 6)) := by
  have ok : ∀ (p0 p1 p2 p3 p4 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) true) (gate (gate (gate (gate (gate (gate p1 true) true) (gate p3 true)) true) true) true)) true) true) (gate (gate (gate (gate (gate (gate p1 true) true) (gate p3 true)) true) p4) true)) true) = (if p1 then p0 else if p3 then p2 else p4) := by decide +kernel
  exact ok (e 50) (e 48) (v152 e) (v107 e) (e 6)
theorem reg_q1 (e : Env) : feedback e 7 = (if (e 48) then (e 51) else if (v107 e) then (v204 e) else (e 7)) := by
  have ok : ∀ (p0 p1 p2 p3 p4 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) true) (gate (gate (gate (gate (gate (gate p1 true) true) (gate p3 true)) true) true) true)) true) true) (gate (gate (gate (gate (gate (gate p1 true) true) (gate p3 true)) true) p4) true)) true) = (if p1 then p0 else if p3 then p2 else p4) := by decide +kernel
  exact ok (e 51) (e 48) (v204 e) (v107 e) (e 7)
theorem reg_q2 (e : Env) : feedback e 8 = (if (e 48) then (e 52) else if (v107 e) then (v246 e) else (e 8)) := by
  have ok : ∀ (p0 p1 p2 p3 p4 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) true) (gate (gate (gate (gate (gate (gate p1 true) true) (gate p3 true)) true) true) true)) true) true) (gate (gate (gate (gate (gate (gate p1 true) true) (gate p3 true)) true) p4) true)) true) = (if p1 then p0 else if p3 then p2 else p4) := by decide +kernel
  exact ok (e 52) (e 48) (v246 e) (v107 e) (e 8)
theorem reg_q3 (e : Env) : feedback e 9 = (if (e 48) then (e 53) else if (v107 e) then (v284 e) else (e 9)) := by
  have ok : ∀ (p0 p1 p2 p3 p4 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) true) (gate (gate (gate (gate (gate (gate p1 true) true) (gate p3 true)) true) true) true)) true) true) (gate (gate (gate (gate (gate (gate p1 true) true) (gate p3 true)) true) p4) true)) true) = (if p1 then p0 else if p3 then p2 else p4) := by decide +kernel
  exact ok (e 53) (e 48) (v284 e) (v107 e) (e 9)
theorem reg_bit (e : Env) : feedback e 10 = (if (e 48) then (e 62) else if (v407 e) then (if (e 12) then (v394 e) else (v385 e)) else (e 10)) := by
  have ok : ∀ (p0 p1 p2 p3 p4 p5 p6 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 (gate (gate (gate (gate (gate (gate p2 true) (gate (gate p3 true) true)) true) true) (gate (gate p3 p4) true)) true)) true)) true) true) (gate (gate (gate (gate (gate (gate p1 true) true) (gate p5 true)) true) true) true)) true) true) (gate (gate (gate (gate (gate (gate p1 true) true) (gate p5 true)) true) p6) true)) true) = (if p1 then p0 else if p5 then (if p3 then p2 else p4) else p6) := by decide +kernel
  exact ok (e 62) (e 48) (v394 e) (e 12) (v385 e) (v407 e) (e 10)
theorem reg_dest2 (e : Env) : feedback e 11 = (if (v107 e) then (e 3) else (e 11)) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) = (if p1 then p0 else p2) := by decide +kernel
  exact ok (e 3) (v107 e) (e 11)
theorem reg_right (e : Env) : feedback e 12 = (if (v107 e) then (v338 e) else (e 12)) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) = (if p1 then p0 else p2) := by decide +kernel
  exact ok (v338 e) (v107 e) (e 12)
theorem reg_wait (e : Env) : feedback e 13 = ((v107 e) || (!(v405 e) && (e 13))) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate (gate p0 true) true) (gate (gate p1 p2) true)) true) = (p0 || (!p1 && p2)) := by decide +kernel
  exact ok (v107 e) (v405 e) (e 13)
theorem reg_run (e : Env) : feedback e 14 = (if (v405 e) then !(v376 e) else (e 14)) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate (gate (gate p0 p1) true) true) (gate (gate p2 p0) true)) true) = (if p0 then !p2 else p1) := by decide +kernel
  exact ok (v405 e) (e 14) (v376 e)
theorem reg_flush (e : Env) : feedback e 15 = ((!(v358 e) && (e 15)) || ((v405 e) && (v376 e))) := by
  have ok : ∀ (p0 p1 p2 p3 : Bool),
    (gate (gate (gate (gate (gate p0 p1) true) true) (gate (gate (gate p2 true) (gate (gate p3 true) true)) true)) true) = ((!p0 && p1) || (p3 && p2)) := by decide +kernel
  exact ok (v358 e) (e 15) (v376 e) (v405 e)
theorem reg_tail (e : Env) : feedback e 16 = (if (v358 e) then (e 15) else (e 16)) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) = (if p1 then p0 else p2) := by decide +kernel
  exact ok (e 15) (v358 e) (e 16)
theorem reg_pad (e : Env) : feedback e 17 = (if (v358 e) then (e 16) else (e 17)) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) = (if p1 then p0 else p2) := by decide +kernel
  exact ok (e 16) (v358 e) (e 17)
theorem reg_x (e : Env) : feedback e 18 = (if (v405 e) then (if (e 12) then (v385 e) else (v394 e)) else (e 18)) := by
  have ok : ∀ (p0 p1 p2 p3 p4 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) true) (gate (gate p3 true) true)) true) true) (gate (gate p3 p4) true)) true) = (if p3 then (if p1 then p0 else p2) else p4) := by decide +kernel
  exact ok (v385 e) (e 12) (v394 e) (v405 e) (e 18)
theorem reg_w (e : Env) : feedback e 19 = (if (v107 e) then (v530 e) else if (v358 e) && ((e 14) || (e 15)) then (e 18) else (e 19)) := by
  have ok : ∀ (p0 p1 p2 p3 p4 p5 p6 : Bool),
    (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate (gate p0 true) (gate (gate p1 true) true)) true) true) (gate (gate p1 p2) true)) true) true) (gate (gate (gate (gate (gate (gate p1 true) true) (gate (gate (gate (gate (gate (gate (gate p3 true) true) (gate p4 true)) true) true) (gate (gate p5 true) true)) true)) true) true) true)) true) true) (gate (gate (gate (gate (gate (gate p1 true) true) (gate (gate (gate (gate (gate (gate (gate p3 true) true) (gate p4 true)) true) true) (gate (gate p5 true) true)) true)) true) p6) true)) true) = (if p1 then p0 else if p5 && (p3 || p4) then p2 else p6) := by decide +kernel
  exact ok (v530 e) (v107 e) (e 18) (e 14) (e 15) (v358 e) (e 19)
theorem reg_initV_0 (e : Env) : feedback e 20 = ((e 63)) := by
  rfl
theorem reg_initV_1 (e : Env) : feedback e 21 = ((e 20)) := by
  rfl
theorem reg_initV_2 (e : Env) : feedback e 22 = ((e 21)) := by
  rfl
theorem reg_outaV_0 (e : Env) : feedback e 23 = ((e 22) || (!(e 11) && (v560 e))) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate (gate p0 true) true) (gate (gate p1 p2) true)) true) = (p0 || (!p1 && p2)) := by decide +kernel
  exact ok (e 22) (e 11) (v560 e)
theorem reg_outaV_1 (e : Env) : feedback e 24 = ((e 23)) := by
  rfl
theorem reg_outbV_0 (e : Env) : feedback e 25 = ((e 11) && (v560 e)) := by
  have ok : ∀ (p0 p1 : Bool),
    (gate (gate p0 true) (gate (gate p1 true) true)) = (p1 && p0) := by decide +kernel
  exact ok (v560 e) (e 11)
theorem reg_outbV_1 (e : Env) : feedback e 26 = ((e 25)) := by
  rfl
theorem reg_initE_0 (e : Env) : feedback e 27 = ((e 64)) := by
  rfl
theorem reg_initE_1 (e : Env) : feedback e 28 = ((e 27)) := by
  rfl
theorem reg_initE_2 (e : Env) : feedback e 29 = ((e 28)) := by
  rfl
theorem reg_outaE_0 (e : Env) : feedback e 30 = ((e 29) || (!(e 11) && (v563 e))) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate (gate p0 true) true) (gate (gate p1 p2) true)) true) = (p0 || (!p1 && p2)) := by decide +kernel
  exact ok (e 29) (e 11) (v563 e)
theorem reg_outaE_1 (e : Env) : feedback e 31 = ((e 30)) := by
  rfl
theorem reg_outbE_0 (e : Env) : feedback e 32 = ((e 11) && (v563 e)) := by
  have ok : ∀ (p0 p1 : Bool),
    (gate (gate p0 true) (gate (gate p1 true) true)) = (p1 && p0) := by decide +kernel
  exact ok (v563 e) (e 11)
theorem reg_outbE_1 (e : Env) : feedback e 33 = ((e 32)) := by
  rfl
theorem reg_initL_0 (e : Env) : feedback e 34 = ((e 65)) := by
  rfl
theorem reg_initL_1 (e : Env) : feedback e 35 = ((e 34)) := by
  rfl
theorem reg_initL_2 (e : Env) : feedback e 36 = ((e 35)) := by
  rfl
theorem reg_outaL_0 (e : Env) : feedback e 37 = ((e 36) || (!(e 11) && (v576 e))) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate (gate p0 true) true) (gate (gate p1 p2) true)) true) = (p0 || (!p1 && p2)) := by decide +kernel
  exact ok (e 36) (e 11) (v576 e)
theorem reg_outaL_1 (e : Env) : feedback e 38 = ((e 37)) := by
  rfl
theorem reg_outbL_0 (e : Env) : feedback e 39 = ((e 11) && (v576 e)) := by
  have ok : ∀ (p0 p1 : Bool),
    (gate (gate p0 true) (gate (gate p1 true) true)) = (p1 && p0) := by decide +kernel
  exact ok (v576 e) (e 11)
theorem reg_outbL_1 (e : Env) : feedback e 40 = ((e 39)) := by
  rfl
theorem reg_initR_0 (e : Env) : feedback e 41 = ((e 66)) := by
  rfl
theorem reg_initR_1 (e : Env) : feedback e 42 = ((e 41)) := by
  rfl
theorem reg_initR_2 (e : Env) : feedback e 43 = ((e 42)) := by
  rfl
theorem reg_outaR_0 (e : Env) : feedback e 44 = ((e 43) || (!(e 11) && (v587 e))) := by
  have ok : ∀ (p0 p1 p2 : Bool),
    (gate (gate (gate (gate p0 true) true) (gate (gate p1 p2) true)) true) = (p0 || (!p1 && p2)) := by decide +kernel
  exact ok (e 43) (e 11) (v587 e)
theorem reg_outaR_1 (e : Env) : feedback e 45 = ((e 44)) := by
  rfl
theorem reg_outbR_0 (e : Env) : feedback e 46 = ((e 11) && (v587 e)) := by
  have ok : ∀ (p0 p1 : Bool),
    (gate (gate p0 true) (gate (gate p1 true) true)) = (p1 && p0) := by decide +kernel
  exact ok (v587 e) (e 11)
theorem reg_outbR_1 (e : Env) : feedback e 47 = ((e 46)) := by
  rfl
theorem port_halt (e : Env) : out_halt e = ((v16 e) && decide (code (e 6) (e 7) (e 8) (e 9) = 9) && (e 10)) := by
  have ok : ∀ (p0 p1 p2 p3 p4 p5 : Bool),
    (gate (gate (gate (gate p0 true) (gate (gate (gate p1 true) true) (gate (gate (gate p2 true) true) (gate (gate p3 true) true)))) true) (gate (gate p4 true) (gate (gate p5 true) true))) = (p5 && decide (code p3 p2 p1 p0 = 9) && p4) := by decide +kernel
  exact ok (e 9) (e 8) (e 7) (e 6) (e 10) (v16 e)
theorem port_aV (e : Env) : out_aV e = ((e 24)) := by
  rfl
theorem port_bV (e : Env) : out_bV e = ((e 26)) := by
  rfl
theorem port_aE (e : Env) : out_aE e = ((e 31)) := by
  rfl
theorem port_bE (e : Env) : out_bE e = ((e 33)) := by
  rfl
theorem port_aL (e : Env) : out_aL e = ((e 38)) := by
  rfl
theorem port_bL (e : Env) : out_bL e = ((e 40)) := by
  rfl
theorem port_aR (e : Env) : out_aR e = ((e 45)) := by
  rfl
theorem port_bR (e : Env) : out_bR e = ((e 47)) := by
  rfl
theorem port_probeA (e : Env) : out_probeA e = ((e 2)) := by
  rfl
theorem port_probeB (e : Env) : out_probeB e = (!((e 2) || (e 3))) := by
  have ok : ∀ (p0 p1 : Bool),
    (gate (gate (gate (gate (gate p0 true) true) (gate p1 true)) true) true) = (!(p0 || p1)) := by decide +kernel
  exact ok (e 2) (e 3)
theorem port_probeClock (e : Env) : out_probeClock e = (true) := by
  rfl
#print axioms node_direction
#print axioms node_t2
#print axioms reg_bit
#print axioms reg_w
#print axioms port_halt
end CA.Board
