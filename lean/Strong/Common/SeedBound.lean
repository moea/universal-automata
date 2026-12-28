import GateGuard
import HSignalChain

/-! Every span starts after time zero. All of its trip regions
fit inside the given diamond. -/
namespace CA.Gate.Node.System.Start
open CA.Fabric CA.Fabric.Path CA.Fabric.Path.Table
set_option maxRecDepth 28000
set_option maxHeartbeats 0

def fits (b : Guard.Box) := decide
  (-(2^160) ≤ b.l ∧ b.r ≤ 2^160 ∧ -(2^160) ≤ b.b ∧ b.t ≤ 2^160)

def inside (a : Anchor) : List Code → Bool
  | [] => true
  | c::cs => fits (Guard.region a c) && inside (advance a c) cs

def test (s : Span) := decide (0 < s.start.g) && inside s.start s.code

/-- Check each piece independently so the kernel evaluates one chunk at a time. -/
private theorem pieces_ok : ∀ w ∈ Table.pieces, w.all test = true := by
  simp only [Table.pieces, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem drawing (s : Span) (h : s ∈ Table.rows) : 0 < s.start.g ∧ inside s.start s.code = true := by
  obtain ⟨w, hw, hs⟩ := List.mem_flatten.mp h
  have ht := List.all_eq_true.mp (pieces_ok w hw) s hs
  simpa only [test, Bool.and_eq_true, decide_eq_true_eq] using ht

#print axioms drawing
end CA.Gate.Node.System.Start
