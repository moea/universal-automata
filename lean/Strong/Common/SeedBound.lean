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

theorem piece_ok0 : piece0.all test = true := by decide +kernel
theorem piece_ok1 : piece1.all test = true := by decide +kernel
theorem piece_ok2 : piece2.all test = true := by decide +kernel
theorem piece_ok3 : piece3.all test = true := by decide +kernel
theorem piece_ok4 : piece4.all test = true := by decide +kernel
theorem piece_ok5 : piece5.all test = true := by decide +kernel
theorem piece_ok6 : piece6.all test = true := by decide +kernel
theorem piece_ok7 : piece7.all test = true := by decide +kernel
theorem piece_ok8 : piece8.all test = true := by decide +kernel
theorem piece_ok9 : piece9.all test = true := by decide +kernel
theorem piece_ok10 : piece10.all test = true := by decide +kernel
theorem piece_ok11 : piece11.all test = true := by decide +kernel
theorem piece_ok12 : piece12.all test = true := by decide +kernel
theorem piece_ok13 : piece13.all test = true := by decide +kernel
theorem piece_ok14 : piece14.all test = true := by decide +kernel
theorem piece_ok15 : piece15.all test = true := by decide +kernel
theorem piece_ok16 : piece16.all test = true := by decide +kernel
theorem piece_ok17 : piece17.all test = true := by decide +kernel
theorem piece_ok18 : piece18.all test = true := by decide +kernel
theorem piece_ok19 : piece19.all test = true := by decide +kernel
theorem piece_ok20 : piece20.all test = true := by decide +kernel
theorem piece_ok21 : piece21.all test = true := by decide +kernel
theorem piece_ok22 : piece22.all test = true := by decide +kernel
theorem piece_ok23 : piece23.all test = true := by decide +kernel
theorem piece_ok24 : piece24.all test = true := by decide +kernel
theorem piece_ok25 : piece25.all test = true := by decide +kernel
theorem piece_ok26 : piece26.all test = true := by decide +kernel
theorem piece_ok27 : piece27.all test = true := by decide +kernel
theorem piece_ok28 : piece28.all test = true := by decide +kernel
theorem piece_ok29 : piece29.all test = true := by decide +kernel
theorem piece_ok30 : piece30.all test = true := by decide +kernel
theorem piece_ok31 : piece31.all test = true := by decide +kernel
theorem piece_ok32 : piece32.all test = true := by decide +kernel
theorem piece_ok33 : piece33.all test = true := by decide +kernel
theorem piece_ok34 : piece34.all test = true := by decide +kernel
theorem piece_ok35 : piece35.all test = true := by decide +kernel
theorem piece_ok36 : piece36.all test = true := by decide +kernel
theorem piece_ok37 : piece37.all test = true := by decide +kernel
theorem piece_ok38 : piece38.all test = true := by decide +kernel
theorem piece_ok39 : piece39.all test = true := by decide +kernel
theorem piece_ok40 : piece40.all test = true := by decide +kernel
theorem piece_ok41 : piece41.all test = true := by decide +kernel
theorem piece_ok42 : piece42.all test = true := by decide +kernel
theorem piece_ok43 : piece43.all test = true := by decide +kernel
theorem piece_ok44 : piece44.all test = true := by decide +kernel
theorem piece_ok45 : piece45.all test = true := by decide +kernel
theorem piece_ok46 : piece46.all test = true := by decide +kernel
theorem piece_ok47 : piece47.all test = true := by decide +kernel
theorem piece_ok48 : piece48.all test = true := by decide +kernel
theorem piece_ok49 : piece49.all test = true := by decide +kernel
theorem piece_ok50 : piece50.all test = true := by decide +kernel
theorem piece_ok51 : piece51.all test = true := by decide +kernel
theorem piece_ok52 : piece52.all test = true := by decide +kernel
theorem piece_ok53 : piece53.all test = true := by decide +kernel
theorem piece_ok54 : piece54.all test = true := by decide +kernel
theorem piece_ok55 : piece55.all test = true := by decide +kernel
theorem piece_ok56 : piece56.all test = true := by decide +kernel
theorem piece_ok57 : piece57.all test = true := by decide +kernel
theorem piece_ok58 : piece58.all test = true := by decide +kernel
theorem piece_ok59 : piece59.all test = true := by decide +kernel
theorem piece_ok60 : piece60.all test = true := by decide +kernel
theorem piece_ok61 : piece61.all test = true := by decide +kernel
theorem piece_ok62 : piece62.all test = true := by decide +kernel
theorem piece_ok63 : piece63.all test = true := by decide +kernel
theorem piece_ok64 : piece64.all test = true := by decide +kernel
theorem piece_ok65 : piece65.all test = true := by decide +kernel

theorem drawing (s : Span) (h : s ∈ Table.rows) : 0 < s.start.g ∧ inside s.start s.code = true := by
  suffices test s = true by simpa only [test,Bool.and_eq_true,decide_eq_true_eq] using this
  obtain ⟨w,hw,h⟩ := List.mem_flatten.mp h
  suffices w.all test = true from List.all_eq_true.mp this s h
  simp only [Table.pieces,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|hw
  · exact piece_ok0
  rcases hw with rfl|hw
  · exact piece_ok1
  rcases hw with rfl|hw
  · exact piece_ok2
  rcases hw with rfl|hw
  · exact piece_ok3
  rcases hw with rfl|hw
  · exact piece_ok4
  rcases hw with rfl|hw
  · exact piece_ok5
  rcases hw with rfl|hw
  · exact piece_ok6
  rcases hw with rfl|hw
  · exact piece_ok7
  rcases hw with rfl|hw
  · exact piece_ok8
  rcases hw with rfl|hw
  · exact piece_ok9
  rcases hw with rfl|hw
  · exact piece_ok10
  rcases hw with rfl|hw
  · exact piece_ok11
  rcases hw with rfl|hw
  · exact piece_ok12
  rcases hw with rfl|hw
  · exact piece_ok13
  rcases hw with rfl|hw
  · exact piece_ok14
  rcases hw with rfl|hw
  · exact piece_ok15
  rcases hw with rfl|hw
  · exact piece_ok16
  rcases hw with rfl|hw
  · exact piece_ok17
  rcases hw with rfl|hw
  · exact piece_ok18
  rcases hw with rfl|hw
  · exact piece_ok19
  rcases hw with rfl|hw
  · exact piece_ok20
  rcases hw with rfl|hw
  · exact piece_ok21
  rcases hw with rfl|hw
  · exact piece_ok22
  rcases hw with rfl|hw
  · exact piece_ok23
  rcases hw with rfl|hw
  · exact piece_ok24
  rcases hw with rfl|hw
  · exact piece_ok25
  rcases hw with rfl|hw
  · exact piece_ok26
  rcases hw with rfl|hw
  · exact piece_ok27
  rcases hw with rfl|hw
  · exact piece_ok28
  rcases hw with rfl|hw
  · exact piece_ok29
  rcases hw with rfl|hw
  · exact piece_ok30
  rcases hw with rfl|hw
  · exact piece_ok31
  rcases hw with rfl|hw
  · exact piece_ok32
  rcases hw with rfl|hw
  · exact piece_ok33
  rcases hw with rfl|hw
  · exact piece_ok34
  rcases hw with rfl|hw
  · exact piece_ok35
  rcases hw with rfl|hw
  · exact piece_ok36
  rcases hw with rfl|hw
  · exact piece_ok37
  rcases hw with rfl|hw
  · exact piece_ok38
  rcases hw with rfl|hw
  · exact piece_ok39
  rcases hw with rfl|hw
  · exact piece_ok40
  rcases hw with rfl|hw
  · exact piece_ok41
  rcases hw with rfl|hw
  · exact piece_ok42
  rcases hw with rfl|hw
  · exact piece_ok43
  rcases hw with rfl|hw
  · exact piece_ok44
  rcases hw with rfl|hw
  · exact piece_ok45
  rcases hw with rfl|hw
  · exact piece_ok46
  rcases hw with rfl|hw
  · exact piece_ok47
  rcases hw with rfl|hw
  · exact piece_ok48
  rcases hw with rfl|hw
  · exact piece_ok49
  rcases hw with rfl|hw
  · exact piece_ok50
  rcases hw with rfl|hw
  · exact piece_ok51
  rcases hw with rfl|hw
  · exact piece_ok52
  rcases hw with rfl|hw
  · exact piece_ok53
  rcases hw with rfl|hw
  · exact piece_ok54
  rcases hw with rfl|hw
  · exact piece_ok55
  rcases hw with rfl|hw
  · exact piece_ok56
  rcases hw with rfl|hw
  · exact piece_ok57
  rcases hw with rfl|hw
  · exact piece_ok58
  rcases hw with rfl|hw
  · exact piece_ok59
  rcases hw with rfl|hw
  · exact piece_ok60
  rcases hw with rfl|hw
  · exact piece_ok61
  rcases hw with rfl|hw
  · exact piece_ok62
  rcases hw with rfl|hw
  · exact piece_ok63
  rcases hw with rfl|hw
  · exact piece_ok64
  rw [hw]; exact piece_ok65

#print axioms drawing
end CA.Gate.Node.System.Start
