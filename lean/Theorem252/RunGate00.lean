import Theorem252.Split
namespace CA.R252Tiles
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 5000000
set_option Elab.async false

theorem enter_gate0000 : ∀ h v, enter .gate false false false false h v = true := by decide +kernel
theorem leave_gate0000 : leave .gate false false false false = true := by decide +kernel
theorem run_gate0000 : ∀ h v, accepted .gate false false false false h v :=
  combine .gate false false false false enter_gate0000 leave_gate0000

theorem enter_gate0001 : ∀ h v, enter .gate false false false true h v = true := by decide +kernel
theorem leave_gate0001 : leave .gate false false false true = true := by decide +kernel
theorem run_gate0001 : ∀ h v, accepted .gate false false false true h v :=
  combine .gate false false false true enter_gate0001 leave_gate0001

theorem enter_gate0010 : ∀ h v, enter .gate false false true false h v = true := by decide +kernel
theorem leave_gate0010 : leave .gate false false true false = true := by decide +kernel
theorem run_gate0010 : ∀ h v, accepted .gate false false true false h v :=
  combine .gate false false true false enter_gate0010 leave_gate0010

theorem enter_gate0011 : ∀ h v, enter .gate false false true true h v = true := by decide +kernel
theorem leave_gate0011 : leave .gate false false true true = true := by decide +kernel
theorem run_gate0011 : ∀ h v, accepted .gate false false true true h v :=
  combine .gate false false true true enter_gate0011 leave_gate0011
end CA.R252Tiles
