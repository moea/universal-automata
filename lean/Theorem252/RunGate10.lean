import Theorem252.RunPass01
namespace CA.R252Tiles
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 5000000
set_option Elab.async false

theorem enter_gate1000 : ∀ h v, enter .gate true false false false h v = true := by decide +kernel
theorem leave_gate1000 : leave .gate true false false false = true := by decide +kernel
theorem run_gate1000 : ∀ h v, accepted .gate true false false false h v :=
  combine .gate true false false false enter_gate1000 leave_gate1000

theorem enter_gate1001 : ∀ h v, enter .gate true false false true h v = true := by decide +kernel
theorem leave_gate1001 : leave .gate true false false true = true := by decide +kernel
theorem run_gate1001 : ∀ h v, accepted .gate true false false true h v :=
  combine .gate true false false true enter_gate1001 leave_gate1001

theorem enter_gate1010 : ∀ h v, enter .gate true false true false h v = true := by decide +kernel
theorem leave_gate1010 : leave .gate true false true false = true := by decide +kernel
theorem run_gate1010 : ∀ h v, accepted .gate true false true false h v :=
  combine .gate true false true false enter_gate1010 leave_gate1010

theorem enter_gate1011 : ∀ h v, enter .gate true false true true h v = true := by decide +kernel
theorem leave_gate1011 : leave .gate true false true true = true := by decide +kernel
theorem run_gate1011 : ∀ h v, accepted .gate true false true true h v :=
  combine .gate true false true true enter_gate1011 leave_gate1011
end CA.R252Tiles
