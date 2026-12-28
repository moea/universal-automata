import Theorem252.RunPass10
namespace CA.R252Tiles
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 5000000
set_option Elab.async false

theorem enter_gate1100 : ∀ h v, enter .gate true true false false h v = true := by decide +kernel
theorem leave_gate1100 : leave .gate true true false false = true := by decide +kernel
theorem run_gate1100 : ∀ h v, accepted .gate true true false false h v :=
  combine .gate true true false false enter_gate1100 leave_gate1100

theorem enter_gate1101 : ∀ h v, enter .gate true true false true h v = true := by decide +kernel
theorem leave_gate1101 : leave .gate true true false true = true := by decide +kernel
theorem run_gate1101 : ∀ h v, accepted .gate true true false true h v :=
  combine .gate true true false true enter_gate1101 leave_gate1101

theorem enter_gate1110 : ∀ h v, enter .gate true true true false h v = true := by decide +kernel
theorem leave_gate1110 : leave .gate true true true false = true := by decide +kernel
theorem run_gate1110 : ∀ h v, accepted .gate true true true false h v :=
  combine .gate true true true false enter_gate1110 leave_gate1110

theorem enter_gate1111 : ∀ h v, enter .gate true true true true h v = true := by decide +kernel
theorem leave_gate1111 : leave .gate true true true true = true := by decide +kernel
theorem run_gate1111 : ∀ h v, accepted .gate true true true true h v :=
  combine .gate true true true true enter_gate1111 leave_gate1111
end CA.R252Tiles
