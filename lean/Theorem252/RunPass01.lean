import Theorem252.RunGate01
namespace CA.R252Tiles
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 5000000
set_option Elab.async false

theorem enter_pass0100 : ∀ h v, enter .pass false true false false h v = true := by decide +kernel
theorem leave_pass0100 : leave .pass false true false false = true := by decide +kernel
theorem run_pass0100 : ∀ h v, accepted .pass false true false false h v :=
  combine .pass false true false false enter_pass0100 leave_pass0100

theorem enter_pass0101 : ∀ h v, enter .pass false true false true h v = true := by decide +kernel
theorem leave_pass0101 : leave .pass false true false true = true := by decide +kernel
theorem run_pass0101 : ∀ h v, accepted .pass false true false true h v :=
  combine .pass false true false true enter_pass0101 leave_pass0101

theorem enter_pass0110 : ∀ h v, enter .pass false true true false h v = true := by decide +kernel
theorem leave_pass0110 : leave .pass false true true false = true := by decide +kernel
theorem run_pass0110 : ∀ h v, accepted .pass false true true false h v :=
  combine .pass false true true false enter_pass0110 leave_pass0110

theorem enter_pass0111 : ∀ h v, enter .pass false true true true h v = true := by decide +kernel
theorem leave_pass0111 : leave .pass false true true true = true := by decide +kernel
theorem run_pass0111 : ∀ h v, accepted .pass false true true true h v :=
  combine .pass false true true true enter_pass0111 leave_pass0111
end CA.R252Tiles
