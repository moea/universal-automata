import Theorem252.RunGate00
namespace CA.R252Tiles
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 5000000
set_option Elab.async false

theorem enter_pass0000 : ∀ h v, enter .pass false false false false h v = true := by decide +kernel
theorem leave_pass0000 : leave .pass false false false false = true := by decide +kernel
theorem run_pass0000 : ∀ h v, accepted .pass false false false false h v :=
  combine .pass false false false false enter_pass0000 leave_pass0000

theorem enter_pass0001 : ∀ h v, enter .pass false false false true h v = true := by decide +kernel
theorem leave_pass0001 : leave .pass false false false true = true := by decide +kernel
theorem run_pass0001 : ∀ h v, accepted .pass false false false true h v :=
  combine .pass false false false true enter_pass0001 leave_pass0001

theorem enter_pass0010 : ∀ h v, enter .pass false false true false h v = true := by decide +kernel
theorem leave_pass0010 : leave .pass false false true false = true := by decide +kernel
theorem run_pass0010 : ∀ h v, accepted .pass false false true false h v :=
  combine .pass false false true false enter_pass0010 leave_pass0010

theorem enter_pass0011 : ∀ h v, enter .pass false false true true h v = true := by decide +kernel
theorem leave_pass0011 : leave .pass false false true true = true := by decide +kernel
theorem run_pass0011 : ∀ h v, accepted .pass false false true true h v :=
  combine .pass false false true true enter_pass0011 leave_pass0011
end CA.R252Tiles
