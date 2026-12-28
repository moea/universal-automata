import Theorem252.RunGate11
namespace CA.R252Tiles
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 5000000
set_option Elab.async false

theorem enter_pass1100 : ∀ h v, enter .pass true true false false h v = true := by decide +kernel
theorem leave_pass1100 : leave .pass true true false false = true := by decide +kernel
theorem run_pass1100 : ∀ h v, accepted .pass true true false false h v :=
  combine .pass true true false false enter_pass1100 leave_pass1100

theorem enter_pass1101 : ∀ h v, enter .pass true true false true h v = true := by decide +kernel
theorem leave_pass1101 : leave .pass true true false true = true := by decide +kernel
theorem run_pass1101 : ∀ h v, accepted .pass true true false true h v :=
  combine .pass true true false true enter_pass1101 leave_pass1101

theorem enter_pass1110 : ∀ h v, enter .pass true true true false h v = true := by decide +kernel
theorem leave_pass1110 : leave .pass true true true false = true := by decide +kernel
theorem run_pass1110 : ∀ h v, accepted .pass true true true false h v :=
  combine .pass true true true false enter_pass1110 leave_pass1110

theorem enter_pass1111 : ∀ h v, enter .pass true true true true h v = true := by decide +kernel
theorem leave_pass1111 : leave .pass true true true true = true := by decide +kernel
theorem run_pass1111 : ∀ h v, accepted .pass true true true true h v :=
  combine .pass true true true true enter_pass1111 leave_pass1111
end CA.R252Tiles
