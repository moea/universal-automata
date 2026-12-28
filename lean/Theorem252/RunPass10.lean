import Theorem252.RunGate10
namespace CA.R252Tiles
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 5000000
set_option Elab.async false

theorem enter_pass1000 : ∀ h v, enter .pass true false false false h v = true := by decide +kernel
theorem leave_pass1000 : leave .pass true false false false = true := by decide +kernel
theorem run_pass1000 : ∀ h v, accepted .pass true false false false h v :=
  combine .pass true false false false enter_pass1000 leave_pass1000

theorem enter_pass1001 : ∀ h v, enter .pass true false false true h v = true := by decide +kernel
theorem leave_pass1001 : leave .pass true false false true = true := by decide +kernel
theorem run_pass1001 : ∀ h v, accepted .pass true false false true h v :=
  combine .pass true false false true enter_pass1001 leave_pass1001

theorem enter_pass1010 : ∀ h v, enter .pass true false true false h v = true := by decide +kernel
theorem leave_pass1010 : leave .pass true false true false = true := by decide +kernel
theorem run_pass1010 : ∀ h v, accepted .pass true false true false h v :=
  combine .pass true false true false enter_pass1010 leave_pass1010

theorem enter_pass1011 : ∀ h v, enter .pass true false true true h v = true := by decide +kernel
theorem leave_pass1011 : leave .pass true false true true = true := by decide +kernel
theorem run_pass1011 : ∀ h v, accepted .pass true false true true h v :=
  combine .pass true false true true enter_pass1011 leave_pass1011
end CA.R252Tiles
