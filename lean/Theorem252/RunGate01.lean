import Theorem252.RunPass00
namespace CA.R252Tiles
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 5000000
set_option Elab.async false

theorem enter_gate0100 : ∀ h v, enter .gate false true false false h v = true := by decide +kernel
theorem leave_gate0100 : leave .gate false true false false = true := by decide +kernel
theorem run_gate0100 : ∀ h v, accepted .gate false true false false h v :=
  combine .gate false true false false enter_gate0100 leave_gate0100

theorem enter_gate0101 : ∀ h v, enter .gate false true false true h v = true := by decide +kernel
theorem leave_gate0101 : leave .gate false true false true = true := by decide +kernel
theorem run_gate0101 : ∀ h v, accepted .gate false true false true h v :=
  combine .gate false true false true enter_gate0101 leave_gate0101

theorem enter_gate0110 : ∀ h v, enter .gate false true true false h v = true := by decide +kernel
theorem leave_gate0110 : leave .gate false true true false = true := by decide +kernel
theorem run_gate0110 : ∀ h v, accepted .gate false true true false h v :=
  combine .gate false true true false enter_gate0110 leave_gate0110

theorem enter_gate0111 : ∀ h v, enter .gate false true true true h v = true := by decide +kernel
theorem leave_gate0111 : leave .gate false true true true = true := by decide +kernel
theorem run_gate0111 : ∀ h v, accepted .gate false true true true h v :=
  combine .gate false true true true enter_gate0111 leave_gate0111
end CA.R252Tiles
