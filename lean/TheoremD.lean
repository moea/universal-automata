/-
Theorem D of the paper: twenty-five rules, and their exchanges, run Rule 110 for ever, from every starting row.
One file for each rule in Universal/D, with the patterns of data/rule110.json. The files were written by a program; Lean's kernel does all the runs itself.
The files import one another in two chains, so that no more than two are checked at a time: a run needs one to four gigabytes of memory.
-/
import Universal.D.R3784
import Universal.D.R3808
import Universal.Blink
namespace CA

def rulesD : List Nat := [452, 1476, 1736, 1808, 1816, 1872, 1880, 1988, 3200, 3208, 3216, 3232, 3240, 3248, 3264, 3272, 3280, 3296, 3304, 3712, 3720, 3744, 3776, 3784, 3808]

/-- **Theorem D.** -/
theorem theorem_D : ∀ n, n ∈ rulesD → RunsRule110 (Rule.ofNat n) ∧ RunsRule110 (Rule.ofNat n).exch := by
  intro n h
  have key : RunsRule110 (Rule.ofNat n) := by
    simp only [rulesD, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
    · exact R452.runs
    · exact R1476.runs
    · exact R1736.runs
    · exact R1808.runs
    · exact R1816.runs
    · exact R1872.runs
    · exact R1880.runs
    · exact R1988.runs
    · exact R3200.runs
    · exact R3208.runs
    · exact R3216.runs
    · exact R3232.runs
    · exact R3240.runs
    · exact R3248.runs
    · exact R3264.runs
    · exact R3272.runs
    · exact R3280.runs
    · exact R3296.runs
    · exact R3304.runs
    · exact R3712.runs
    · exact R3720.runs
    · exact R3744.runs
    · exact R3776.runs
    · exact R3784.runs
    · exact R3808.runs
  exact ⟨key, key.exch⟩

/-- the numbers of the exchanged rules, as in the table of Section 9 -/
theorem exchange_numbers_D : rulesD.map (fun n => (Rule.ofNat n).exch.number) =
    [3787, 3785, 3525, 3953, 3441, 3921, 3409, 3777, 4076, 3564, 3948, 4012, 3500, 3884, 4044, 3532, 3916, 3980, 3468, 4068, 3556, 4004, 4036, 3524, 3972] := by decide

#print axioms theorem_D
end CA
