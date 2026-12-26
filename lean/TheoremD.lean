/-
Theorem D of the paper: twenty-five rules, and their exchanges, run Rule 110 forever, from every starting row.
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
    · exact R452.runs.any
    · exact R1476.runs.any
    · exact R1736.runs.any
    · exact R1808.runs.any
    · exact R1816.runs.any
    · exact R1872.runs.any
    · exact R1880.runs.any
    · exact R1988.runs.any
    · exact R3200.runs.any
    · exact R3208.runs.any
    · exact R3216.runs.any
    · exact R3232.runs.any
    · exact R3240.runs.any
    · exact R3248.runs.any
    · exact R3264.runs.any
    · exact R3272.runs.any
    · exact R3280.runs.any
    · exact R3296.runs.any
    · exact R3304.runs.any
    · exact R3712.runs.any
    · exact R3720.runs.any
    · exact R3744.runs.any
    · exact R3776.runs.any
    · exact R3784.runs.any
    · exact R3808.runs.any
  exact ⟨key, key.exch⟩

/-- the numbers of the exchanged rules, as in the table of Section 9 -/
theorem exchange_numbers_D : rulesD.map (fun n => (Rule.ofNat n).exch.number) =
    [3787, 3785, 3525, 3953, 3441, 3921, 3409, 3777, 4076, 3564, 3948, 4012, 3500, 3884, 4044, 3532, 3916, 3980, 3468, 4068, 3556, 4004, 4036, 3524, 3972] := by decide

/-- a line of the table of Section 9: rule, exchange, width and height of the block, steps per generation, and the numbers d, s, p, v of the readout -/
structure Line where
  rule : Nat
  exchange : Nat
  W : Nat
  H : Nat
  G : Nat
  d : Nat
  s : Int
  p : Nat
  v : Bool

def tableD : List Line := [
  ⟨452, 3787, 190, 874, 1474, 199, -1, 9, false⟩,
  ⟨1476, 3785, 200, 1180, 1902, 199, -1, 11, false⟩,
  ⟨1736, 3525, 200, 980, 1580, 199, -1, 9, true⟩,
  ⟨1808, 3953, 170, 748, 1250, 199, -1, 8, true⟩,
  ⟨1816, 3441, 170, 748, 1262, 199, -1, 8, true⟩,
  ⟨1872, 3921, 170, 748, 1258, 199, -1, 8, true⟩,
  ⟨1880, 3409, 170, 714, 1224, 199, -1, 8, true⟩,
  ⟨1988, 3777, 170, 918, 1504, 199, -1, 9, false⟩,
  ⟨3200, 4076, 180, 990, 1668, 199, 0, 9, true⟩,
  ⟨3208, 3564, 200, 1240, 2010, 199, -1, 15, true⟩,
  ⟨3216, 3948, 180, 900, 1462, 199, -1, 9, true⟩,
  ⟨3232, 4012, 180, 918, 1512, 199, 0, 9, true⟩,
  ⟨3240, 3500, 200, 1280, 2030, 199, 0, 10, true⟩,
  ⟨3248, 3884, 220, 1078, 1712, 199, -1, 11, true⟩,
  ⟨3264, 4044, 180, 882, 1446, 199, -1, 8, true⟩,
  ⟨3272, 3532, 200, 1120, 1823, 14, 0, 10, true⟩,
  ⟨3280, 3916, 200, 1200, 1902, 199, 0, 10, true⟩,
  ⟨3296, 3980, 180, 846, 1408, 199, 0, 8, true⟩,
  ⟨3304, 3468, 200, 1120, 1825, 199, 0, 10, true⟩,
  ⟨3712, 4068, 180, 828, 1392, 199, 0, 8, true⟩,
  ⟨3720, 3556, 180, 864, 1450, 199, -1, 8, true⟩,
  ⟨3744, 4004, 180, 792, 1302, 199, -1, 8, true⟩,
  ⟨3776, 4036, 180, 864, 1434, 199, 0, 8, true⟩,
  ⟨3784, 3524, 200, 1180, 1952, 199, 0, 9, true⟩,
  ⟨3808, 3972, 180, 792, 1322, 199, -1, 8, true⟩]

/-- **The table of Section 9.** Every rule runs Rule 110 with the numbers of its line; so does its exchange, with v negated. -/
theorem table_D : ∀ e, e ∈ tableD → (Rule.ofNat e.rule).exch.number = e.exchange ∧
    RunsRule110With (Rule.ofNat e.rule) e.W e.H e.G e.d e.s e.p e.v ∧ RunsRule110With (Rule.ofNat e.rule).exch e.W e.H e.G e.d e.s e.p (!e.v) := by
  intro e h
  simp only [tableD, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact ⟨by decide, R452.runs, R452.runs.exch⟩
  · exact ⟨by decide, R1476.runs, R1476.runs.exch⟩
  · exact ⟨by decide, R1736.runs, R1736.runs.exch⟩
  · exact ⟨by decide, R1808.runs, R1808.runs.exch⟩
  · exact ⟨by decide, R1816.runs, R1816.runs.exch⟩
  · exact ⟨by decide, R1872.runs, R1872.runs.exch⟩
  · exact ⟨by decide, R1880.runs, R1880.runs.exch⟩
  · exact ⟨by decide, R1988.runs, R1988.runs.exch⟩
  · exact ⟨by decide, R3200.runs, R3200.runs.exch⟩
  · exact ⟨by decide, R3208.runs, R3208.runs.exch⟩
  · exact ⟨by decide, R3216.runs, R3216.runs.exch⟩
  · exact ⟨by decide, R3232.runs, R3232.runs.exch⟩
  · exact ⟨by decide, R3240.runs, R3240.runs.exch⟩
  · exact ⟨by decide, R3248.runs, R3248.runs.exch⟩
  · exact ⟨by decide, R3264.runs, R3264.runs.exch⟩
  · exact ⟨by decide, R3272.runs, R3272.runs.exch⟩
  · exact ⟨by decide, R3280.runs, R3280.runs.exch⟩
  · exact ⟨by decide, R3296.runs, R3296.runs.exch⟩
  · exact ⟨by decide, R3304.runs, R3304.runs.exch⟩
  · exact ⟨by decide, R3712.runs, R3712.runs.exch⟩
  · exact ⟨by decide, R3720.runs, R3720.runs.exch⟩
  · exact ⟨by decide, R3744.runs, R3744.runs.exch⟩
  · exact ⟨by decide, R3776.runs, R3776.runs.exch⟩
  · exact ⟨by decide, R3784.runs, R3784.runs.exch⟩
  · exact ⟨by decide, R3808.runs, R3808.runs.exch⟩

theorem tableD_rules : tableD.map Line.rule = rulesD := rfl

#print axioms theorem_D
#print axioms table_D
end CA
