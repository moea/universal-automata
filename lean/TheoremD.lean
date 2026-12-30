/-
Theorem D of the pattern occurrence paper. Twenty-six rules, and their exchanges, run Rule 110 forever, from every starting row.
Rule 81 is checked in Universal/Stripe81. The other 25 entries have one file each in Universal/D, with the patterns of data/rule110.json. The files were written by a program; Lean's kernel does all the runs itself.
The files import one another in two chains, so that no more than two are checked at a time: a run needs one to four gigabytes of memory.
-/
import Universal.Catalogue
import Universal.Stripe81.Two
import Universal.D.R3784
import Universal.D.R3808
import Universal.Blink
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace CA

/-- the numbers of the exchanged rules, as in the table of Theorem D -/
theorem exchange_numbers_D : rulesD.map (fun n => (Rule.ofNat n).exch.number) =
    [1887, 3787, 3785, 3525, 3953, 3441, 3921, 3409, 3777, 4076, 3564, 3948, 4012, 3500, 3884, 4044, 3532, 3916, 3980, 3468, 4068, 3556, 4004, 4036, 3524, 3972] := by decide

/-- a line of the table of Theorem D: rule, exchange, width and height of the block, steps per generation, and the numbers d, s, p, v of the readout -/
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

/-- Carry each certificate with the row that supplies its parameters. -/
structure CertifiedLine where
  line : Line
  exchange_eq : (Rule.ofNat line.rule).exch.number = line.exchange
  runs : RunsRule110With (Rule.ofNat line.rule) line.W line.H line.G line.d line.s line.p line.v

def certifiedD : List CertifiedLine := [
  ⟨⟨81, 1887, 64, 128, 516, 4, 0, 19, false⟩, by decide, Stripe.rule81⟩,
  ⟨⟨452, 3787, 190, 874, 1474, 199, -1, 9, false⟩, by decide, R452.runs⟩,
  ⟨⟨1476, 3785, 200, 1180, 1902, 199, -1, 11, false⟩, by decide, R1476.runs⟩,
  ⟨⟨1736, 3525, 200, 980, 1580, 199, -1, 9, true⟩, by decide, R1736.runs⟩,
  ⟨⟨1808, 3953, 170, 748, 1250, 199, -1, 8, true⟩, by decide, R1808.runs⟩,
  ⟨⟨1816, 3441, 170, 748, 1262, 199, -1, 8, true⟩, by decide, R1816.runs⟩,
  ⟨⟨1872, 3921, 170, 748, 1258, 199, -1, 8, true⟩, by decide, R1872.runs⟩,
  ⟨⟨1880, 3409, 170, 714, 1224, 199, -1, 8, true⟩, by decide, R1880.runs⟩,
  ⟨⟨1988, 3777, 170, 918, 1504, 199, -1, 9, false⟩, by decide, R1988.runs⟩,
  ⟨⟨3200, 4076, 180, 990, 1668, 199, 0, 9, true⟩, by decide, R3200.runs⟩,
  ⟨⟨3208, 3564, 200, 1240, 2010, 199, -1, 15, true⟩, by decide, R3208.runs⟩,
  ⟨⟨3216, 3948, 180, 900, 1462, 199, -1, 9, true⟩, by decide, R3216.runs⟩,
  ⟨⟨3232, 4012, 180, 918, 1512, 199, 0, 9, true⟩, by decide, R3232.runs⟩,
  ⟨⟨3240, 3500, 200, 1280, 2030, 199, 0, 10, true⟩, by decide, R3240.runs⟩,
  ⟨⟨3248, 3884, 220, 1078, 1712, 199, -1, 11, true⟩, by decide, R3248.runs⟩,
  ⟨⟨3264, 4044, 180, 882, 1446, 199, -1, 8, true⟩, by decide, R3264.runs⟩,
  ⟨⟨3272, 3532, 200, 1120, 1823, 14, 0, 10, true⟩, by decide, R3272.runs⟩,
  ⟨⟨3280, 3916, 200, 1200, 1902, 199, 0, 10, true⟩, by decide, R3280.runs⟩,
  ⟨⟨3296, 3980, 180, 846, 1408, 199, 0, 8, true⟩, by decide, R3296.runs⟩,
  ⟨⟨3304, 3468, 200, 1120, 1825, 199, 0, 10, true⟩, by decide, R3304.runs⟩,
  ⟨⟨3712, 4068, 180, 828, 1392, 199, 0, 8, true⟩, by decide, R3712.runs⟩,
  ⟨⟨3720, 3556, 180, 864, 1450, 199, -1, 8, true⟩, by decide, R3720.runs⟩,
  ⟨⟨3744, 4004, 180, 792, 1302, 199, -1, 8, true⟩, by decide, R3744.runs⟩,
  ⟨⟨3776, 4036, 180, 864, 1434, 199, 0, 8, true⟩, by decide, R3776.runs⟩,
  ⟨⟨3784, 3524, 200, 1180, 1952, 199, 0, 9, true⟩, by decide, R3784.runs⟩,
  ⟨⟨3808, 3972, 180, 792, 1322, 199, -1, 8, true⟩, by decide, R3808.runs⟩]

def tableD : List Line := certifiedD.map CertifiedLine.line

/-- **The Rule 110 readout table in the circuit supplement.** Every rule runs Rule 110 with the numbers of its line; so does its exchange, with v negated. -/
theorem table_D : ∀ e, e ∈ tableD → (Rule.ofNat e.rule).exch.number = e.exchange ∧
    RunsRule110With (Rule.ofNat e.rule) e.W e.H e.G e.d e.s e.p e.v ∧ RunsRule110With (Rule.ofNat e.rule).exch e.W e.H e.G e.d e.s e.p (!e.v) := by
  intro e h
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp h
  exact ⟨row.exchange_eq, row.runs, row.runs.exch⟩

theorem tableD_rules : tableD.map Line.rule = rulesD := rfl

/-- In the readout grid, nonnegative observation times correspond to k ≥ 0. -/
theorem tableD_delay : ∀ e ∈ tableD, e.d < e.G := by decide

/-- **Theorem D.** Forget the costs in the verified table. -/
theorem theorem_D : ∀ n, n ∈ rulesD → RunsRule110 (Rule.ofNat n) ∧ RunsRule110 (Rule.ofNat n).exch := by
  intro n hn
  rw [← tableD_rules, List.mem_map] at hn
  obtain ⟨e, he, rfl⟩ := hn
  obtain ⟨_, h, h'⟩ := table_D e he
  exact ⟨h.any, h'.any⟩

end CA

open Lean in
run_cmd do
  for name in [``CA.tableD_delay, ``CA.theorem_D, ``CA.table_D, ``CA.tableD_rules, ``CA.exchange_numbers_D] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    IO.println s!"{name} depends on {axioms}"
