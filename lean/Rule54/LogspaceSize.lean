import LogspaceSignal

/-! Explicit size bound for the compact binary queue. The simulation
uses a fixed source machine, so its unary left counter contributes a
constant independent of the initial state and both input tape rays. -/
namespace Detector.Loader
open Rule54Lean SourceMachine U15Universal UniversalCheckpoint

/-- The interpreter program occupies the left side in reverse order. -/
def machineLeft {n : Nat} (M : Tag.Machine (Fin n)) : List Bool :=
  let prog := U15Layout.code (U15BiTag.entries alphabet (controls n) (Clockwise.program M))
  (U15Layout.haltCode ++ U15Index.virgin prog ++ [true]).reverse

theorem left_fixed {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    (initialTape M z).left = machineLeft M := by
  simp only [initialTape,U15Index.F,machineLeft]

set_option maxRecDepth 3000 in
private theorem encoded_length (w : List Weighted.Letter) :
    (Weighted.encode (Weighted.seed w)).length = 198*w.length + 1188 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : (Weighted.bits (.real a)).length = 198 := by
      simp [Weighted.bits]; omega
    simp only [Weighted.encode,Weighted.seed,List.map_cons,List.cons_append,List.flatMap_cons,
      List.length_append,List.length_cons] at *
    omega

/-- Include all protective padding in the count. -/
theorem compact_length (t : Tape) (m : Nat) :
    (compact t m).length = 792 * 2^m + 396 * bits t.left + 2376 := by
  rw [compact,encoded_length,planned_length]
  omega

/-- For each fixed machine the binary queue grows by at most a linear
function of the number of source cells outside the scanned cell. -/
theorem compact_linear {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    let t := initialTape M z
    (compact t (width t)).length ≤
      76032 * (z.2.left.length + z.2.right.length) +
        (396 * bits (machineLeft M) + 760320*n + 123552) := by
  rcases z with ⟨i,t⟩
  dsimp only
  rw [compact_length,left_fixed]
  have h := width_bound (initialTape M (i,t))
  have r := tape_upper M i t
  omega

#print axioms left_fixed
#print axioms compact_length
#print axioms compact_linear
end Detector.Loader
