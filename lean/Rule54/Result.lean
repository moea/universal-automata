import Program

namespace Detector
open Rule54 Rule54Lean SourceMachine U15Universal CA CA.Strip54

/-- The elementary update in this project agrees with the upstream convention. -/
theorem same (t : Nat) (x : Row) : iter step54 t x = steps t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [iter, ih, Nat.add_comm, steps_add]
    rfl

def three (x : Row) (a : Int) :=
  x a = false ∧ x (a+33554430) = false ∧ x (a+33594414) = false

theorem elementary (x : BRow) (j : Int) :
    test x j ↔ three (ungroup x) (4*origin j+3) := by
  have h (i : Int) (k : Int) (lo : 0 ≤ k) (hi : k < 4) :
      ungroup x (4*i+k) = (x i).getLsbD (3-k.toNat) := by
    rw [ungroup, show (4*i+k)/4=i by omega, show (4*i+k)%4=k by omega]
  unfold three
  rw [show 4*origin j+3+33554430 = 4*mid j+1 by unfold mid; omega,
      show 4*origin j+3+33594414 = 4*(mid j+9996)+1 by unfold mid; omega,
      h _ _ (by decide) (by decide),h _ _ (by decide) (by decide),h _ _ (by decide) (by decide)]
  rfl

def plane (b : Bank) (r : Nat) (u : List Bool) : Config Bool :=
  encode r (Layout.bit b.cycle u)

def sampled (b : Bank) (r : Nat) (u : List Bool) :=
  ∃ (t : Nat) (j : Int),
    three (fun i => iter (Rule.ofNat r).ca.step (4*t) (plane b r u) i 0)
      (4*origin (b.slot j)+3)

theorem lift_test (b : Bank) {r : Nat} (hr : r ∈ rules) (u : List Bool) :
    sampled b r u ↔ ∃ t j, test (b.orbit u t) (b.slot j) := by
  unfold sampled plane Bank.orbit Layout.bit
  simp only [readout r hr, same, steps_ungroup, elementary]

/-- Conditional result. The observation is a fixed grid of three dead
cells. Geometry supplies the remaining physical trajectory obligations. -/
theorem strip_halting (b : Bank) {r : Nat} (hr : r ∈ rules)
    {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape)
    (geom : b.Geometry (input M z)) :
    (∃ k, Tag.StopsIn (sourceStep M) k z) ↔ sampled b r (input M z) :=
  (halting_iff M z).trans ((b.detect geom).trans (lift_test b hr _).symm)

/-- One uniform hypothesis suffices for all nine rules and all machines. -/
theorem nine (h : ∀ {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape),
    Program.bank.Geometry (input M z)) :
    ∀ r ∈ rules, ∀ {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape),
      (∃ k, Tag.StopsIn (sourceStep M) k z) ↔ sampled Program.bank r (input M z) :=
  fun _ hr _ M z => strip_halting Program.bank hr M z (h M z)

#print axioms nine
#print axioms strip_halting
#print axioms Bank.tails
end Detector
