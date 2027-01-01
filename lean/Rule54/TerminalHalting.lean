import TerminalOrbit
import Rule54Native

/-! The halting word for a program whose appendant at phase 98 is that of
the letter 4. This module is compiled only in the replays of such programs
(variants.py), because the condition on the program fails for the original. -/
namespace Detector.Terminal
open Rule54 Rule54Lean Program

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Phase 98 is the only one whose appendant begins with 00001. -/
theorem marked : Marked := by
  have all : (List.range 396).all (fun p =>
      marks 8 (Encounters.program p).dropLast == if p = 98 then 1 else 0) = true := by
    decide +kernel
  exact fun p hp => eq_of_beq (List.all_eq_true.mp all p (List.mem_range.mpr hp))

/-- The word, or any of its prefixes with at least 285 cells, occurs if and
only if there is a signal. If there is one, it occurs exactly once. -/
theorem decides {halts : Prop} (x : SourceMachine.State) (tape : SourceMachine.Tape)
    (iff : halts ↔ ∃ j, signal (Bank.pop (Stations.seed x tape) j))
    (one : ∃ i, ∀ j, signal (Bank.pop (Stations.seed x tape) j) → j = i)
    (m : Nat) (lo : 285 ≤ m) (hi : m ≤ 304) :
    (halts ↔ ∃ (t : Nat) (X : Int), ∀ j : Nat, j < m →
      steps t (Stations.bit x tape) (X+j) = cellAt j) ∧
    (halts → ∃ (t : Nat) (X : Int), 4 ∣ t ∧ 4 ∣ X ∧ ∀ (t' : Nat) (X' : Int),
      (∀ j : Nat, j < m → steps t' (Stations.bit x tape) (X'+j) = cellAt j) ↔ t' = t ∧ X' = X) := by
  have T := NativeReplay.all_collisions.1
  have W := NativeReplay.all_collisions.2
  have row : Stations.bit x tape = Layout.bit bank.cycle (Stations.seed x tape) := rfl
  rw [row]
  obtain ⟨i,only⟩ := one
  have early {t : Nat} {X : Int} (h : ∀ j : Nat, j < m →
      steps t (Layout.bit bank.cycle (Stations.seed x tape)) (X+j) = cellAt j) :
      Begins (steps t (Layout.bit bank.cycle (Stations.seed x tape))) X :=
    fun j hj => h j (by omega)
  have there (h : halts) := complete marked T W x tape (iff.mp h)
  refine ⟨⟨fun h => ?_,fun ⟨t,X,h⟩ => iff.mpr (sound marked T W x tape ⟨t,X,early h⟩)⟩,fun h => ?_⟩
  · obtain ⟨t,X,o⟩ := there h
    exact ⟨_,_,fun j hj => o ⟨j,by omega⟩⟩
  · obtain ⟨t,X,o⟩ := there h
    refine ⟨4*t,4*X,⟨t,rfl⟩,⟨X,rfl⟩,fun t' X' => ⟨fun h' => ?_,?_⟩⟩
    · exact unique marked T W x tape (fun a b ha hb => (only a ha).trans (only b hb).symm)
        (early h') o.begins
    · rintro ⟨rfl,rfl⟩
      exact fun j hj => o ⟨j,by omega⟩

end Detector.Terminal
