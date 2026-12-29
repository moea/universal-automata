import FreeWord
import Complete

/-! Halting by a fixed word at any translate and elementary time.
The 19 specified bits suffice. The stronger positive direction gives
prescribed values even at all positions between them. -/
namespace Detector.Unrestricted
open Rule54 Rule54Lean Manifest Program U15Universal SourceMachine

private theorem grouped (u : List Bool) (t : Nat) :
    group (steps (4*t) (Layout.bit bank.cycle u)) = bank.orbit u t := by
  rw [Layout.bit, steps_ungroup, group_ungroup]; rfl

theorem sound {u : List Bool} (g : bank.Geometry u) {t : Nat} {X : Int}
    (h : Match (steps t (Layout.bit bank.cycle u)) X) : ∃ n, signal (Bank.pop u n) := by
  let a := Layout.bit bank.cycle u
  let k := t / 4
  let s := t % 4
  have ht : t = 4*k+s := by dsimp [k,s]; omega
  have small : s < 4 := by dsimp [s]; omega
  have e : steps t a = steps s (ungroup (bank.orbit u k)) := by
    rw [←grouped,ungroup_group,←steps_add,←ht]
  change Match (steps t a) X at h
  rcases clock (g.cover k) small (e ▸ h) with ⟨s0,x⟩|⟨s2,x⟩
  · have hit := onTime (q:=X/4) h (by omega)
    rw [show t=4*k by omega,grouped] at hit
    exact soundGrouped (g.cover k) hit
  · have hit := twoLater (q:=X/4+1) h (by omega)
    rw [←steps_add,show t+2=4*(k+1) by omega,grouped] at hit
    exact soundGrouped (g.cover (k+1)) hit

theorem complete {u : List Bool} (g : bank.Geometry u) (hit : ∃ i, signal (Bank.pop u i)) :
    ∃ (t : Nat) (X : Int), ∀ i : Int, lo-1 ≤ i → i ≤ hi+1 →
      steps (4*t) (Layout.bit bank.cycle u) (4*X+i) = word i := by
  obtain ⟨t,X,h⟩ := displays g hit
  exact ⟨t,X,by rw [Layout.bit,steps_ungroup]; exact h⟩

/-- The first and last positions are both specified. -/
abbrev length : Nat := 7114177158185
theorem width : hi-lo+1 = (length:Int) := by decide

/-- A single contiguous binary word, independent of the machine. -/
def target (i : Fin length) : Bool := word (lo+i.val)

theorem occurs (r : Row) :
    (∃ X : Int, ∀ i : Int, lo ≤ i → i ≤ hi → r (X+i) = word i) ↔
    ∃ Y : Int, ∀ i : Fin length, r (Y+i.val) = target i := by
  have n := width
  constructor
  · rintro ⟨X,h⟩
    refine ⟨X+lo, fun i => ?_⟩
    rw [Int.add_assoc]
    exact h _ (by omega) (by omega)
  · rintro ⟨Y,h⟩
    refine ⟨Y-lo, fun i l u => ?_⟩
    have e := h ⟨(i-lo).toNat,by omega⟩
    change r (Y+((i-lo).toNat:Int)) = word (lo+((i-lo).toNat:Int)) at e
    rw [show Y+((i-lo).toNat:Int)=Y-lo+i by omega,
        show lo+((i-lo).toNat:Int)=i by omega] at e
    exact e

variable {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape)

/-- Every observer hit is at an elementary time. There is no grid filter. -/
theorem sparse :
    (∃ k, Tag.StopsIn (sourceStep M) k z) ↔
    ∃ (t : Nat) (X : Int), Match
      (steps t (Stations.bit 0 (UniversalCheckpoint.initialTape M z))) X := by
  rw [halting_iff, Stations.bit, ←compiled, ←same_cycle]
  constructor
  · intro h
    obtain ⟨t,X,e⟩ := complete (full_geometry M z) h
    exact ⟨4*t,4*X,extract (fun i a b => e i (by omega) (by omega))⟩
  · rintro ⟨t,X,h⟩
    exact sound (full_geometry M z) h

/-- Any translate of the same finite word, anywhere in the entire orbit
of the original compiler row, recognises the undecidable halting event. -/
theorem contiguous :
    (∃ k, Tag.StopsIn (sourceStep M) k z) ↔
    ∃ (t : Nat) (Y : Int), ∀ i : Fin length,
      steps t (Stations.bit 0 (UniversalCheckpoint.initialTape M z)) (Y+i.val) = target i := by
  rw [halting_iff, Stations.bit, ←compiled, ←same_cycle]
  constructor
  · intro h
    obtain ⟨t,X,e⟩ := complete (full_geometry M z) h
    exact ⟨4*t,(occurs _).mp ⟨4*X,fun i a b => e i (by omega) (by omega)⟩⟩
  · rintro ⟨t,h⟩
    obtain ⟨X,m⟩ := (occurs _).mpr h
    exact sound (full_geometry M z) (extract m)

end Detector.Unrestricted
