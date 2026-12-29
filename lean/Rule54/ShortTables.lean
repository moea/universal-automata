import ShortSamples

/-! The four train probes recover the residue of the station test.
Their cones enter only the first and last copy of 11d11, so the finite
check can use a single copy without materialising a train of 1250. -/
namespace Detector.Unrestricted.Short
open Rule54 Rule54Lean Manifest

private theorem split_train (n : Nat) : B (n+2) = hex "11d11ddd" ++ B (n+1) := by
  simp [B,List.replicate_succ,List.intercalate]
  rfl

private theorem initial (n : Nat) (i : Int) (h : i < 5) :
    Track.solo 0 (B (n+1)) i = Track.solo 0 (B 1) i := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Track.solo,Signals.single,Int.sub_zero,Signals.value]
    split
    · rfl
    have e : hex "11d11ddd" = B 1 ++ hex "ddd" := by decide
    have len : (B 1).length = 5 := by decide
    rw [split_train,e,List.append_assoc,List.getElem?_append_left (by omega)]

private theorem terminal (n : Nat) (i : Int) (h : 0 ≤ i) :
    Track.solo 0 (B (n+1)) (8*n+i) = Track.solo 0 (B 1) i := by
  simp only [Track.solo,Signals.single,Int.sub_zero,Signals.value,
    if_neg (show ¬ 8*(n:Int)+i < 0 by omega),if_neg (Int.not_lt.mpr h)]
  rw [show (8*(n:Int)+i).toNat = 8*n+i.toNat by omega,last_copy]

private def isolated (n : Nat) := ungroup (Track.solo 0 (B n))

private theorem left_cone (s : Nat) (i : Int) (u : i+s < 20) :
    steps s (isolated 1250) i = steps s (isolated 1) i := by
  apply cone
  intro d l h
  simp only [isolated,ungroup]
  rw [initial 1249 _ (by omega)]

private theorem right_cone (s : Nat) (i : Int) (l : 39968+s ≤ i) :
    steps s (isolated 1250) i = steps s (isolated 1) (i-39968) := by
  apply cone
  intro d lo hi
  simp only [isolated,ungroup]
  rw [show (i+d)/4 = 8*((1249:Nat):Int)+(i-39968+d)/4 by omega,
      terminal 1249 _ (by omega),show (i+d)%4 = (i-39968+d)%4 by omega]

private def compressed (s : Nat) (X : Int) : Prop :=
  let r := steps s (isolated 1)
  r (X-4) = true ∧ r X = false ∧ r (X+16-7) = true ∧ r (X+16+1) = false

private instance (s X) : Decidable (compressed s X) := by unfold compressed; infer_instance

set_option maxHeartbeats 0 in
private theorem residues :
    ∀ s ∈ List.range 4, ∀ j ∈ List.range 17,
      compressed s (j-3 : Int) → ((j:Int)-3+s)%4 = 0 := by decide +kernel

/-- Comparing the two ends at a common time rules out every incorrect
residue. This uses only the four offsets of the end test. -/
theorem train {s : Nat} {X : Int} (hs : s < 4) (l : -3 ≤ X) (u : X ≤ 13)
    (h : ends (steps s (ungroup (Track.solo 0 (B 1250)))) X) :
    (X + (s:Int))%4 = 0 := by
  have c := residues s (List.mem_range.mpr hs) (X+3).toNat (List.mem_range.mpr (by omega))
  rw [show ((X+3).toNat:Int)-3=X by omega] at c
  apply c
  change ends (steps s (isolated 1250)) X at h
  unfold ends at h
  rw [left_cone s (X-4) (by omega), left_cone s X (by omega),
    right_cone s (X+39984-7) (by omega), right_cone s (X+39984+1) (by omega),
    show X+39984-7-39968 = X+16-7 by omega,
    show X+39984+1-39968 = X+16+1 by omega] at h
  exact h

/-- X = 4*i-s, with -12 ≤ i ≤ length+1. Include both displacements
of the data records and all offsets that only see background. -/
private def test (w : Word) : Prop :=
  ∀ s ∈ List.range 4, ∀ j ∈ List.range (w.length+14),
    let X := 4*((j:Int)-12)-s
    station (steps s (ungroup (Track.solo 0 w))) X →
      s = 0 ∧ X = 0 ∧ w = subtractor 3

private instance (w) : Decidable (test w) := by unfold test; infer_instance

set_option maxHeartbeats 0 in
private theorem verified {w : Word}
    (hw : w = subtractor 3 ∨ w = [] ∨ ∃ m, w = Checkpoint.markWord m) :
    test w := by
  rcases hw with rfl | rfl | ⟨m,rfl⟩
  · decide +kernel
  · decide +kernel
  · rw [Checkpoint.markWord]
    cases m.bit <;> cases m.bumped <;> decide +kernel

theorem station_unique {s : Nat} {X : Int} {w : Word}
    (hs : s < 4) (hx : (X+(s:Int))%4 = 0)
    (hw : w = subtractor 3 ∨ w = [] ∨ ∃ m, w = Checkpoint.markWord m)
    (l : -46 ≤ X) (u : X ≤ 4*(w.length : Int)+3)
    (h : station (steps s (ungroup (Track.solo 0 w))) X) :
    s = 0 ∧ X = 0 ∧ w = subtractor 3 := by
  let j := ((X+s)/4+12).toNat
  have result := verified hw s (List.mem_range.mpr hs) j (List.mem_range.mpr (by unfold j; omega))
  dsimp only at result
  rw [show 4*((j:Int)-12)-s=X by unfold j; omega] at result
  exact result h

end Detector.Unrestricted.Short
