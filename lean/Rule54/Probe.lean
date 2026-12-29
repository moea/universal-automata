import Rule54Lean.Layout

/-! Train recogniser on grouped Rule 54 rows. The two distant probes
look at the 4's bit, while the station probe reads the 1's bit. -/
namespace Detector
open Rule54 Rule54Lean Manifest

def origin (j : Int) := j * Layout.P
/-- Distance of the first train probe from the station, in grouped digits.
The far probe is 9996 digits farther on. At the lower endpoint it is
171083 digits from the slot, beyond the entire collision light cone.
The upper endpoint leaves 200000 digits for the departure bound. -/
structure Gap where
  val : Int
  lower : 161087 ≤ val
  upper : val ≤ 16577216

def shortGap : Gap := ⟨161087, by decide, by decide⟩

def quiet (x : BRow) (r : Int) :=
  ∀ j i : Int, origin j + r < i → i < origin (j+1) - r → x i = 13

variable (gap : Gap)

def probe (j : Int) := origin j + gap.val
def test (x : BRow) (j : Int) : Prop :=
  (x (origin j)).getLsbD 0 = false ∧
  (x (probe gap j)).getLsbD 2 = false ∧ (x (probe gap j + 9996)).getLsbD 2 = false

/-- Radius one excludes an entire collision, including its interior.
No claims about the bits inside the collision are required. -/
theorem collision {x : BRow} (h : quiet x 40010) {n : Nat} (nt : n ≤ 131072)
    (j : Int) : ¬test gap (ticks n x) j := by
  have loGap := gap.lower
  have hiGap := gap.upper
  have fixed : ticks n (fun _ => 13) = fun _ => 13 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [ticks, ih (by omega)]; funext i; exact H_ether
  have eq : ticks n x (probe gap j + 9996) = ticks n (fun _ => 13) (probe gap j + 9996) := by
    apply ticks_local
    intro i lo hi
    apply h j i <;> simp only [probe,origin,Layout.P] at * <;> omega
  rw [fixed] at eq
  intro hit
  have bad := hit.2.2
  rw [eq] at bad
  exact absurd bad (show (13 : Nibble).getLsbD 2 ≠ false by decide)

/-- Paint one flying word over otherwise stationary material.
Ether digits within the word can overlap only ether during a flight. -/
def fly (x : BRow) (a : Int) (w : Word) (i : Int) : Nibble :=
  if a ≤ i ∧ i < a + w.length then w[(i-a).toNat]?.getD 13 else x i

theorem train_shape (n : Nat) :
    (B (n+1)).length = 8*n + 5 ∧ (B (n+1))[0]? = some 1 ∧
    (B (n+1))[8*n+4]? = some 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have eq : B (n+2) = hex "11d11ddd" ++ B (n+1) := by
      simp [B,List.replicate_succ,List.intercalate]
      rfl
    rw [eq]
    have len : (hex "11d11ddd").length = 8 := by decide
    refine ⟨by rw [List.length_append,len,ih.1]; omega,?_,?_⟩
    · rw [List.getElem?_append_left (by omega)]; rfl
    · rw [List.getElem?_append_right (by omega), len,
          show 8*(n+1)+4-8=8*n+4 by omega]
      exact ih.2.2

theorem small_train {n : Nat} (h : n < 1250) : (B n).length ≤ 9989 := by
  cases n with
  | zero => decide
  | succ n => rw [(train_shape n).1]; omega

theorem short_masks {n d : Nat} (hn : n ≤ 1250) (hd : d ≤ 1231) :
    (Y q).length ≤ 9989 ∧ (R n).length ≤ 9989 ∧
    (run 1 (4*n)).length ≤ 9989 ∧ (hex "1dddddd" ++ B d).length ≤ 9989 := by
  have b : (B d).length ≤ 9845 := by
    cases d with
    | zero => decide
    | succ d => rw [(train_shape d).1]; omega
  have t : (hex "1dddddd").length = 7 := by decide
  have r : (hex "11d").length = 3 := by decide
  have y : (hex "11ddd11d").length = 8 := by decide
  refine ⟨by rw [Y, List.length_append,y,run,List.length_replicate]; decide,?_,?_,?_⟩ <;> simp only [R,run,List.length_append,List.length_replicate,t,r] <;> omega

theorem east_bit (p : Bool) (w : Word) :
    ∀ b ∈ eastWith p w, b.getLsbD 2 = true := by
  induction w generalizing p with
  | nil => cases p <;> simp [eastWith,Rule54.east] <;> decide
  | cons a w ih =>
    intro b hb
    rcases List.mem_cons.mp hb with e|e
    · subst b; cases p <;> cases (a == 1) <;> decide
    · exact ih _ b e

/-- All eastbound words, even very long ones, are invisible. -/
theorem invisible {x : BRow} (q : quiet x 4096) (a : Int) (w : Word) (j : Int) :
    ¬test gap (fly x a (Manifest.east w)) j := by
  have loGap := gap.lower
  have hiGap := gap.upper
  intro hit
  have bad := hit.2.1
  unfold fly at bad
  split at bad
  · rename_i h
    cases e : (Manifest.east w)[(probe gap j-a).toNat]? with
    | none => rw [e] at bad; contradiction
    | some b =>
      have good := east_bit false w b (List.mem_of_getElem? e)
      rw [e] at bad
      exact Bool.noConfusion (good.symm.trans bad)
  · rw [q j _ (by unfold probe; omega) (by simp only [probe,origin,Layout.P]; omega)] at bad
    contradiction

theorem inside_flight {x : BRow} {a i : Int} {w : Word}
    (bg : x i = 13) (hit : (fly x a w i).getLsbD 2 = false) :
    a ≤ i ∧ i < a + w.length := by
  unfold fly at hit
  split at hit
  · assumption
  · rw [bg] at hit; contradiction

theorem aligned {x : BRow} {a j : Int} {w : Word} (q : quiet x 4096)
    (hw : w.length ≤ 9997) (hit : test gap (fly x a w) j) :
    w.length = 9997 ∧ a = probe gap j ∧ (x (origin j)).getLsbD 0 = false := by
  have loGap := gap.lower
  have hiGap := gap.upper
  have u := inside_flight (q j _ (by unfold probe; omega)
    (by simp only [probe,origin,Layout.P]; omega)) hit.2.1
  have v := inside_flight (q j _ (by unfold probe; omega)
    (by simp only [probe,origin,Layout.P]; omega)) hit.2.2
  refine ⟨by omega,by omega,?_⟩
  have e : origin j < a := by unfold probe at *; omega
  simpa [fly,Int.not_le_of_gt e] using hit.1

theorem recognise {x : BRow} {j : Int} (h : x (origin j) = 12) :
    test gap (fly x (probe gap j) (B 1250)) j := by
  have loGap := gap.lower
  obtain ⟨len,first,last⟩ := train_shape 1249
  change (B 1250).length = 9997 at len
  change (B 1250)[9996]? = some 1 at last
  have left : ¬probe gap j ≤ origin j := by unfold probe; omega
  have in1 : probe gap j < probe gap j + ((B 1250).length : Int) := by omega
  have in2 : probe gap j+9996 < probe gap j + ((B 1250).length : Int) := by omega
  unfold test fly
  rw [if_neg (fun h => left h.1), h, if_pos ⟨by omega,in1⟩, if_pos ⟨by omega,in2⟩,
    Int.sub_self, show probe gap j + 9996 - probe gap j = 9996 by omega]
  change _ ∧ ((B 1250)[0]?.getD 13).getLsbD 2 = false ∧
    ((B 1250)[9996]?.getD 13).getLsbD 2 = false
  rw [first,last]
  decide

end Detector
