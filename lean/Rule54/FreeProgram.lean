import FreePhase

/-! Relate a physical position relative to the unused program front to an
index in its cyclic sequence of instructions, including the last phase. -/
namespace Detector.FreePhase
open Rule54Lean Manifest Detector.Program

private theorem succ (p : Nat) :
    bank.leading (p+1) = bank.leading p ++ bank.batch p := by
  simp [Bank.leading, List.range_succ]

private theorem initialPart {p n : Nat} (h : p ≤ n) :
    ∃ rest, bank.leading n = bank.leading p ++ rest := by
  induction h with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | step _ ih =>
    obtain ⟨tail, eq⟩ := ih
    rw [succ, eq, List.append_assoc]
    exact ⟨_, rfl⟩

private theorem twice (p : Nat) (hp : p < 396) :
    ∃ z, bank.cycle ++ bank.cycle = bank.leading p ++
      ((bank.batch p ++ bank.batch ((p+1)%396)) ++ z) := by
  by_cases h : p + 1 < 396
  · obtain ⟨z,hz⟩ := initialPart (show p + 2 ≤ 396 by omega)
    refine ⟨z ++ bank.cycle, ?_⟩
    rw [Nat.mod_eq_of_lt h, show bank.cycle = _ from hz]
    simp only [succ, List.append_assoc]
  · have last : p+1=396 := by omega
    obtain ⟨z,hz⟩ := initialPart (show 1 ≤ 396 by decide)
    have a : bank.cycle = bank.leading p ++ bank.batch p := by
      rw [←succ, last]; rfl
    have b : bank.cycle = bank.batch 0 ++ z := by
      rw [show bank.cycle = _ from hz, succ, show bank.leading 0 = [] by rfl, List.nil_append]
    refine ⟨z, ?_⟩
    rw [last, show 396 % 396 = (0:Nat) by decide]
    calc
      _ = (bank.leading p ++ bank.batch p) ++ (bank.batch 0 ++ z) := by rw [←a, ←b]
      _ = _ := by simp only [List.append_assoc]

private theorem duplicated (ys : List Word) {j : Nat} {w : Word}
    (h : (ys ++ ys)[j]? = some w) :
    Layout.leftWord ys (-(j:Int)) = w := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.length_append] at bound
  rw [Layout.leftWord, Int.neg_neg]
  by_cases small : j < ys.length
  · rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast,
      ←List.getElem?_append_left (l₂:=ys) small,h]; rfl
  · rw [List.getElem?_append_right (by omega)] at h
    rw [←Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega),
      show ((j:Int) - ys.length).toNat = j-ys.length by omega,h]; rfl

theorem at_cursor {p : Nat} {L : Int} (c : bank.cursor p L) (j : Int) :
    Layout.leftWord Stations.cycle (L + j) =
      Layout.leftWord bank.cycle (-bank.offset p + j) := by
  obtain ⟨_,k,rfl⟩ := c
  change Layout.leftWord bank.cycle _ = _
  unfold Layout.leftWord
  rw [show -(-(bank.offset p + k * bank.offset 396) + j) =
      -(-bank.offset p + j) + k * (bank.cycle.length:Int) by
        change _ = _ + k * bank.offset 396; omega, Int.add_mul_emod_self_right]

theorem in_program {p : Nat} {j : Nat} {w : Word} (hp : p < 396)
    (h : (bank.batch p ++ bank.batch ((p+1)%396))[j]? = some w) :
    Layout.leftWord bank.cycle (-bank.offset p - j) = w := by
  obtain ⟨tail,e⟩ := twice p hp
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp h
  let n := (bank.leading p).length
  rw [show -bank.offset p - j = -((n+j : Nat):Int) by unfold Bank.offset; dsimp [n]; omega]
  apply duplicated
  rw [e,List.getElem?_append_right (by dsimp [n]; omega),
      show n+j-(bank.leading p).length=j by dsimp [n]; omega,
      List.getElem?_append_left bound,h]

theorem marker {p : Nat} {L : Int} (c : bank.cursor p L) :
    bit9 (Layout.leftWord Stations.cycle (L-106009)) = false ↔ p = 98 := by
  obtain ⟨w,h,e⟩ := phase_test c.1
  rw [Int.sub_eq_add_neg, at_cursor c, ←Int.sub_eq_add_neg]
  have e₁ := in_program c.1 h
  rw [show ((106009:Nat):Int) = 106009 by rfl] at e₁
  rw [e₁]
  exact e

end Detector.FreePhase
