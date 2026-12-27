import Universal.Plane
import Universal.Rules

/-! The operations needed by the two-wave layout and the worked example in Section 6.3. -/
namespace CA

/-- Parity puts all AND operations on the main input and all joins on the other. -/
theorem wave_omits (e : Env) (r : StRow) (c : StCol) (x y : Int)
    (hr : r.At e y) (hc : c.At e x) :
    dress x y (kindAt e r c) ≠ .andB ∧ dress x y (kindAt e r c) ≠ .joinA := by
  cases r <;> cases c <;>
    simp [StRow.At, StCol.At, Env.h, Env.B, dress, kindAt] at * <;>
    (repeat' split) <;> first | omega | simp [Full.sw]

#print axioms wave_omits

/-- The executable layout never uses either excluded port order. -/
theorem wave_kinds {n : Nat} (hn : 0 < n) (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n)
    (z : Fin n) (x y : Int) :
    (patT hn f z x y).kind ≠ .andB ∧ (patT hn f z x y).kind ≠ .joinA :=
  wave_omits _ _ _ _ _ (rowOf_at hn f ⟨0,hn⟩ ⟨0,hn⟩ ⟨0,hn⟩ ⟨0,hn⟩ ⟨0,hn⟩ y)
    (colOf_at hn f ⟨0,hn⟩ ⟨0,hn⟩ ⟨0,hn⟩ ⟨0,hn⟩ ⟨0,hn⟩ x)

/-- Witnesses on a binary constant-zero target, taken directly from the layout. -/
private def atXY (x y : Int) : Full :=
  (patT (n := 2) (by decide) (fun _ _ _ _ _ => 0) 0 x y).kind

theorem nine_examples :
    atXY 10 2 = .cross ∧ atXY 14 100 = .forkA ∧ atXY 105 100 = .forkB ∧
    atXY 8 168 = .andA ∧ atXY 7 105 = .joinB ∧ atXY 2 184 = .onlyA ∧
    atXY 37 104 = .onlyB ∧ atXY 37 168 = .turnA ∧ atXY 8 2 = .turnB := by
  decide +kernel

#print axioms wave_kinds
#print axioms nine_examples

namespace WaveExample

/-- Arguments are centre, west, east, north, south as in VN.
Rule.next reads the neighbours clockwise from north. -/
private def binary (r : Nat) (o w e n s : Fin 2) : Fin 2 :=
  if (Rule.ofNat r).next (o == 1) (n == 1) (e == 1) (s == 1) (w == 1) then 1 else 0

private def patch (x y : Int) := patT (by decide) (binary 3312) 1 x y

/-- The printed example of Section 6.3, including the port orders. -/
theorem example_layout :
    (patch 2 170).kind = .forkB ∧ (patch 10 170).kind = .andA ∧
    (patch 18 170).kind = .andA ∧ (patch 35 170).kind = .turnA ∧
    (patch 105 123).kind = .forkB ∧ (patch 99 123).kind = .andA ∧
    (patch 35 123).kind = .andA ∧ (patch 5 123).kind = .joinB ∧
    (patch 5 102).kind = .forkA ∧ (patch 5 102).h = true ∧ (patch 5 102).v = true := by
  decide +kernel

private def test (r : Nat) (west : Fin 2) := envOf (by decide) (binary r) 1 west 1 0 0

theorem example_update :
    (test 3312 0).rhoA = 1 ∧ (test 3312 0).rhoB = 9 ∧ (test 3312 0).z' = 1 ∧
    (test 3312 1).rhoA = 3 ∧ (test 3312 1).rhoB = 11 ∧
    (test 3312 1).z' = 0 ∧ (test 3824 1).z' = 1 := by
  decide +kernel

theorem example_timing :
    vb (test 3312 0) (.cT 1) 170 294 ∧
    hb (test 3312 0) (.tabB 9) 35 341 ∧
    vb (test 3312 0) (.cOut 1) 102 392 ∧
    hb (test 3312 0) (.st 1) 5 392 := by
  simp only [hb, vb]
  decide +kernel

#print axioms example_layout
#print axioms example_update
#print axioms example_timing

end WaveExample
end CA
