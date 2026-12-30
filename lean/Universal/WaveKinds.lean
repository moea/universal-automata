import Universal.BalancedPlane
import Universal.Rules

/-! The nine operations used by the cubic and balanced layouts and the binary examples. -/
namespace CA
open WaveGeometry

/-- Parity puts all veto operations on the main input and all joins on the other. -/
theorem wave_omits (e : WaveProgram) (r : StRow) (c : StCol) (x y : Int)
    (hr : r.At e.toWaveGeometry y) (hc : c.At e.toWaveGeometry x) :
    dress x y (kindAt e r c) ≠ .andA ∧ dress x y (kindAt e r c) ≠ .andB ∧ dress x y (kindAt e r c) ≠ .joinA ∧ dress x y (kindAt e r c) ≠ .vetoB := by
  cases r <;> cases c <;> simp only [kindAt, dress, beq_iff_eq] <;>
    (repeat' split) <;> simp [Full.sw]
  all_goals
    simp only [StRow.At, StCol.At, xZ, xO, xN, xT, xE, yB, yA, WaveGeometry.h] at hr hc
    omega

#print axioms wave_omits

/-- The executable layout never uses any excluded port order. -/
theorem wave_kinds {n : Nat} (hn : 0 < n) (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n)
    (z : Fin n) (x y : Int) :
    (patT hn f z x y).kind ≠ .andA ∧ (patT hn f z x y).kind ≠ .andB ∧ (patT hn f z x y).kind ≠ .joinA ∧ (patT hn f z x y).kind ≠ .vetoB :=
  wave_omits (programOf hn f) _ _ _ _ (rowOf_at n y) (colOf_at n x)

/-- Witnesses on a binary constant-zero target, taken directly from the layout. -/
private def atXY (x y : Int) : Full :=
  (patT (n := 2) (by decide) (fun _ _ _ _ _ => 0) 0 x y).kind

theorem nine_examples :
    atXY 10 2 = .cross ∧ atXY 14 52 = .forkA ∧ atXY 57 52 = .forkB ∧
    atXY 7 57 = .joinB ∧ atXY 2 88 = .onlyA ∧
    atXY 37 56 = .onlyB ∧ atXY 37 72 = .turnA ∧ atXY 8 2 = .turnB ∧ atXY 37 59 = .vetoA := by
  decide +kernel

#print axioms wave_kinds
#print axioms nine_examples

namespace WaveExample

/-- Arguments are centre, west, east, north, south as in VN.
Rule.next reads the neighbours clockwise from north. -/
private def binary (r : Nat) (o w e n s : Fin 2) : Fin 2 :=
  if (Rule.ofNat r).next (o == 1) (n == 1) (e == 1) (s == 1) (w == 1) then 1 else 0

private def patch (x y : Int) := patT (by decide) (binary 3312) 1 x y

/-- Read the entire second table at its actual street coordinates. Rows increase
southwards, columns run from east to west in order of the triple index. -/
theorem lookup3312 :
    let X := Full.cross
    let D := Full.vetoA
    ((List.range 8).map fun (j : Nat) =>
      (List.range 8).map fun (r : Nat) => (patch (37 - 2 * (r : Int)) (57 + 2 * (j : Int))).kind) =
    [[X,D,X,D,X,D,X,X],
     [D,X,D,X,D,X,D,D],
     [X,D,X,X,X,X,D,D],
     [D,X,D,D,D,D,X,X],
     [X,D,X,X,X,X,D,D],
     [D,X,D,D,D,D,X,X],
     [X,X,D,D,D,D,D,D],
     [D,D,X,X,X,X,X,X]] := by
  decide +kernel

/-- The rule 3312 example, including the port orders. -/
theorem example_layout :
    (patch 2 74).kind = .forkB ∧ (patch 10 74).kind = .cross ∧
    (patch 18 74).kind = .cross ∧ (patch 35 74).kind = .turnA ∧
    (patch 57 63).kind = .forkB ∧ (patch 51 63).kind = .cross ∧
    (patch 35 63).kind = .cross ∧ (patch 31 63).kind = .vetoA ∧ (patch 5 63).kind = .joinB ∧
    (patch 35 61).kind = .vetoA ∧ (patch 18 82).kind = .vetoA ∧
    (patch 5 54).kind = .forkA ∧ (patch 5 54).h = true ∧ (patch 5 54).v = true := by
  decide +kernel

private def test (r : Nat) (west : Fin 2) := envOf (by decide) (binary r) 1 west 1 0 0

theorem example_update :
    (test 3312 0).rhoA = 1 ∧ (test 3312 0).rhoB = 3 ∧ (test 3312 0).z' = 1 ∧
    (test 3312 1).rhoA = 3 ∧ (test 3312 1).rhoB = 2 ∧
    (test 3312 1).z' = 0 ∧ (test 3824 1).z' = 1 := by
  decide +kernel

theorem example_timing :
    vb (test 3312 0) (.cT 1) 74 150 ∧
    hb (test 3312 0) (.tabB 3) 35 161 ∧
    hb (test 3312 0) (.tabB 2) 36 162 ∧ ¬ hb (test 3312 0) (.tabB 2) 35 163 ∧
    hb (test 3312 0) (.tabA 5) 17 140 ∧ ¬ hb (test 3312 0) (.tabA 5) 18 141 ∧
    vb (test 3312 0) (.cOut 1) 54 200 ∧
    hb (test 3312 0) (.st 1) 5 200 := by
  simp only [hb, vb]
  decide +kernel

/-- The west projection distinguishes the two orders of the horizontal
neighbours. On the original input the T column now admits row 2. -/
theorem west_projection :
    let f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 := fun _ w _ _ _ => w
    let c : Config (Fin 2) := fun x y => if y = 0 ∧ (x = 0 ∨ x = 1) then 1 else 0
    let a := envAt (by decide) f c 0 0
    let p := patT (by decide) f 1
    a.rhoA = 1 ∧ a.rhoB = 2 ∧ (VN f).step c 0 0 = 0 ∧
    (p 35 61).kind = .cross ∧ (p 35 63).kind = .vetoA ∧
    hb a (.st 0) 7 200 ∧ vb a (.cOut 0) 52 200 := by
  dsimp only [hb, vb]
  decide +kernel

#print axioms example_layout
#print axioms example_update
#print axioms example_timing
#print axioms west_projection

end WaveExample
end CA

namespace CA.Balanced
open CA.Balanced.WaveGeometry

/-- In the balanced layout the new J vetoes, rail joins and decoder gates
also lie at intersections of equal parity, so their ports stay in order. -/
private theorem wave_omits (p : WaveProgram) (r : StRow) (c : StCol) (x y : Int)
    (hr : r.At p.toWaveGeometry y) (hc : c.At p.toWaveGeometry x) :
    dress x y (kindAt p r c) ≠ .andA ∧ dress x y (kindAt p r c) ≠ .andB ∧
    dress x y (kindAt p r c) ≠ .joinA ∧ dress x y (kindAt p r c) ≠ .vetoB := by
  cases r <;> cases c <;> simp only [kindAt, dress, beq_iff_eq] <;>
    (repeat' split) <;> simp [Full.sw]
  all_goals
    simp only [StRow.At, StCol.At, xZ, xO, xR, xJ, xN, xT, xE, yDec, yB, yA,
      WaveGeometry.h] at hr hc
    omega

/-- Every square in the executable balanced layout uses one of the same
nine operations exhibited in the cubic layout by `CA.nine_examples`. -/
theorem wave_kinds {q : Nat} (hq : 2 ≤ q)
    (f : Fin q → Fin q → Fin q → Fin q → Fin q → Fin q) (z : Fin q) (x y : Int) :
    (patT hq f z x y).kind ≠ .andA ∧ (patT hq f z x y).kind ≠ .andB ∧
    (patT hq f z x y).kind ≠ .joinA ∧ (patT hq f z x y).kind ≠ .vetoB :=
  wave_omits (programOf hq f) _ _ _ _ (rowOf_at q y) (colOf_at q x)

#print axioms wave_kinds

end CA.Balanced
