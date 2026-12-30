import Universal.Plane

/-! Interface between the mixed-radix tables and their physical implementation.
The row indices A and N may leave unused space in the two bands of height 2M.
Rails 0 through K−1 are paired bit values, rail K is the decoder's start signal.
The program has no access to any state of the simulated configuration. -/
namespace CA.Balanced

structure WaveGeometry where
  n : Int
  A : Int
  N : Int
  M : Int
  K : Int

structure WaveProgram extends WaveGeometry where
  aW : Int → Int
  aO : Int → Int
  aN : Int → Int
  hi : Int → Int
  lo : Int → Int
  label : Int → Int → Int
  bE : Int → Int
  bS : Int → Int
  bO : Int → Int
  F : Int → Int
  rail : Int → Int → Int

/-- Ghost data for proving one round. There is one selected B row per
rail, but only those corresponding to the output value are lit. -/
structure Env extends WaveProgram where
  zO : Int
  zW : Int
  zE : Int
  zN : Int
  zS : Int
  z' : Int
  rhoA : Int
  rhoB : Int → Int
  stop : Int → Int

structure Env.Ok (e : Env) : Prop where
  states : (0 ≤ e.zO ∧ e.zO < e.n) ∧ (0 ≤ e.zW ∧ e.zW < e.n) ∧
    (0 ≤ e.zE ∧ e.zE < e.n) ∧ (0 ≤ e.zN ∧ e.zN < e.n) ∧
    (0 ≤ e.zS ∧ e.zS < e.n) ∧ (0 ≤ e.z' ∧ e.z' < e.n) ∧
    (0 ≤ e.rhoA ∧ e.rhoA < e.A) ∧ e.A ≤ e.M ∧ e.N ≤ e.M ∧
    0 ≤ e.K ∧ e.K < 2 * e.n
  rowA : ∀ r, 0 ≤ r → r < e.A →
    (0 ≤ e.aW r ∧ e.aW r < e.n) ∧
    (e.aW r = e.zW ∧ e.aO r = e.hi e.zO ∧ e.aN r = e.zN ↔ r = e.rhoA)
  rowB : ∀ j, 0 ≤ j → j < e.N →
    (0 ≤ e.bS j ∧ e.bS j < e.n ∧ 0 ≤ e.F j ∧ e.F j ≤ e.K) ∧
    (e.label j e.rhoA = 1 ∧ e.bE j = e.zE ∧ e.bS j = e.zS ∧ e.bO j = e.lo e.zO ↔
      j = e.rhoB (e.F j) ∧ e.rail e.z' (e.F j) = 1)
  selected : ∀ c, 0 ≤ c → c ≤ e.K →
    0 ≤ e.rhoB c ∧ e.rhoB c < e.N ∧ e.F (e.rhoB c) = c
  start : e.rail e.z' e.K = 1
  decode : ∀ z, 0 ≤ z → z < e.n →
    -1 ≤ e.stop z ∧ e.stop z < e.K ∧ (e.stop z = -1 ↔ z = e.z')
  veto : ∀ z c, 0 ≤ z → z < e.n → 0 ≤ c → c < e.K →
    (c = e.stop z → e.rail e.z' c = 1 ∧ e.rail z c ≠ 1) ∧
    (e.rail e.z' c = 1 → e.rail z c ≠ 1 → c ≤ e.stop z)

end CA.Balanced
