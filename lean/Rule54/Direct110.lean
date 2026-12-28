import PairTile

/-! A stationary two-tick block code for Rule 110. The source may
consist of independent bi-infinite rows. -/
namespace CA.Direct110

export CA.PairTile (Tile pix layout left right half odd_left odd_right)

abbrev Row := Int → Bool
abbrev good := CA.PairTile.Good local110 4

theorem two {s : Tile} {r : Nat} (g : good s r) (row : Row) :
    (Rule.ofNat r).ca.step ((Rule.ofNat r).ca.step (layout s row)) = layout s (rule110 row) :=
  CA.PairTile.two g row

/-- From top to bottom, 01 00 00 01 11 01 00 00 01 for zero.
For one, erase the left site at row 4 and the right sites at rows 3 and 5. -/
def tile : Tile := ⟨9,16,313,0,273⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem valid : good tile 1121 := by decide +kernel

/-- Each band may carry a completely different input. -/
def pack (c : Config Bool) : Config Bool := fun x y =>
  layout tile (fun i => c i (y / 9)) x y

def parallel (c : Config Bool) : Config Bool :=
  fun x y => rule110 (fun i => c i y) x

private theorem margins (b b' j : Bool) (y : Int) (h : y % 9 < 3 ∨ 5 < y % 9) :
    pix tile b j y = pix tile b' j y := by
  have hy : (y % 9).toNat = 0 ∨ (y % 9).toNat = 1 ∨ (y % 9).toNat = 2 ∨
      (y % 9).toNat = 6 ∨ (y % 9).toNat = 7 ∨ (y % 9).toNat = 8 := by omega
  change (if b then if j then 273 else 0 else if j then 313 else 16).testBit (y % 9).toNat =
    (if b' then if j then 273 else 0 else if j then 313 else 16).testBit (y % 9).toNat
  rcases hy with h|h|h|h|h|h <;> rw [h] <;> cases b <;> cases b' <;> cases j <;> rfl

private theorem near (c : Config Bool) (y x z : Int)
    (h : y - 2 ≤ z ∧ z ≤ y + 2) :
    pack c x z = layout tile (fun i => c i (y / 9)) x z := by
  unfold pack
  by_cases e : z / 9 = y / 9
  · rw [e]
  · apply margins
    omega

private theorem nearStep (r : Rule) (c : Config Bool) (y x z : Int)
    (h : y - 1 ≤ z ∧ z ≤ y + 1) :
    r.ca.step (pack c) x z =
    r.ca.step (layout tile (fun i => c i (y / 9))) x z := by
  rw [Rule.step_eq,Rule.step_eq,near c y x z (by omega),near c y x (z-1) (by omega),
      near c y (x+1) z (by omega),near c y x (z+1) (by omega),near c y (x-1) z (by omega)]

theorem bands (c : Config Bool) :
    iter (Rule.ofNat 1121).ca.step 2 (pack c) = pack (parallel c) := by
  funext x y
  change (Rule.ofNat 1121).ca.step ((Rule.ofNat 1121).ca.step (pack c)) x y =
    layout tile (rule110 (fun i => c i (y/9))) x y
  rw [← two valid, Rule.step_eq, nearStep _ c y x y (by omega),
    nearStep _ c y x (y-1) (by omega), nearStep _ c y (x+1) y (by omega),
    nearStep _ c y x (y+1) (by omega), nearStep _ c y (x-1) y (by omega)]
  exact (Rule.step_eq _ _ _ _).symm

theorem orbit (c : Config Bool) (t : Nat) :
    iter (Rule.ofNat 1121).ca.step (2*t) (pack c) = pack (iter parallel t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,Nat.add_comm,iter_add,bands,ih]
    rfl

theorem read (c : Config Bool) (x y : Int) : pack c (2*x) (9*y+4) = !(c x y) := by
  rw [pack,left,show (9*y+4)/9=y by omega]
  change pix tile (c x y) false (9*y+4) = _
  rw [←valid.2.1 (c x y)]
  unfold pix
  rw [show (9*y+4) % (tile.h : Int) = 4 by change (9*y+4) % 9 = 4; omega,
    show (4 : Int) % (tile.h : Int) = 4 by decide]

theorem injective (c d : Config Bool) (e : pack c = pack d) : c = d := by
  funext x y
  have h := congrFun (congrFun e (2*x)) (9*y+4)
  rw [read,read] at h
  simpa using congrArg Bool.not h

theorem source (c : Config Bool) (t : Nat) (y : Int) :
    (fun i => iter parallel t c i y) = iter rule110 t (fun i => c i y) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => exact ih (parallel c)

theorem sample (c : Config Bool) (t : Nat) (x y : Int) :
    iter (Rule.ofNat 1121).ca.step (2*t) (pack c) (2*x) (9*y+4) =
      !(iter rule110 t (fun i => c i y) x) := by
  rw [orbit,read,←source]

theorem exchange : (Rule.ofNat 1121).exch = Rule.ofNat 1949 := by
  have h : ∀ i : Fin 6, (Rule.ofNat 1121).exch.born i = (Rule.ofNat 1949).born i ∧
      (Rule.ofNat 1121).exch.surv i = (Rule.ofNat 1949).surv i := by decide
  exact (congrArg (fun f => Rule.mk f (Rule.ofNat 1121).exch.surv)
    (funext (fun i => (h i).1))).trans
      (congrArg (Rule.mk (Rule.ofNat 1949).born) (funext (fun i => (h i).2)))

theorem exchange_orbit (c : Config Bool) (t : Nat) :
    iter (Rule.ofNat 1949).ca.step (2*t) (neg (pack c)) = neg (pack (iter parallel t c)) := by
  rw [←exchange, Rule.iter_exch, orbit]

end CA.Direct110
