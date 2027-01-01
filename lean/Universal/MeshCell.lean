import Universal.ConveyorTable

/-! The mesh automaton, fixed before the target.

A column is divided into slots. A slot holds one record in binary, most significant bit at
the top: a tag, a key, an address and a value. Commands move down every column by one cell
per step, and a cell obeys the command that is passing over it. A comparison of two records
therefore runs down a slot together with its command, and a new one may start at every step.

Each cell stores `B` streams of commands. A marker that moves with them advances the phase
of the cell, which selects the stream to obey. -/
namespace CA.Mesh

/-- The commands. The Boolean arguments of `hce` are the parity of the left column, whether odd
rows run backwards, and whether values are merged when the keys agree. -/
inductive Cmd where
  | nop | ldst | ldr | shd | shu | latS | latN | load | clrT | clrK | upd | rst
  | tag (j : Fin 3)
  | hce (e sn orf : Bool)
  | vce (e orf : Bool)
  deriving DecidableEq

/-- The stationary layer: field of the row (tag, key, address), segment of the key, kind of
slot, place of the slot in the block, and the stored bits. -/
structure Stat where
  top : Bool
  fT : Bool
  fK : Bool
  fA : Bool
  g0 : Bool
  g1 : Bool
  g2 : Bool
  g3 : Bool
  g4 : Bool
  isQ : Bool
  xodd : Bool
  xfst : Bool
  xlst : Bool
  rodd : Bool
  rfst : Bool
  rlst : Bool
  t0 : Bool
  t1 : Bool
  t2 : Bool
  ad : Bool
  tk : Bool
  tv : Bool

/-- The registers: the state of the simulated cell, the record, a copy moving down with its
previous value, a copy moving up, and the comparison so far. -/
structure Dyn where
  st : Bool
  bit : Bool
  D : Bool
  E : Bool
  U : Bool
  lt : Bool
  gt : Bool
  ck : Bool

def rest (b : Bool) : Dyn := ⟨b, false, false, false, false, false, false, false⟩

structure Car where
  lt : Bool
  gt : Bool
  ck : Bool

def Stat.cmpd (S : Stat) : Bool := S.fT || S.fK || S.fA

/-- The comparison that arrives from above. It starts afresh at the top of a slot. -/
def carIn (S : Stat) (n : Dyn) : Car := if S.top then ⟨false, false, true⟩ else ⟨n.lt, n.gt, n.ck⟩

/-- One more bit of a comparison of `a` with `b`. -/
def carNext (S : Stat) (c : Car) (a b : Bool) : Car :=
  ⟨c.lt || (!c.gt && S.cmpd && !a && b), c.gt || (!c.lt && S.cmpd && a && !b),
    c.ck && !((S.fT || S.fK) && (a != b))⟩

/-- The bit kept by a cell that holds `mine` and sees `oth`. -/
def pick (S : Stat) (orf : Bool) (c : Car) (mine oth : Bool) : Bool :=
  if orf && !S.cmpd && c.ck then mine || oth else if c.gt then oth else mine

/-- Compare and exchange with a partner, whose bit is `oth`. -/
def ce (S : Stat) (orf act first oth : Bool) (c n : Dyn) : Dyn :=
  let r := carNext S (carIn S n) (if first then c.bit else oth) (if first then oth else c.bit)
  { c with bit := if act then pick S orf r c.bit oth else c.bit, lt := r.lt, gt := r.gt, ck := r.ck }

def Stat.left (S : Stat) (e : Bool) : Bool := (S.xodd == e) && !S.xlst
def Stat.right (S : Stat) (e : Bool) : Bool := (S.xodd != e) && !S.xfst
def Stat.upper (S : Stat) (e : Bool) : Bool := (S.rodd == e) && !S.rlst
def Stat.lower (S : Stat) (e : Bool) : Bool := (S.rodd != e) && !S.rfst
def Stat.tg (S : Stat) (j : Fin 3) : Bool := if j = 0 then S.t0 else if j = 1 then S.t1 else S.t2

/-- The record bit loaded from the stored layer and the three states in the same row. -/
def loadBit (S : Stat) (own r w e : Bool) : Bool :=
  if S.fT then false
  else if S.fK then
    (if S.isQ then (if S.g0 then own else if S.g1 then w else if S.g2 then e else r) else S.tk)
  else if S.fA then S.ad else S.tv

/-- One command. Arguments: the cell and its west, east, north and south neighbours. -/
def exec (a : Cmd) (S : Stat) (c w e n s : Dyn) : Dyn :=
  match a with
  | .nop => c
  | .ldst => { c with D := c.st, U := c.st }
  | .ldr => { c with D := c.bit, U := c.bit }
  | .shd => { c with D := n.E, E := c.D }
  | .shu => { c with U := s.U }
  | .latS => { c with bit := if S.isQ && S.g4 then c.U else c.bit }
  | .latN => { c with bit := if S.isQ && S.g3 then c.D else c.bit }
  | .load => { c with bit := loadBit S c.st c.bit w.st e.st }
  | .clrT => { c with bit := if S.fT then false else c.bit }
  | .clrK => { c with bit := if S.fK then false else c.bit }
  | .upd => { c with st := if S.isQ && S.fK then c.U else c.st }
  | .rst => rest c.st
  | .tag j => { c with bit := if S.fT then S.tg j else c.bit }
  | .hce p sn orf =>
    ce S orf (S.left p || S.right p) (S.left p != (sn && S.rodd)) (if S.left p then e.bit else w.bit) c n
  | .vce p orf => ce S orf (S.upper p || S.lower p) (S.upper p) (if S.upper p then c.U else c.D) c n

structure Cell (B : Nat) where
  stat : Stat
  dyn : Dyn
  p : Fin (B + 1)
  mark : Bool
  trk : Fin B → Cmd

variable {B : Nat}

/-- The phase after the marker. -/
def next (p : Fin (B + 1)) : Fin (B + 1) := ⟨(p.val + 1) % (B + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- The command of stream `p - 1`, none in phase zero. -/
def select (p : Fin (B + 1)) (trk : Fin B → Cmd) : Cmd :=
  if h : p.val = 0 then .nop else trk ⟨p.val - 1, by have := p.isLt; omega⟩

/-- The local rule. Arguments: centre, west, east, north, south. -/
def rule (c w e n s : Cell B) : Cell B :=
  let p := if c.mark then next c.p else c.p
  ⟨c.stat, exec (select p c.trk) c.stat c.dyn w.dyn e.dyn n.dyn s.dyn, p, n.mark, n.trk⟩

/-- The mesh automaton with `B` streams. -/
def mesh (B : Nat) : Automaton (Cell B) := VN (rule (B := B))

/-! ### The states, numbered -/
section code
open Conveyor (codedOf boolCode)

def statCode : Coded Stat :=
  codedOf (boolCode.vector 22)
    (fun S i => [S.top, S.fT, S.fK, S.fA, S.g0, S.g1, S.g2, S.g3, S.g4, S.isQ, S.xodd, S.xfst, S.xlst,
      S.rodd, S.rfst, S.rlst, S.t0, S.t1, S.t2, S.ad, S.tk, S.tv].getD i.val false)
    (fun v => ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 15, v 16,
      v 17, v 18, v 19, v 20, v 21⟩)
    (fun _ => rfl)

def dynCode : Coded Dyn :=
  codedOf (boolCode.vector 8)
    (fun c i => [c.st, c.bit, c.D, c.E, c.U, c.lt, c.gt, c.ck].getD i.val false)
    (fun v => ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩)
    (fun _ => rfl)

/-- The commands as a tagged triple of bits. -/
def cmdCode : Coded Cmd :=
  codedOf ((Coded.fin 15).prod ((Coded.fin 3).prod (boolCode.prod (boolCode.prod boolCode))))
    (fun
      | .nop => (0, 0, false, false, false) | .ldst => (1, 0, false, false, false)
      | .ldr => (2, 0, false, false, false) | .shd => (3, 0, false, false, false)
      | .shu => (4, 0, false, false, false) | .latS => (5, 0, false, false, false)
      | .latN => (6, 0, false, false, false) | .load => (7, 0, false, false, false)
      | .clrT => (8, 0, false, false, false) | .clrK => (9, 0, false, false, false)
      | .upd => (10, 0, false, false, false) | .rst => (11, 0, false, false, false)
      | .tag j => (12, j, false, false, false) | .hce e sn orf => (13, 0, e, sn, orf)
      | .vce e orf => (14, 0, e, orf, false))
    (fun t => match t.1.val with
      | 0 => .nop | 1 => .ldst | 2 => .ldr | 3 => .shd | 4 => .shu | 5 => .latS | 6 => .latN
      | 7 => .load | 8 => .clrT | 9 => .clrK | 10 => .upd | 11 => .rst | 12 => .tag t.2.1
      | 13 => .hce t.2.2.1 t.2.2.2.1 t.2.2.2.2 | _ => .vce t.2.2.1 t.2.2.2.1)
    (fun a => by cases a <;> rfl)

def cellCode (B : Nat) : Coded (Cell B) :=
  codedOf (statCode.prod (dynCode.prod ((Coded.fin (B + 1)).prod (boolCode.prod (cmdCode.vector B)))))
    (fun c => (c.stat, c.dyn, c.p, c.mark, c.trk)) (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩)
    (fun _ => rfl)

/-- The size of the numbering, for the record. The automaton of the theorems has `B = 120`. -/
theorem cellCode_size (B : Nat) : (cellCode B).m = 2 ^ 22 * (2 ^ 8 * ((B + 1) * (2 * 360 ^ B))) := by
  show (boolCode.vector 22).m * ((boolCode.vector 8).m * ((B + 1) * (2 * (cmdCode.vector B).m))) = _
  rw [Coded.vector_size, Coded.vector_size, Coded.vector_size]; rfl
end code

/-! ### Real time -/
section run
variable (B : Nat) (Y : Nat) (P : Nat → Cmd) (stat : Int → Int → Stat) (st : Int → Int → Bool)

/-- The row inside its block. -/
def low (y : Int) : Nat := (y % (Y : Int)).toNat

/-- The plane at rest. Row `y` of every stream starts `y` cells behind the top row. -/
def start : Config (Cell B) := fun x y =>
  ⟨stat x y, rest (st x y), 0, decide (y % (Y : Int) = 0), fun b => P (b.val * Y + ((-y) % (Y : Int)).toNat)⟩

/-- The command executed at time `t` in row `y`. -/
def cmdAt (t : Nat) (y : Int) : Cmd := if t < low Y y then .nop else P (t - low Y y)

/-- The registers at time `t`. -/
def run : Nat → Int → Int → Dyn
  | 0, x, y => rest (st x y)
  | t + 1, x, y => exec (cmdAt Y P t y) (stat x y) (run t x y) (run t (x - 1) y) (run t (x + 1) y)
      (run t x (y - 1)) (run t x (y + 1))

def count (t : Nat) (y : Int) : Nat := (t + Y - 1 - low Y y) / Y

def pred (t : Nat) : Config (Cell B) := fun x y =>
  ⟨stat x y, run Y P stat st t x y, ⟨count Y t y % (B + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
    decide ((y - t) % (Y : Int) = 0), fun b => P (b.val * Y + ((t - y) % (Y : Int)).toNat)⟩

variable {B Y P stat st}

theorem low_lt (hY : 0 < Y) (y : Int) : low Y y < Y := by
  have h1 := Int.emod_nonneg y (show (Y : Int) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos y (show (0 : Int) < Y by omega)
  unfold low; omega

private theorem low_eq (hY : 0 < Y) (y : Int) : y = Y * (y / (Y : Int)) + (low Y y : Nat) := by
  have h1 := Int.emod_nonneg y (show (Y : Int) ≠ 0 by omega)
  have h2 := Int.mul_ediv_add_emod y Y
  unfold low; omega

private theorem back (hY : 0 < Y) (y : Int) {t j r : Nat} (h : t = low Y y + (j * Y + r)) (hr : r < Y) :
    ((t : Int) - y) % (Y : Int) = r ∧ ((y - t) % (Y : Int) = 0 ↔ r = 0) := by
  have e := low_eq hY y
  have e1 : (t : Int) - y = r + Y * ((j : Int) - y / (Y : Int)) := by
    have : ((j * Y : Nat) : Int) = (Y : Int) * (j : Int) := by rw [Int.natCast_mul, Int.mul_comm]
    rw [Int.mul_sub]
    omega
  have e2 : ((t : Int) - y) % (Y : Int) = r := by
    rw [e1, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  refine ⟨e2, ?_⟩
  have e3 : y - t = -((t : Int) - y) := by omega
  rw [← Int.dvd_iff_emod_eq_zero, e3, Int.dvd_neg, Int.dvd_iff_emod_eq_zero, e2]
  omega

private theorem count_back (hY : 0 < Y) (y : Int) {t j r : Nat} (h : t = low Y y + (j * Y + r)) (hr : r < Y) :
    count Y t y = (if r = 0 then j else j + 1) ∧ count Y (t + 1) y = j + 1 := by
  have l := low_lt hY y
  unfold count
  constructor
  · by_cases z : r = 0
    · rw [ite_eq_left z, show t + Y - 1 - low Y y = (Y - 1) + Y * j by rw [Nat.mul_comm Y j]; omega,
        Nat.add_mul_div_left _ _ hY, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · rw [ite_eq_right z, show t + Y - 1 - low Y y = (r - 1) + Y * (j + 1) by
        rw [Nat.mul_comm Y, Nat.succ_mul]; omega,
        Nat.add_mul_div_left _ _ hY, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · rw [show t + 1 + Y - 1 - low Y y = r + Y * (j + 1) by rw [Nat.mul_comm Y, Nat.succ_mul]; omega,
      Nat.add_mul_div_left _ _ hY, Nat.div_eq_of_lt hr, Nat.zero_add]

theorem step_pred (hY : 0 < Y) (stop : ∀ c, B * Y ≤ c → P c = .nop) (t : Nat) (ht : t < (B + 1) * Y) :
    (mesh B).step (pred B Y P stat st t) = pred B Y P stat st (t + 1) := by
  funext x y
  show (VN (rule (B := B))).step _ x y = _
  rw [VN_step]
  have l := low_lt hY y
  have shift : ∀ a : Int, a - (y - 1) = a + 1 - y := fun a => by omega
  have mk' : decide ((y - 1 - (t : Int)) % (Y : Int) = 0) = decide ((y - ((t + 1 : Nat) : Int)) % (Y : Int) = 0) := by
    rw [show y - 1 - (t : Int) = y - ((t + 1 : Nat) : Int) by omega]
  have trk' : (fun b : Fin B => P (b.val * Y + (((t : Int) - (y - 1)) % (Y : Int)).toNat)) =
      fun b => P (b.val * Y + ((((t + 1 : Nat) : Int) - y) % (Y : Int)).toNat) := by
    funext b
    rw [show (t : Int) - (y - 1) = ((t + 1 : Nat) : Int) - y by omega]
  -- the phase after the marker, and the command
  have key : (if decide ((y - (t : Int)) % (Y : Int) = 0) = true then
        next (⟨count Y t y % (B + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (B + 1))
      else ⟨count Y t y % (B + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) =
        ⟨count Y (t + 1) y % (B + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ ∧
      select (⟨count Y (t + 1) y % (B + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (B + 1))
        (fun b => P (b.val * Y + (((t : Int) - y) % (Y : Int)).toNat)) = cmdAt Y P t y := by
    by_cases early : t < low Y y
    · have c0 : count Y t y = 0 := Nat.div_eq_of_lt (by omega)
      have c1 : count Y (t + 1) y = 0 := Nat.div_eq_of_lt (by omega)
      have nomark : ¬ (y - (t : Int)) % (Y : Int) = 0 := by
        have e : y - t = ((low Y y - t : Nat) : Int) + Y * (y / (Y : Int)) := by
          have := low_eq hY y; omega
        rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      constructor
      · rw [ite_eq_right (by rw [decide_eq_false nomark]; decide)]
        exact Fin.ext (by rw [c0, c1])
      · unfold select cmdAt
        rw [dite_eq_left (by show count Y (t + 1) y % (B + 1) = 0; rw [c1]; exact Nat.zero_mod _), ite_eq_left early]
    · obtain ⟨j, r, hr, e⟩ : ∃ j r, r < Y ∧ t = low Y y + (j * Y + r) :=
        ⟨(t - low Y y) / Y, (t - low Y y) % Y, Nat.mod_lt _ hY, by
          have := Nat.div_add_mod (t - low Y y) Y
          rw [Nat.mul_comm] at this; omega⟩
      obtain ⟨b1, b2⟩ := back hY y e hr
      obtain ⟨c0, c1⟩ := count_back hY y e hr
      have jB : j ≤ B := by
        apply Nat.le_of_lt_succ
        apply Nat.lt_of_mul_lt_mul_right (a := Y)
        show j * Y < (B + 1) * Y
        omega
      constructor
      · by_cases z : r = 0
        · rw [ite_eq_left (decide_eq_true (b2.mpr z))]
          apply Fin.ext
          show (count Y t y % (B + 1) + 1) % (B + 1) = count Y (t + 1) y % (B + 1)
          rw [c0, c1, ite_eq_left z, Nat.mod_add_mod]
        · rw [ite_eq_right (by rw [decide_eq_false (fun h => z (b2.mp h))]; decide)]
          exact Fin.ext (by rw [c0, c1, ite_eq_right z])
      · unfold select cmdAt
        rw [ite_eq_right early, show t - low Y y = j * Y + r by omega]
        by_cases last : j = B
        · rw [dite_eq_left (by
            show count Y (t + 1) y % (B + 1) = 0
            rw [c1, last]; exact Nat.mod_self _)]
          exact (stop _ (by rw [last]; omega)).symm
        · have cv : count Y (t + 1) y % (B + 1) = j + 1 := by rw [c1]; exact Nat.mod_eq_of_lt (by omega)
          rw [dite_eq_right (by show ¬ count Y (t + 1) y % (B + 1) = 0; omega)]
          show P ((count Y (t + 1) y % (B + 1) - 1) * Y + (((t : Int) - y) % (Y : Int)).toNat) = _
          rw [cv, b1, Nat.add_sub_cancel, Int.toNat_natCast]
  show (⟨stat x y, exec (select (if decide ((y - (t : Int)) % (Y : Int) = 0) = true then _ else _) _) _ _ _ _ _ _,
    (if decide ((y - (t : Int)) % (Y : Int) = 0) = true then _ else _), _, _⟩ : Cell B) = _
  simp only [pred] at *
  rw [key.1, key.2, mk', trk']
  rfl

private theorem iter_succ' {α : Type} (f : α → α) (n : Nat) (a : α) : iter f (n + 1) a = f (iter f n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (f a)

/-- **One round in real time.** After `(B + 1) * Y` steps the streams, the markers and the
phases are as at the start, and the registers are those of `run`. -/
theorem round_run (hY : 0 < Y) (stop : ∀ c, B * Y ≤ c → P c = .nop) {st' : Int → Int → Bool}
    (done : ∀ x y, run Y P stat st ((B + 1) * Y) x y = rest (st' x y)) :
    iter (mesh B).step ((B + 1) * Y) (start B Y P stat st) = start B Y P stat st' := by
  have all : ∀ t, t ≤ (B + 1) * Y → iter (mesh B).step t (start B Y P stat st) = pred B Y P stat st t := by
    intro t
    induction t with
    | zero =>
      intro _
      funext x y
      have l := low_lt hY y
      have c0 : count Y 0 y = 0 := Nat.div_eq_of_lt (by omega)
      show (⟨_, _, _, _, _⟩ : Cell B) = ⟨_, _, _, _, _⟩
      congr 1
      · exact Fin.ext (by show 0 = count Y 0 y % (B + 1); rw [c0]; exact (Nat.zero_mod _).symm)
      · rw [show y - ((0 : Nat) : Int) = y by omega]
      · funext b; rw [show ((0 : Nat) : Int) - y = -y by omega]
    | succ t ih =>
      intro h
      rw [iter_succ', ih (by omega), step_pred hY stop t (by omega)]
  rw [all _ (Nat.le_refl _)]
  funext x y
  have l := low_lt hY y
  have cast : (((B + 1) * Y : Nat) : Int) = (Y : Int) * ((B + 1 : Nat) : Int) := by rw [Int.natCast_mul, Int.mul_comm]
  have c1 : count Y ((B + 1) * Y) y = B + 1 := by
    show ((B + 1) * Y + Y - 1 - low Y y) / Y = B + 1
    rw [show (B + 1) * Y + Y - 1 - low Y y = (Y - 1 - low Y y) + Y * (B + 1) by rw [Nat.mul_comm Y]; omega,
      Nat.add_mul_div_left _ _ hY, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  show (⟨stat x y, run Y P stat st ((B + 1) * Y) x y, _, _, _⟩ : Cell B) = ⟨_, _, _, _, _⟩
  rw [done x y]
  congr 1
  · exact Fin.ext (by show count Y ((B + 1) * Y) y % (B + 1) = 0; rw [c1]; exact Nat.mod_self _)
  · rw [cast, show y - (Y : Int) * ((B + 1 : Nat) : Int) = y + Y * (-((B + 1 : Nat) : Int)) by
      rw [Int.mul_neg]; omega, Int.add_mul_emod_self_left]
  · funext b
    rw [cast, show (Y : Int) * ((B + 1 : Nat) : Int) - y = -y + Y * ((B + 1 : Nat) : Int) by omega,
      Int.add_mul_emod_self_left]

/-! ### Program order

`reg J c x y` is the state of row `y` of block row `J` just before it executes command `c`. In
this order the cell above has already executed `c`, and the cell below only `c - 2`. -/

def reg (Y : Nat) (P : Nat → Cmd) (stat : Int → Int → Stat) (st : Int → Int → Bool) (J : Int) (c : Nat) (x : Int)
    (y : Nat) : Dyn := run Y P stat st (c + y) x (Y * J + y)

theorem low_block {J : Int} {y : Nat} (hy : y < Y) : low Y (Y * J + y) = y := by
  unfold low
  rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast y

theorem run_idle (x y : Int) {t : Nat} (h : t ≤ low Y y) : run Y P stat st t x y = rest (st x y) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show exec (cmdAt Y P t y) _ _ _ _ _ _ = _
    unfold cmdAt
    rw [ite_eq_left (by omega)]
    exact ih (by omega)

theorem reg_zero (J : Int) (x : Int) {y : Nat} (hy : y < Y) :
    reg Y P stat st J 0 x y = rest (st x (Y * J + y)) :=
  run_idle _ _ (by rw [low_block hy]; omega)

theorem reg_step (J : Int) (c : Nat) (x : Int) {y : Nat} (hy : y < Y) :
    reg Y P stat st J (c + 1) x y =
      exec (P c) (stat x (Y * J + y)) (reg Y P stat st J c x y) (reg Y P stat st J c (x - 1) y)
        (reg Y P stat st J c (x + 1) y)
        (if y = 0 then run Y P stat st c x (Y * J - 1) else reg Y P stat st J (c + 1) x (y - 1))
        (if y + 1 = Y then run Y P stat st (c + y) x (Y * J + Y) else reg Y P stat st J (c - 1) x (y + 1)) := by
  show run Y P stat st (c + 1 + y) x (Y * J + y) = _
  rw [show c + 1 + y = (c + y) + 1 by omega]
  show exec (cmdAt Y P (c + y) (Y * J + y)) _ _ _ _ _ _ = _
  have cmd : cmdAt Y P (c + y) (Y * J + y) = P c := by
    unfold cmdAt
    rw [low_block hy, ite_eq_right (by omega), Nat.add_sub_cancel]
  rw [cmd]
  have north : run Y P stat st (c + y) x (Y * J + y - 1) =
      if y = 0 then run Y P stat st c x (Y * J - 1) else reg Y P stat st J (c + 1) x (y - 1) := by
    by_cases z : y = 0
    · subst z; rw [ite_eq_left rfl]; simp
    · rw [ite_eq_right z]
      show _ = run Y P stat st (c + 1 + (y - 1)) x (Y * J + ((y - 1 : Nat) : Int))
      rw [show c + 1 + (y - 1) = c + y by omega, show (Y : Int) * J + ((y - 1 : Nat) : Int) = Y * J + y - 1 by omega]
  have south : run Y P stat st (c + y) x (Y * J + y + 1) =
      if y + 1 = Y then run Y P stat st (c + y) x (Y * J + Y) else reg Y P stat st J (c - 1) x (y + 1) := by
    by_cases z : y + 1 = Y
    · rw [ite_eq_left z, show (Y : Int) * J + y + 1 = Y * J + Y by omega]
    · rw [ite_eq_right z]
      cases c with
      | zero =>
        show _ = run Y P stat st (0 - 1 + (y + 1)) x (Y * J + ((y + 1 : Nat) : Int))
        have e : (Y : Int) * J + y + 1 = Y * J + ((y + 1 : Nat) : Int) := by omega
        rw [e, run_idle _ _ (by rw [low_block (by omega)]; omega), run_idle _ _ (by rw [low_block (by omega)]; omega)]
      | succ c =>
        show _ = run Y P stat st (c + 1 - 1 + (y + 1)) x (Y * J + ((y + 1 : Nat) : Int))
        rw [show c + 1 - 1 + (y + 1) = c + 1 + y by omega, show (Y : Int) * J + ((y + 1 : Nat) : Int) = Y * J + y + 1 by omega]
  rw [north, south]
  rfl

#print axioms round_run
#print axioms reg_step
end run
end CA.Mesh
