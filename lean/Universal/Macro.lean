/-
The macrocell: a square of B x B street tiles that does the work of one cell of an automaton with n states and the von Neumann neighbourhood.
A state z is one pulse whose place on row H is 12 + 12 n + 4 z. A strobe pulse runs round a loop of length G and reads the five old states; a table with one row for each of the N possible
neighbourhoods finds the new state. This file says where every pulse is at every time (hb, vb) and proves that this obeys the tiles, one tile and one step at a time (h_step, v_step).
All positions are linear in n and N, so omega does the arithmetic.-/
import Universal.Street
namespace CA

/-- The kinds with a crossing. Written for inputs a, b; Full.sw exchanges the roles of a and b. -/
inductive Full where
  | cross | forkA | forkB | andA | andB | joinA | joinB | onlyA | onlyB | turnA | turnB
deriving DecidableEq

def Full.out : Kinds Full
  | .cross, a, b => (a, b)
  | .forkA, a, _ => (a, a)
  | .forkB, _, b => (b, b)
  | .andA, a, b => (a && b, b)
  | .andB, a, b => (a, a && b)
  | .joinA, a, b => (a || b, false)
  | .joinB, a, b => (false, a || b)
  | .onlyA, a, _ => (a, false)
  | .onlyB, _, b => (false, b)
  | .turnA, _, b => (b, false)
  | .turnB, a, _ => (false, a)

def Full.sw : Full → Full
  | .cross => .cross | .forkA => .forkB | .forkB => .forkA | .andA => .andB | .andB => .andA | .joinA => .joinB | .joinB => .joinA
  | .onlyA => .onlyB | .onlyB => .onlyA | .turnA => .turnB | .turnB => .turnA

theorem tileOut_sw (e : Bool) (k : Full) (h v : Bool) :
    tileOut Full.out e (if e then k else k.sw) h v = ⟨if e then k else k.sw, (Full.out k h v).1, (Full.out k h v).2⟩ := by
  cases e <;> cases k <;> cases h <;> cases v <;> rfl

/-- outputs along the row and along the column, for propositions -/
def outH : Full → Prop → Prop → Prop
  | .cross, P, _ | .forkA, P, _ | .andB, P, _ | .onlyA, P, _ => P
  | .forkB, _, Q | .turnA, _, Q => Q
  | .andA, P, Q => P ∧ Q
  | .joinA, P, Q => P ∨ Q
  | .joinB, _, _ | .onlyB, _, _ | .turnB, _, _ => False
def outV : Full → Prop → Prop → Prop
  | .cross, _, Q | .forkB, _, Q | .andA, _, Q | .onlyB, _, Q => Q
  | .forkA, P, _ | .turnB, P, _ => P
  | .andB, P, Q => P ∧ Q
  | .joinB, P, Q => P ∨ Q
  | .joinA, _, _ | .onlyA, _, _ | .turnA, _, _ => False

/-- rows with something on them; tab r is row r of the table -/
inductive StRow where
  | yO | yW | yE | yN | yS | y0 | tab (r : Int) | wO | wE2 | wE | wW2 | wW | tN | H | tS | b | other
/-- columns with something on them; the columns litX w wait for state w of a neighbour, out w collects table rows with result w -/
inductive StCol where
  | lT | lO | lW | lE | lN | lS | out (w : Int) | litE (w : Int) | litS (w : Int) | litN (w : Int) | litW (w : Int) | litO (w : Int) | R | dE | dS | s | q | dO | dW | kE | rT | other

/-- The table and what this block sees: g tells which states table row r stands for, F the new state; zO .. zS are the present states, rho the row that fits, z' the new state. -/
structure Env where
  n : Int
  N : Int
  gO : Int → Int
  gW : Int → Int
  gE : Int → Int
  gN : Int → Int
  gS : Int → Int
  F : Int → Int
  zO : Int
  zW : Int
  zE : Int
  zN : Int
  zS : Int
  z' : Int
  rho : Int

structure Env.Ok (e : Env) : Prop where
  dig : ∀ r, 0 ≤ r → r < e.N → 0 ≤ e.gO r ∧ e.gO r < e.n ∧ 0 ≤ e.gW r ∧ e.gW r < e.n ∧ 0 ≤ e.gE r ∧ e.gE r < e.n ∧ 0 ≤ e.gN r ∧ e.gN r < e.n ∧ 0 ≤ e.gS r ∧ e.gS r < e.n ∧ 0 ≤ e.F r ∧ e.F r < e.n
  rho0 : 0 ≤ e.rho
  rho1 : e.rho < e.N
  fits : e.gO e.rho = e.zO ∧ e.gW e.rho = e.zW ∧ e.gE e.rho = e.zE ∧ e.gN e.rho = e.zN ∧ e.gS e.rho = e.zS ∧ e.F e.rho = e.z'
  only : ∀ r, 0 ≤ r → r < e.N → e.gO r = e.zO → e.gW r = e.zW → e.gE r = e.zE → e.gN r = e.zN → e.gS r = e.zS → r = e.rho

variable (e : Env)

/-- side of the square, steps for one step of the simulated automaton -/
def Env.B : Int := 124 + 48 * e.n + 4 * e.N
def Env.G : Int := 200 + 96 * e.n + 8 * e.N

def StRow.At : StRow → Int → Prop
  | .yO, y => y = 0 | .yW, y => y = 2 | .yN, y => y = 4 | .yS, y => y = 6 | .yE, y => y = 8 | .y0, y => y = 11
  | .tab r, y => y = 13 + 2 * r ∧ 0 ≤ r ∧ r < e.N
  | .wO, y => y = 13 + 2 * e.N | .wE2, y => y = 15 + 2 * e.N | .wE, y => y = 17 + 2 * e.N | .wW2, y => y = 19 + 2 * e.N | .wW, y => y = 20 + 2 * e.N
  | .tN, y => y = 21 + 2 * e.N | .H, y => y = 22 + 2 * e.N | .tS, y => y = 23 + 2 * e.N | .b, y => y = 24 + 2 * e.N
  | .other, y => y ≠ 0 ∧ y ≠ 2 ∧ y ≠ 4 ∧ y ≠ 6 ∧ y ≠ 8 ∧ ¬ (11 ≤ y ∧ y ≤ 19 + 2 * e.N ∧ y % 2 = 1) ∧ ¬ (20 + 2 * e.N ≤ y ∧ y ≤ 24 + 2 * e.N)

def StCol.At : StCol → Int → Prop
  | .lT, x => x = 0 | .lO, x => x = 1 | .lW, x => x = 3 | .lN, x => x = 5 | .lS, x => x = 7 | .lE, x => x = 9
  | .out w, x => x = 10 + 2 * w ∧ 0 ≤ w ∧ w < e.n
  | .litE w, x => x = 10 + 2 * e.n + 2 * w ∧ 0 ≤ w ∧ w < e.n
  | .litS w, x => x = 10 + 4 * e.n + 2 * w ∧ 0 ≤ w ∧ w < e.n
  | .litN w, x => x = 10 + 6 * e.n + 2 * w ∧ 0 ≤ w ∧ w < e.n
  | .litW w, x => x = 10 + 8 * e.n + 2 * w ∧ 0 ≤ w ∧ w < e.n
  | .litO w, x => x = 10 + 10 * e.n + 2 * w ∧ 0 ≤ w ∧ w < e.n
  | .R, x => x = 10 + 12 * e.n | .dE, x => x = 33 + 22 * e.n | .dS, x => x = 29 + 20 * e.n | .s, x => x = 26 + 18 * e.n | .q, x => x = 21 + 16 * e.n
  | .dO, x => x = 79 + 38 * e.n + 2 * e.N | .dW, x => x = 77 + 38 * e.n + 2 * e.N | .kE, x => x = 81 + 38 * e.n + 2 * e.N | .rT, x => x = 87 + 48 * e.n + 2 * e.N
  | .other, x => ¬ (0 ≤ x ∧ x ≤ 10 + 12 * e.n ∧ x % 2 = 0 ∧ (x = 0 ∨ 10 ≤ x)) ∧ x ≠ 1 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 7 ∧ x ≠ 9 ∧ x ≠ 33 + 22 * e.n ∧ x ≠ 29 + 20 * e.n ∧ x ≠ 26 + 18 * e.n ∧ x ≠ 21 + 16 * e.n ∧
      x ≠ 79 + 38 * e.n + 2 * e.N ∧ x ≠ 77 + 38 * e.n + 2 * e.N ∧ x ≠ 81 + 38 * e.n + 2 * e.N ∧ x ≠ 87 + 48 * e.n + 2 * e.N

/-- the kind of a tile, with a the input along the row -/
def kindAt : StRow → StCol → Full
  | .yO, .lO | .yW, .lW | .yE, .lE | .yN, .lN | .yS, .lS => .turnA
  | .yO, .litO _ | .yW, .litW _ | .yE, .litE _ | .yN, .litN _ | .yS, .litS _ => .forkA
  | .yO, .R | .yW, .R | .yE, .R | .yN, .R | .yS, .R => .onlyB
  | .y0, .lT => .turnB
  | .y0, .rT => .turnA
  | .y0, .R => .forkA
  | .y0, .litO _ | .y0, .litW _ | .y0, .litE _ | .y0, .litN _ | .y0, .litS _ => .andB
  | .tab _, .R => .forkB
  | .tab r, .litO w => if w = e.gO r then .andA else .cross
  | .tab r, .litW w => if w = e.gW r then .andA else .cross
  | .tab r, .litE w => if w = e.gE r then .andA else .cross
  | .tab r, .litN w => if w = e.gN r then .andA else .cross
  | .tab r, .litS w => if w = e.gS r then .andA else .cross
  | .tab r, .out w => if w = e.F r then .joinB else .cross
  | .H, .out _ => .joinA
  | .H, .litO _ | .H, .litW _ | .H, .litE _ | .H, .litN _ | .H, .litS _ | .H, .R => .onlyA
  | .H, .dE | .H, .dS | .H, .s | .H, .dW => .forkA
  | .H, .dO => .turnB
  | .wO, .dO | .wE, .dE | .wE2, .kE | .wW, .dW | .wW2, .q | .tN, .s | .tS, .dS => .turnA
  | .wO, .lO | .wE, .kE | .wE2, .lE | .wW, .q | .wW2, .lW | .tN, .lN | .tS, .lS => .turnB
  | .b, .lT => .turnA
  | .b, .rT => .turnB
  | _, _ => .cross

/-- Is there a pulse leaving column x along this row at time t? Good for -1 ≤ x ≤ B, so that the edges of the neighbouring squares are included. -/
def hb : StRow → Int → Int → Prop
  | .yO, x, t => 1 ≤ x ∧ x < 10 + 12 * e.n ∧ t = 166 + 64 * e.n + 6 * e.N - 4 * e.zO + x
  | .yW, x, t => 3 ≤ x ∧ x < 10 + 12 * e.n ∧ t = 168 + 68 * e.n + 6 * e.N - 4 * e.zW + x
  | .yE, x, t => 9 ≤ x ∧ x < 10 + 12 * e.n ∧ t = 174 + 80 * e.n + 6 * e.N - 4 * e.zE + x
  | .yN, x, t => 5 ≤ x ∧ x < 10 + 12 * e.n ∧ t = 170 + 72 * e.n + 6 * e.N - 4 * e.zN + x
  | .yS, x, t => 7 ≤ x ∧ x < 10 + 12 * e.n ∧ t = 172 + 76 * e.n + 6 * e.N - 4 * e.zS + x
  | .y0, x, t => 0 < x ∧ x ≤ 87 + 48 * e.n + 2 * e.N ∧ t = 197 + 84 * e.n + 6 * e.N - x
  | .tab r, x, t => 10 + 2 * e.F r < x ∧ x ≤ 10 + 12 * e.n ∧ t = 199 + 84 * e.n + 6 * e.N + 2 * r - x ∧
      (x ≤ 10 + 10 * e.n + 2 * e.gO r → e.zO = e.gO r) ∧ (x ≤ 10 + 8 * e.n + 2 * e.gW r → e.zW = e.gW r) ∧ (x ≤ 10 + 2 * e.n + 2 * e.gE r → e.zE = e.gE r) ∧
      (x ≤ 10 + 6 * e.n + 2 * e.gN r → e.zN = e.gN r) ∧ (x ≤ 10 + 4 * e.n + 2 * e.gS r → e.zS = e.gS r)
  | .wO, x, t => 1 < x ∧ x ≤ 79 + 38 * e.n + 2 * e.N ∧ t = 155 + 64 * e.n + 4 * e.N - 4 * e.zO - x
  | .wE, x, t => (x ≤ 33 + 22 * e.n ∧ t = 59 + 32 * e.n - 4 * e.zO - x) ∨ (81 + 38 * e.n + 2 * e.N < x ∧ t = 183 + 80 * e.n + 4 * e.N - 4 * e.zE - x)
  | .wE2, x, t => 9 < x ∧ x ≤ 81 + 38 * e.n + 2 * e.N ∧ t = 185 + 80 * e.n + 4 * e.N - 4 * e.zE - x
  | .wW, x, t => (77 + 38 * e.n + 2 * e.N ≤ x ∧ t = x - 10 - 12 * e.n - 4 * e.zO) ∨ (x < 21 + 16 * e.n ∧ t = 114 + 36 * e.n + 4 * e.N - 4 * e.zW + x)
  | .wW2, x, t => 3 < x ∧ x ≤ 21 + 16 * e.n ∧ t = 157 + 68 * e.n + 4 * e.N - 4 * e.zW - x
  | .tN, x, t => 5 < x ∧ x ≤ 26 + 18 * e.n ∧ t = 163 + 72 * e.n + 4 * e.N - 4 * e.zN - x
  | .tS, x, t => 7 < x ∧ x ≤ 29 + 20 * e.n ∧ t = 169 + 76 * e.n + 4 * e.N - 4 * e.zS - x
  | .H, x, t => (x < 79 + 38 * e.n + 2 * e.N ∧ 12 + 12 * e.n + 4 * e.zO ≤ x ∧ t = x - 12 - 12 * e.n - 4 * e.zO) ∨ (10 + 2 * e.z' ≤ x ∧ t = 188 + 84 * e.n + 8 * e.N - 4 * e.z' + x)
  | .b, x, t => 0 ≤ x ∧ x < 87 + 48 * e.n + 2 * e.N ∧ (t = x + 10 - 12 * e.n ∨ t = 210 + 84 * e.n + 8 * e.N + x)
  | .other, _, _ => False

/-- the same for pulses leaving row y along a column -/
def vb : StCol → Int → Int → Prop
  | .dO, y, t => 13 + 2 * e.N < y ∧ y ≤ 22 + 2 * e.N ∧ t = 89 + 26 * e.n + 4 * e.N - 4 * e.zO - y
  | .lO, y, t => 0 < y ∧ y ≤ 13 + 2 * e.N ∧ t = 167 + 64 * e.n + 6 * e.N - 4 * e.zO - y
  | .dW, y, t => 20 + 2 * e.N < y ∧ y ≤ 22 + 2 * e.N ∧ t = 87 + 26 * e.n + 4 * e.N - 4 * e.zO - y
  | .q, y, t => 19 + 2 * e.N < y ∧ y ≤ 20 + 2 * e.N ∧ t = 155 + 52 * e.n + 6 * e.N - 4 * e.zW - y
  | .lW, y, t => 2 < y ∧ y ≤ 19 + 2 * e.N ∧ t = 173 + 68 * e.n + 6 * e.N - 4 * e.zW - y
  | .dE, y, t => 17 + 2 * e.N < y ∧ y ≤ 22 + 2 * e.N ∧ t = 43 + 10 * e.n + 2 * e.N - 4 * e.zO - y
  | .kE, y, t => 15 + 2 * e.N < y ∧ y ≤ 17 + 2 * e.N ∧ t = 119 + 42 * e.n + 4 * e.N - 4 * e.zE - y
  | .lE, y, t => 8 < y ∧ y ≤ 15 + 2 * e.N ∧ t = 191 + 80 * e.n + 6 * e.N - 4 * e.zE - y
  | .s, y, t => (22 + 2 * e.N ≤ y ∧ t = y - 8 + 6 * e.n - 2 * e.N - 4 * e.zO) ∨ (y < 21 + 2 * e.N ∧ t = 116 + 54 * e.n + 2 * e.N - 4 * e.zN + y)
  | .lN, y, t => 4 < y ∧ y ≤ 21 + 2 * e.N ∧ t = 179 + 72 * e.n + 6 * e.N - 4 * e.zN - y
  | .dS, y, t => (y ≤ 22 + 2 * e.N ∧ t = 39 + 8 * e.n + 2 * e.N - 4 * e.zO - y) ∨ (23 + 2 * e.N < y ∧ t = 163 + 56 * e.n + 6 * e.N - 4 * e.zS - y)
  | .lS, y, t => 6 < y ∧ y ≤ 23 + 2 * e.N ∧ t = 185 + 76 * e.n + 6 * e.N - 4 * e.zS - y
  | .rT, y, t => 11 < y ∧ y ≤ 24 + 2 * e.N ∧ t = 121 + 36 * e.n + 4 * e.N - y
  | .lT, y, t => 11 ≤ y ∧ y < 24 + 2 * e.N ∧ t = 186 + 84 * e.n + 6 * e.N + y
  | .R, y, t => 11 ≤ y ∧ y < 22 + 2 * e.N ∧ t = 176 + 72 * e.n + 6 * e.N + y
  | .litO w, y, t => (0 ≤ y ∧ y < 11 ∧ t = 176 + 74 * e.n + 6 * e.N - 4 * e.zO + 2 * w + y) ∨ (w = e.zO ∧ 11 ≤ y ∧ y < 22 + 2 * e.N ∧ t = 176 + 74 * e.n + 6 * e.N - 2 * w + y)
  | .litW w, y, t => (2 ≤ y ∧ y < 11 ∧ t = 176 + 76 * e.n + 6 * e.N - 4 * e.zW + 2 * w + y) ∨ (w = e.zW ∧ 11 ≤ y ∧ y < 22 + 2 * e.N ∧ t = 176 + 76 * e.n + 6 * e.N - 2 * w + y)
  | .litN w, y, t => (4 ≤ y ∧ y < 11 ∧ t = 176 + 78 * e.n + 6 * e.N - 4 * e.zN + 2 * w + y) ∨ (w = e.zN ∧ 11 ≤ y ∧ y < 22 + 2 * e.N ∧ t = 176 + 78 * e.n + 6 * e.N - 2 * w + y)
  | .litS w, y, t => (6 ≤ y ∧ y < 11 ∧ t = 176 + 80 * e.n + 6 * e.N - 4 * e.zS + 2 * w + y) ∨ (w = e.zS ∧ 11 ≤ y ∧ y < 22 + 2 * e.N ∧ t = 176 + 80 * e.n + 6 * e.N - 2 * w + y)
  | .litE w, y, t => (8 ≤ y ∧ y < 11 ∧ t = 176 + 82 * e.n + 6 * e.N - 4 * e.zE + 2 * w + y) ∨ (w = e.zE ∧ 11 ≤ y ∧ y < 22 + 2 * e.N ∧ t = 176 + 82 * e.n + 6 * e.N - 2 * w + y)
  | .out w, y, t => w = e.z' ∧ 13 + 2 * e.rho ≤ y ∧ y < 22 + 2 * e.N ∧ t = 176 + 84 * e.n + 6 * e.N - 2 * w + y
  | .other, _, _ => False

/-- where the input comes from: even rows run east, even columns run south -/
def before (c p : Int) : Int := if c % 2 = 0 then p - 1 else p + 1

/-- every tile of the square is in one row class and one column class -/
theorem row_total (hN : 0 < e.N) (y : Int) : ∃ r : StRow, r.At e y := by
  by_cases h : 11 ≤ y ∧ y ≤ 19 + 2 * e.N ∧ y % 2 = 1
  · by_cases h1 : y = 11; exact ⟨.y0, h1⟩
    by_cases h2 : y < 13 + 2 * e.N; exact ⟨.tab ((y - 13) / 2), by simp only [StRow.At]; omega⟩
    by_cases h3 : y = 13 + 2 * e.N; exact ⟨.wO, h3⟩
    by_cases h4 : y = 15 + 2 * e.N; exact ⟨.wE2, h4⟩
    by_cases h5 : y = 17 + 2 * e.N; exact ⟨.wE, h5⟩
    exact ⟨.wW2, by simp only [StRow.At]; omega⟩
  · by_cases h1 : y = 0; exact ⟨.yO, h1⟩
    by_cases h2 : y = 2; exact ⟨.yW, h2⟩
    by_cases h3 : y = 4; exact ⟨.yN, h3⟩
    by_cases h4 : y = 6; exact ⟨.yS, h4⟩
    by_cases h5 : y = 8; exact ⟨.yE, h5⟩
    by_cases h6 : y = 20 + 2 * e.N; exact ⟨.wW, h6⟩
    by_cases h7 : y = 21 + 2 * e.N; exact ⟨.tN, h7⟩
    by_cases h8 : y = 22 + 2 * e.N; exact ⟨.H, h8⟩
    by_cases h9 : y = 23 + 2 * e.N; exact ⟨.tS, h9⟩
    by_cases h10 : y = 24 + 2 * e.N; exact ⟨.b, h10⟩
    exact ⟨.other, by simp only [StRow.At]; omega⟩

theorem col_total (hn : 0 < e.n) (x : Int) : ∃ c : StCol, c.At e x := by
  by_cases h : 10 ≤ x ∧ x ≤ 10 + 12 * e.n ∧ x % 2 = 0
  · by_cases h1 : x < 10 + 2 * e.n; exact ⟨.out ((x - 10) / 2), by simp only [StCol.At]; omega⟩
    by_cases h2 : x < 10 + 4 * e.n; exact ⟨.litE ((x - 10 - 2 * e.n) / 2), by simp only [StCol.At]; omega⟩
    by_cases h3 : x < 10 + 6 * e.n; exact ⟨.litS ((x - 10 - 4 * e.n) / 2), by simp only [StCol.At]; omega⟩
    by_cases h4 : x < 10 + 8 * e.n; exact ⟨.litN ((x - 10 - 6 * e.n) / 2), by simp only [StCol.At]; omega⟩
    by_cases h5 : x < 10 + 10 * e.n; exact ⟨.litW ((x - 10 - 8 * e.n) / 2), by simp only [StCol.At]; omega⟩
    by_cases h6 : x < 10 + 12 * e.n; exact ⟨.litO ((x - 10 - 10 * e.n) / 2), by simp only [StCol.At]; omega⟩
    exact ⟨.R, by simp only [StCol.At]; omega⟩
  · by_cases h1 : x = 0; exact ⟨.lT, h1⟩
    by_cases h2 : x = 1; exact ⟨.lO, h2⟩
    by_cases h3 : x = 3; exact ⟨.lW, h3⟩
    by_cases h4 : x = 5; exact ⟨.lN, h4⟩
    by_cases h5 : x = 7; exact ⟨.lS, h5⟩
    by_cases h6 : x = 9; exact ⟨.lE, h6⟩
    by_cases h7 : x = 33 + 22 * e.n; exact ⟨.dE, h7⟩
    by_cases h8 : x = 29 + 20 * e.n; exact ⟨.dS, h8⟩
    by_cases h9 : x = 26 + 18 * e.n; exact ⟨.s, h9⟩
    by_cases h10 : x = 21 + 16 * e.n; exact ⟨.q, h10⟩
    by_cases h11 : x = 79 + 38 * e.n + 2 * e.N; exact ⟨.dO, h11⟩
    by_cases h12 : x = 77 + 38 * e.n + 2 * e.N; exact ⟨.dW, h12⟩
    by_cases h13 : x = 81 + 38 * e.n + 2 * e.N; exact ⟨.kE, h13⟩
    by_cases h14 : x = 87 + 48 * e.n + 2 * e.N; exact ⟨.rT, h14⟩
    exact ⟨.other, by simp only [StCol.At]; omega⟩

/-- facts about the table that omega needs, for one table row -/
theorem Env.Ok.row {e : Env} (ok : e.Ok) (r : Int) (h0 : 0 ≤ r) (h1 : r < e.N) :
    (0 ≤ e.gO r ∧ e.gO r < e.n ∧ 0 ≤ e.gW r ∧ e.gW r < e.n ∧ 0 ≤ e.gE r ∧ e.gE r < e.n ∧ 0 ≤ e.gN r ∧ e.gN r < e.n ∧ 0 ≤ e.gS r ∧ e.gS r < e.n ∧ 0 ≤ e.F r ∧ e.F r < e.n) ∧
    ((e.gO r = e.zO ∧ e.gW r = e.zW ∧ e.gE r = e.zE ∧ e.gN r = e.zN ∧ e.gS r = e.zS) → r = e.rho) ∧
    (r = e.rho → e.gO r = e.zO ∧ e.gW r = e.zW ∧ e.gE r = e.zE ∧ e.gN r = e.zN ∧ e.gS r = e.zS ∧ e.F r = e.z') :=
  ⟨ok.dig r h0 h1, fun h => ok.only r h0 h1 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2, fun h => by subst h; exact ok.fits⟩

/-- the present states and the new one are states -/
theorem Env.Ok.states {e : Env} (ok : e.Ok) : (0 ≤ e.zO ∧ e.zO < e.n) ∧ (0 ≤ e.zW ∧ e.zW < e.n) ∧ (0 ≤ e.zE ∧ e.zE < e.n) ∧ (0 ≤ e.zN ∧ e.zN < e.n) ∧ (0 ≤ e.zS ∧ e.zS < e.n) ∧ (0 ≤ e.z' ∧ e.z' < e.n) := by
  have h := ok.dig _ ok.rho0 ok.rho1
  obtain ⟨a, b, c, d, f, g⟩ := ok.fits
  rw [a, b, c, d, f, g] at h; omega

macro "tiles" : tactic => `(tactic| (simp only [hb, vb, kindAt, outH, outV, StRow.At, StCol.At, Env.B, Env.G, before] at *; (try simp only [iff_false, not_false_eq_true]); (try omega)))

set_option maxHeartbeats 4000000 in
/-- **The pulses along the rows obey the tiles.** -/
theorem h_step (ok : e.Ok) (r : StRow) (c : StCol) (x y t : Int) (hr : r.At e y) (hc : c.At e x) (x0 : 0 ≤ x) (x1 : x < e.B) (y0 : 0 ≤ y) (y1 : y < e.B) (t0 : 0 ≤ t) (t1 : t < e.G) :
    hb e r x (t + 1) ↔ outH (kindAt e r c) (hb e r (before y x) t) (vb e c (before x y) t) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩ := ok.states
  have q0 := ok.rho0
  have q1 := ok.rho1
  cases r with
  | tab r =>
    have ho := ok.row r hr.2.1 hr.2.2
    clear ok
    obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩, only, fits⟩ := ho
    have ey : y % 2 = 1 := by have := hr.1; omega
    simp only [before, ey, show ¬ ((1 : Int) = 0) by omega, ite_false]
    cases c <;> simp only [kindAt] <;> (try split) <;> tiles
  | _ =>
    clear ok
    cases c <;> tiles


set_option maxHeartbeats 4000000 in
/-- **The pulses along the columns obey the tiles.** -/
theorem v_step (ok : e.Ok) (r : StRow) (c : StCol) (x y t : Int) (hr : r.At e y) (hc : c.At e x) (x0 : 0 ≤ x) (x1 : x < e.B) (y0 : 0 ≤ y) (y1 : y < e.B) (t0 : 0 ≤ t) (t1 : t < e.G) :
    vb e c y (t + 1) ↔ outV (kindAt e r c) (hb e r (before y x) t) (vb e c (before x y) t) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩ := ok.states
  have q0 := ok.rho0
  have q1 := ok.rho1
  cases r with
  | tab r =>
    have ho := ok.row r hr.2.1 hr.2.2
    clear ok
    obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩, only, fits⟩ := ho
    have ey : y % 2 = 1 := by have := hr.1; omega
    simp only [before, ey, show ¬ ((1 : Int) = 0) by omega, ite_false]
    cases c <;> simp only [kindAt] <;> (try split) <;> tiles
  | _ =>
    clear ok
    cases c <;> tiles

/-- The square at the start of a round: the pulse of state z on row H and the strobe on row b. Nothing moves along the columns. -/
def startH (n z : Int) : StRow → Int → Prop
  | .H, x => x = 12 + 12 * n + 4 * z
  | .b, x => x = 12 * n - 10
  | _, _ => False

theorem h_start (ok : e.Ok) (_hn : 0 < e.n) (r : StRow) (x y : Int) (hr : r.At e y) (x0 : 0 ≤ x) (x1 : x < e.B) : hb e r x 0 ↔ startH e.n e.zO r x := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩ := ok.states
  have q0 := ok.rho0
  have q1 := ok.rho1
  clear ok
  cases r <;> simp only [startH] <;> tiles

theorem h_end (ok : e.Ok) (_hn : 0 < e.n) (r : StRow) (x y : Int) (hr : r.At e y) (x0 : 0 ≤ x) (x1 : x < e.B) : hb e r x e.G ↔ startH e.n e.z' r x := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩ := ok.states
  have q0 := ok.rho0
  have q1 := ok.rho1
  clear ok
  cases r <;> simp only [startH] <;> tiles

theorem v_start (ok : e.Ok) (_hn : 0 < e.n) (c : StCol) (x y : Int) (hc : c.At e x) (y0 : 0 ≤ y) (y1 : y < e.B) : ¬ vb e c y 0 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩ := ok.states
  have q0 := ok.rho0
  have q1 := ok.rho1
  clear ok
  cases c <;> tiles

theorem v_end (ok : e.Ok) (hn : 0 < e.n) (c : StCol) (x y : Int) (hc : c.At e x) (y0 : 0 ≤ y) (y1 : y < e.B) : ¬ vb e c y e.G := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩ := ok.states
  have q0 := ok.rho0
  have q1 := ok.rho1
  clear ok
  cases c <;> tiles

/-- What a square expects from its neighbours is what they show. -/
theorem edge_west (ok : e.Ok) (w : Env) (okw : w.Ok) (hn : w.n = e.n) (hN : w.N = e.N) (hz : w.zO = e.zW) (r : StRow) (y t : Int) (hr : r.At e y) (even : y % 2 = 0) (t0 : 0 ≤ t) (t1 : t < e.G) :
    hb e r (-1) t ↔ hb w r (e.B - 1) t := by
  have s1 := ok.states; have s2 := okw.states; have q0 := ok.rho0; have q1 := ok.rho1
  clear ok okw
  cases r <;> tiles

theorem edge_east (ok : e.Ok) (w : Env) (okw : w.Ok) (hn : w.n = e.n) (hN : w.N = e.N) (hz : w.zO = e.zE) (r : StRow) (y t : Int) (hr : r.At e y) (odd : y % 2 = 1) (t0 : 0 ≤ t) (t1 : t < e.G) :
    hb e r e.B t ↔ hb w r 0 t := by
  have s1 := ok.states; have s2 := okw.states; have q0 := ok.rho0; have q1 := ok.rho1
  cases r with
  | tab r =>
    have a := (ok.row r hr.2.1 hr.2.2).1
    have b := (okw.row r hr.2.1 (by rw [hN]; exact hr.2.2)).1
    clear ok okw
    tiles
  | _ => clear ok okw; tiles

theorem edge_north (ok : e.Ok) (w : Env) (okw : w.Ok) (hn : w.n = e.n) (hN : w.N = e.N) (hz : w.zO = e.zN) (c : StCol) (x t : Int) (hc : c.At e x) (even : x % 2 = 0) (t0 : 0 ≤ t) (t1 : t < e.G) :
    vb e c (-1) t ↔ vb w c (e.B - 1) t := by
  have s1 := ok.states; have s2 := okw.states; have q0 := ok.rho0; have q1 := ok.rho1; have q2 := okw.rho0
  clear ok okw
  cases c <;> tiles

theorem edge_south (ok : e.Ok) (w : Env) (okw : w.Ok) (hn : w.n = e.n) (hN : w.N = e.N) (hz : w.zO = e.zS) (c : StCol) (x t : Int) (hc : c.At e x) (odd : x % 2 = 1) (t0 : 0 ≤ t) (t1 : t < e.G) :
    vb e c e.B t ↔ vb w c 0 t := by
  have s1 := ok.states; have s2 := okw.states; have q0 := ok.rho0; have q1 := ok.rho1; have q2 := okw.rho0
  clear ok okw
  cases c <;> tiles

#print axioms h_step
#print axioms v_step
end CA
