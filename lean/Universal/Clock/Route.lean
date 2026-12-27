/- Coordinates of the twelve runs. Every legal cable takes exactly four periods. -/
import Universal.Clock.Four

namespace CA.Clock
set_option maxHeartbeats 4000000
abbrev Pt := Int × Int
def pitch (n : Int) := 64 * n
def side (n : Int) := 6400 * n
def delay (n : Int) := 4 * side n
def anchor (n i : Int) := 50 * pitch n + 64 * i
def station (n v : Int) : Pt := (anchor n v, anchor n (-v))

-- Indexed edges, one period at a time. true denotes vertical.
structure Cable where
  num : Int
  src : Int
  dst : Int
  send : Bool
  recv : Bool
  dx : Int
  dy : Int
  deriving DecidableEq, Repr

structure Fits (n : Int) (e : Cable) : Prop where
  id : 0 ≤ e.num ∧ e.num < n
  start : 0 ≤ e.src ∧ e.src < n
  stop : 0 ≤ e.dst ∧ e.dst < n
  x : e.dx = -1 ∨ e.dx = 0 ∨ e.dx = 1
  y : e.dy = -1 ∨ e.dy = 0 ∨ e.dy = 1

def move (n d : Int) : Int := if d = -1 then -side n else if d = 1 then side n else 0
def u (m d : Int) := if d = -1 then 65*m else if d = 1 then 95*m else 80*m
def l (m d : Int) := if d = -1 then -10*m else if d = 1 then 70*m else 30*m
def v (m d : Int) := if d = -1 then 10*m else if d = 1 then 130*m else 70*m
def w (m d : Int) := if d = -1 then -65*m else if d = 1 then 105*m else 20*m
def xs (n : Int) (e : Cable) : Nat → Int
  | 0 => anchor n e.src
  | 1 => u (pitch n) e.dx + 64*e.num + 8
  | 2 => l (pitch n) e.dx + 64*e.num + 13
  | 3 => v (pitch n) e.dx + 64*e.num + 20
  | 4 => w (pitch n) e.dx + 64*e.num + 25
  | 5 => move n e.dx + anchor n e.dst - (if e.recv then 0 else 4)
  | _ => move n e.dx + anchor n e.dst
def ys (n : Int) (e : Cable) : Nat → Int
  | 0 => anchor n (-e.src)
  | 1 => anchor n (-e.src) + (if e.send then 4 else 0)
  | 2 => u (pitch n) e.dy + 64*e.num + 13
  | 3 => l (pitch n) e.dy + 64*e.num + 8
  | 4 => v (pitch n) e.dy + 64*e.num + 25
  | 5 => w (pitch n) e.dy + 64*e.num + 20
  | _ => move n e.dy + anchor n (-e.dst)

-- Leg i goes from corner i to corner i+1.
def pt (n : Int) (e : Cable) (i : Nat) : Pt := (xs n e (i/2), ys n e ((i+1)/2))
def vert (i : Nat) : Bool := i % 2 == 0
def dir (i : Nat) : Int := if i = 3 ∨ i = 4 ∨ i = 7 ∨ i = 8 then -1 else 1
def par (b : Bool) (p : Pt) := if b then p.2 else p.1
def perp (b : Bool) (p : Pt) := if b then p.1 else p.2
def speed (b : Bool) (p : Pt) : Int := if perp b p % 2 = 0 then 1 else -1
def len (n : Int) (e : Cable) (i : Nat) :=
  dir i * (par (vert i) (pt n e (i+1)) - par (vert i) (pt n e i))
def tm (n : Int) (e : Cable) : Nat → Int
  | 0 => 0
  | k+1 => tm n e k + len n e k

variable {n : Int} {e : Cable}
theorem Fits.pos (h : Fits n e) : 0 < n := by have := h.id; omega

theorem Fits.total (h : Fits n e) : tm n e 12 = delay n := by
  have xx := h.x
  have yy := h.y
  simp [tm, len, pt, vert, par, dir, xs, ys, anchor, move, u, v, l, w, pitch, delay, side]
  rcases xx with hx|hx|hx <;> rcases yy with hy|hy|hy <;> simp [hx,hy] <;> omega

theorem cases12 (i : Nat) (hi : i < 12) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
theorem Fits.leg (h : Fits n e) (i : Nat) (hi : i < 12) :
    perp (vert i) (pt n e i) = perp (vert i) (pt n e (i+1)) ∧
    speed (vert i) (pt n e i) = dir i ∧
    0 ≤ len n e i ∧ len n e i < side n - 5 ∧
    (len n e i = 0 → (i = 0 ∧ e.send = false) ∨ (i = 11 ∧ e.recv = true)) := by
  have a := h.id
  have b := h.start
  have c := h.stop
  have d := h.x
  have f := h.y
  rcases cases12 i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [speed, len, pt, vert, par, perp, dir, xs, ys, anchor, move, u, v, l, w, pitch, side] <;>
    (repeat' first | split) <;> first | omega | (simp_all only [Bool.not_eq_true, imp_true_iff, and_true]; omega)
end CA.Clock
