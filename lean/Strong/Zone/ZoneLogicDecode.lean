import ZoneLogicRaw
import ZoneDevice

/-! # The registers of the zone device and its decoded signals

The bits in which the circuit of `ZoneLogicRaw` keeps a state of the device
of `ZoneControl`, and the named signals of the circuit as tests on that
state. Each statement is checked over a finite domain by the kernel. -/
namespace CA.ZoneLine.Logic
open Rule54Lean Tag SourceMachine
open CA.Echo.Zone
open CA.SerialLine.Logic (Data)
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

instance modeAll (p : Mode → Prop) [∀ m, Decidable (p m)] : Decidable (∀ m, p m) :=
  decidable_of_iff (p .off ∧ p .idle ∧ p .armed ∧ p .wait1 ∧ p .wait2 ∧ p .pend ∧ p .act ∧ p .halted)
    ⟨fun h m => by
      obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
      cases m <;> assumption,
     fun h => ⟨h _,h _,h _,h _,h _,h _,h _,h _⟩⟩

instance dirAll (p : Dir → Prop) [∀ m, Decidable (p m)] : Decidable (∀ m, p m) :=
  decidable_of_iff (p .left ∧ p .right)
    ⟨fun h m => by obtain ⟨h0,h1⟩ := h; cases m <;> assumption,fun h => ⟨h _,h _⟩⟩

/-- Bit `k` of the slot modulo 128. -/
def pb (p : Fin 384) (k : Nat) : Bool := (p.val % 128).testBit k

def idx : Mode → Nat
  | .off => 0 | .idle => 1 | .armed => 2 | .wait1 => 3
  | .wait2 => 4 | .pend => 5 | .act => 6 | .halted => 7

def mb (m : Mode) (k : Nat) : Bool := (idx m).testBit k

/-- The registers of the circuit for a state of the device. The slot modulo
384 is kept as the slot modulo 128 and the slot modulo three. -/
def packed (a : Dev) : Bits where
  ph0 := pb a.ph 0
  ph1 := pb a.ph 1
  ph2 := pb a.ph 2
  ph3 := pb a.ph 3
  ph4 := pb a.ph 4
  ph5 := pb a.ph 5
  ph6 := pb a.ph 6
  t0 := decide (a.ph.val % 3 = 1)
  t1 := decide (a.ph.val % 3 = 2)
  m0 := mb a.c.mode 0
  m1 := mb a.c.mode 1
  m2 := mb a.c.mode 2
  z0 := a.c.g.val.testBit 0
  z1 := a.c.g.val.testBit 1
  j0 := a.c.j4.val.testBit 0
  j1 := a.c.j4.val.testBit 1
  c0 := a.c.cnt.val.testBit 0
  c1 := a.c.cnt.val.testBit 1
  c2 := a.c.cnt.val.testBit 2
  c3 := a.c.cnt.val.testBit 3
  c4 := a.c.cnt.val.testBit 4
  cur := a.c.cur
  stop := a.c.stop
  gen0 := a.c.g0
  pc0 := a.c.pc.val.testBit 0
  pc1 := a.c.pc.val.testBit 1
  pc2 := a.c.pc.val.testBit 2
  r0 := a.c.r0
  r1 := a.c.r1
  r2 := a.c.r2
  r3 := a.c.r3
  r4 := a.c.r4
  q0 := a.d.q.val.testBit 0
  q1 := a.d.q.val.testBit 1
  q2 := a.d.q.val.testBit 2
  q3 := a.d.q.val.testBit 3
  move := decide (a.d.d = .right)
  scan := a.d.scan
  seek := a.d.seek
  run := a.d.run
  tail := a.d.tail
  pad := a.d.pad
  left := a.d.left
  right := a.d.right
  valid := a.d.valid
  payload := a.d.payload
  carry := a.d.carry
  saved := a.d.saved
  hold := a.hold
  l2 := a.l2

def bus (a : Dev) (f l v : Bool) : Bus := ⟨packed a,f,l,v⟩

/-! ### The slot counter -/

theorem count_ok : ∀ p : Fin 384,
    next_ph0 (pb p 0) = pb (p+1) 0 ∧
    next_ph1 (pb p 0) (pb p 1) = pb (p+1) 1 ∧
    next_ph2 (pb p 0) (pb p 1) (pb p 2) = pb (p+1) 2 ∧
    next_ph3 (pb p 0) (pb p 1) (pb p 2) (pb p 3) = pb (p+1) 3 ∧
    next_ph4 (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) = pb (p+1) 4 ∧
    next_ph5 (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) (pb p 5) = pb (p+1) 5 ∧
    next_ph6 (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) (pb p 5) (pb p 6) = pb (p+1) 6 ∧
    next_t0 (decide (p.val % 3 = 1)) (decide (p.val % 3 = 2)) = decide ((p+1).val % 3 = 1) ∧
    next_t1 (decide (p.val % 3 = 1)) = decide ((p+1).val % 3 = 2) ∧
    out_probe (decide (p.val % 3 = 2)) = decide ((p.val+1) % 3 ≠ 0) := by decide +kernel

/-! ### The phase tests -/

theorem phase_ok : ∀ (p : Fin 384) (j : Fin 4),
    at_clock (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) (pb p 5) (pb p 6)
      (decide (p.val % 3 = 1)) (decide (p.val % 3 = 2)) = decide (p.val = 128 ∨ p.val = 256) ∧
    at_time (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) (pb p 5) (pb p 6)
      (decide (p.val % 3 = 2)) = decide (p.val = 2) ∧
    at_pA (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) (pb p 5) (pb p 6)
      (decide (p.val % 3 = 1)) (decide (p.val % 3 = 2)) (j.val.testBit 0) = decide (p.val = pA j.val) ∧
    at_pB (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) (pb p 5) (pb p 6)
      (decide (p.val % 3 = 1)) (decide (p.val % 3 = 2)) (j.val.testBit 0) = decide (p.val = pB j.val) ∧
    at_stop (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) (pb p 5) (pb p 6)
      (decide (p.val % 3 = 1)) (decide (p.val % 3 = 2)) (j.val.testBit 0) = decide (p.val = scl j.val) := by
  decide +kernel

theorem channel_ok : ∀ (p : Fin 384) (g : Fin 3) (cur : Bool),
    at_dummy (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) (pb p 5) (pb p 6)
      (decide (p.val % 3 = 2)) (g.val.testBit 0) (g.val.testBit 1) = decide (p.val = tph g.val true) ∧
    at_mark (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) (pb p 5) (pb p 6)
      (decide (p.val % 3 = 2)) (g.val.testBit 0) (g.val.testBit 1) cur = decide (p.val = tph g.val cur) ∧
    at_park (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) (pb p 5) (pb p 6)
      (decide (p.val % 3 = 2)) cur = decide (p.val = ppk cur) ∧
    at_write (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) (pb p 5) (pb p 6)
      (decide (p.val % 3 = 2)) (g.val.testBit 0) (g.val.testBit 1) cur = decide (p.val = wpre g.val cur) ∧
    at_watch (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) (pb p 5) (pb p 6)
      (decide (p.val % 3 = 1)) (g.val.testBit 0) (g.val.testBit 1) cur = decide (p.val = wph g.val cur) ∧
    at_herald (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) (pb p 5) (pb p 6)
      (decide (p.val % 3 = 2)) (g.val.testBit 0) (g.val.testBit 1) cur = decide (p.val = hph g.val cur) := by
  decide +kernel

theorem read_ok : ∀ (p : Fin 384) (g : Fin 3) (j : Fin 4) (cur g0 : Bool),
    at_read (pb p 0) (pb p 1) (pb p 2) (pb p 3) (pb p 4) (pb p 5) (pb p 6)
      (decide (p.val % 3 = 1)) (decide (p.val % 3 = 2)) (g.val.testBit 0) (g.val.testBit 1)
      (j.val.testBit 0) cur g0 = decide (p.val = rph g.val j.val g0 cur) := by
  decide +kernel

/-! ### The counters and the table of the interpreter -/

theorem one_ok : ∀ n : Fin 18,
    c_one (n.val.testBit 0) (n.val.testBit 1) (n.val.testBit 2) (n.val.testBit 3) (n.val.testBit 4) =
      decide (n.val = 1) := by decide +kernel

theorem park_ok : ∀ n : Fin 6,
    pc_one (n.val.testBit 0) (n.val.testBit 1) (n.val.testBit 2) = decide (n.val = 1) := by
  decide +kernel

/-- A property of the next move, false when there is none. -/
def rom (q : State) (x : Bool) (f : Move State → Bool) : Bool := ((u15 q x).map f).getD false

theorem rom_ok : ∀ (q : State) (x : Bool),
    dead (q.val.testBit 0) (q.val.testBit 1) (q.val.testBit 2) (q.val.testBit 3) x =
      !(u15 q x).isSome ∧
    rom_q0 (q.val.testBit 0) (q.val.testBit 1) (q.val.testBit 2) (q.val.testBit 3) x =
      rom q x (fun z => z.next.val.testBit 0) ∧
    rom_q1 (q.val.testBit 0) (q.val.testBit 1) (q.val.testBit 2) (q.val.testBit 3) x =
      rom q x (fun z => z.next.val.testBit 1) ∧
    rom_q2 (q.val.testBit 0) (q.val.testBit 1) (q.val.testBit 2) (q.val.testBit 3) x =
      rom q x (fun z => z.next.val.testBit 2) ∧
    rom_q3 (q.val.testBit 0) (q.val.testBit 1) (q.val.testBit 2) (q.val.testBit 3) x =
      rom q x (fun z => z.next.val.testBit 3) ∧
    rom_d (q.val.testBit 0) (q.val.testBit 1) (q.val.testBit 2) (q.val.testBit 3) x =
      rom q x (fun z => decide (z.dir = .right)) ∧
    rom_w (q.val.testBit 0) (q.val.testBit 1) (q.val.testBit 2) (q.val.testBit 3) x =
      rom q x (·.write) := by decide +kernel

/-! ### Phase tests that never hold together -/

theorem apart_ok : ∀ (p : Fin 384) (g : Fin 3) (j : Fin 4) (cur : Bool),
    (decide (p.val = wph g.val cur) && decide (p.val = hph g.val cur)) = false ∧
    (decide (p.val = pA j.val) && decide (p.val = tph g.val true)) = false := by decide +kernel

#print axioms count_ok
#print axioms phase_ok
#print axioms channel_ok
#print axioms read_ok
#print axioms rom_ok
#print axioms apart_ok
end CA.ZoneLine.Logic
