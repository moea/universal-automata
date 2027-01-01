import ZoneData
import LogicCore

/-! # The zone controller

A finite device for the zone schedule. In each slot it receives an enable
pulse and the raw reply of the port, and it has a write pin, a query pin and
an alarm pin. Its registers are the slot modulo 384, a mode, the zone index
modulo three and modulo four, a counter of phase occurrences, three flags, a
park counter, a shift register of five bits, and the registers of the serial
interpreter with two one-bit latches. The write of a slot is decided in the
slot before, from the registers alone. -/
namespace CA.Echo.Zone
open Stream15
open Rule54Lean Tag SourceMachine
open CA.SerialLine.Logic (Data)

inductive Mode where
  | off | idle | armed | wait1 | wait2 | pend | act | halted
  deriving DecidableEq

/-- The control registers. -/
structure Ctl where
  mode : Mode := .off
  g : Fin 3 := 0
  j4 : Fin 4 := 0
  cnt : Fin 18 := 0
  cur : Bool := false
  stop : Bool := false
  g0 : Bool := false
  pc : Fin 6 := 0
  r0 : Bool := false
  r1 : Bool := false
  r2 : Bool := false
  r3 : Bool := false
  r4 : Bool := false

structure Out where
  alarm : Bool
  rst : Bool

def quiet : Out := ⟨false,false⟩

/-! Phases as functions of the zone index modulo three (`g`) and modulo
four (`j`). -/
def chan (cur : Bool) : Nat := if cur = true then 192 else 0
def pA (j : Nat) : Nat := if j % 2 = 1 then 262 else 134
def pB (j : Nat) : Nat := if j % 2 = 1 then 70 else 326
def scl (j : Nat) : Nat := if j % 2 = 1 then 259 else 131
/-- The slot before a marker of the channel. -/
def tph (g : Nat) (cur : Bool) : Nat := 8+3*g+chan cur
/-- The slot before a park pulse of the channel. -/
def ppk (cur : Bool) : Nat := 5+chan cur
def wph (g : Nat) (cur : Bool) : Nat := 73+3*g+chan cur
def hph (g : Nat) (cur : Bool) : Nat := 137+3*g+chan cur
/-- The phase at which the interpreter samples. -/
def rph (g j : Nat) (g0 cur : Bool) : Nat :=
  if g0 = true then (if j % 2 = 1 then 274 else 146)+3*((g+2)%3) else 146+3*g+chan (!cur)
/-- The slot before a data write of the channel. -/
def wpre (g : Nat) (cur : Bool) : Nat := 17+3*g+chan cur

def dec18 (n : Fin 18) : Fin 18 := ⟨n.val-1,by have := n.isLt; omega⟩
def dec6 (n : Fin 6) : Fin 6 := ⟨n.val-1,by have := n.isLt; omega⟩

/-- The registers after a herald: the pending marker and its park counter,
five for the first park pulse and one for the last. -/
def launch (c : Ctl) : Ctl :=
  {c with mode := .pend, cnt := 5, cur := !c.cur, g0 := false, pc := if c.pc.val ≠ 0 then (if c.j4.val = 0 then dec6 c.pc else 1) else (if c.stop = true ∧ c.cur = decide (c.j4.val = 0) then 5 else 0)}

def stopNext (c : Ctl) (ph : Nat) (e : Bool) : Bool :=
  c.stop || (decide (ph = scl c.j4.val) && e)

/-- One slot of the control part. `e` is the echo bit, `live` says that the
interpreter holds a frame with a defined move, `pulse` is the enable pin. -/
def cstep (c : Ctl) (ph : Nat) (e live pulse : Bool) : Ctl × Out :=
  match c.mode with
  | .off => if pulse = true then ({c with mode := .idle},quiet) else (c,quiet)
  | .idle =>
    if (ph = 128 ∨ ph = 256) ∧ e = true then ({c with mode := .armed, g := c.g+1, j4 := c.j4+1},quiet)
    else (c,quiet)
  | .armed => if ph = 2 then ({c with mode := .wait1},quiet) else (c,quiet)
  | .wait1 =>
    if ph = (if c.j4.val = 1 then pA c.j4.val else pB c.j4.val) ∧ e = true then
      ({c with mode := .wait2, cnt := if c.j4.val = 1 then 17 else 5},quiet)
    else (c,quiet)
  | .wait2 =>
    if ph = pA c.j4.val ∧ e = true then
      if live = true then ({c with mode := .pend, cnt := 5, cur := false, stop := false, g0 := true, pc := 0},⟨false,true⟩)
      else ({c with mode := .halted},⟨true,false⟩)
    else if ph = tph c.g.val true then ({c with cnt := dec18 c.cnt},quiet)
    else (c,quiet)
  | .pend =>
    if ph = tph c.g.val c.cur then
      if c.cnt.val = 1 then
        ({c with mode := if c.pc.val = 1 then .idle else .act, cnt := 0, stop := stopNext c ph e, r0 := false, r1 := false, r2 := false, r3 := false, r4 := false},quiet)
      else ({c with cnt := dec18 c.cnt, stop := stopNext c ph e},quiet)
    else ({c with stop := stopNext c ph e},quiet)
  | .act =>
    if ph = wph c.g.val c.cur then
      ({c with r0 := e, r1 := c.r0, r2 := c.r1, r3 := c.r2, r4 := c.r3},quiet)
    else if ph = hph c.g.val c.cur ∧ e = true ∧ c.r4 = true then
      if live = true then (launch c,⟨false,true⟩) else ({c with mode := .halted},⟨true,false⟩)
    else ({c with stop := stopNext c ph e},quiet)
  | .halted => (c,quiet)

/-- The write of the next slot, as far as the control part decides it. -/
def cdecide (c : Ctl) (ph : Nat) : Bool :=
  match c.mode with
  | .armed => decide (ph = 2)
  | .wait2 => decide (c.cnt.val = 1 ∧ ph = tph c.g.val true)
  | .pend => decide (c.cnt.val = 1 ∧
      (ph = tph c.g.val c.cur ∨ ((c.pc.val = 1 ∨ c.pc.val = 5) ∧ ph = ppk c.cur)))
  | _ => false

/-! ### The device -/

/-- The interpreter holds a frame with a defined move. -/
def live (d : Data) : Bool := (u15 d.q d.scan).isSome

/-- Restart of the interpreter on the move of its frame. -/
def relaunch (d : Data) : Data :=
  match u15 d.q d.scan with
  | none => d
  | some z => {d with q := z.next, d := z.dir, carry := z.write, seek := true}

structure Dev where
  ph : Fin 384 := 0
  c : Ctl := {}
  d : Data := {}
  hold : Bool := false
  l2 : Bool := false
  wr : Bool := false

namespace Dev

/-- The interpreter samples in this slot. -/
def sampling (a : Dev) : Bool := decide (a.ph.val = rph a.c.g.val a.c.j4.val a.c.g0 a.c.cur)

def ctl (a : Dev) (pulse r : Bool) : Ctl × Out := cstep a.c a.ph.val (!r) (live a.d) pulse

/-- The write of the next slot. -/
def decision (a : Dev) : Bool :=
  cdecide a.c a.ph.val || (decide (a.ph.val = wpre a.c.g.val a.c.cur) && a.l2)

/-- One slot. `r` is the raw reply of the port: false when the slot was
queried and carried an echo. -/
def next (a : Dev) (pulse r : Bool) : Dev where
  ph := a.ph+1
  c := (a.ctl pulse r).1
  d := if (a.ctl pulse r).2.rst = true then relaunch a.d
       else if a.sampling = true then a.d.sample (!r) else a.d
  hold := if (a.ctl pulse r).2.rst = true then false
          else if a.sampling = true then a.d.sent (!r) else a.hold
  l2 := if (a.ctl pulse r).2.rst = true then false
        else if a.sampling = true then a.hold else a.l2
  wr := a.decision

def alarm (a : Dev) (pulse r : Bool) : Bool := (a.ctl pulse r).2.alarm
def query (a : Dev) : Bool := decide (a.ph.val % 3 ≠ 0)

end Dev

/-- The device from slot zero. The enable pulse comes in slot `e`. -/
def runDev (s : Dev) (e : Nat) (r : Nat → Bool) : Nat → Dev
  | 0 => s
  | q+1 => (runDev s e r q).next (decide (q = e)) (r q)

/-- The write in slot `q`. -/
def wout (s : Dev) (e : Nat) (r : Nat → Bool) (q : Nat) : Bool := (runDev s e r q).wr

/-- The alarm in slot `q`. -/
def aout (s : Dev) (e : Nat) (r : Nat → Bool) (q : Nat) : Bool :=
  (runDev s e r q).alarm (decide (q = e)) (r q)

theorem run_phase (s : Dev) (e : Nat) (r : Nat → Bool) (q : Nat) :
    (runDev s e r q).ph.val = (s.ph.val+q) % 384 := by
  induction q with
  | zero => have := s.ph.isLt; show s.ph.val = _; omega
  | succ q ih =>
    show ((runDev s e r q).ph+1).val = _
    rw [Fin.val_add,ih]
    show (_+1 % 384) % 384 = _
    omega

/-! ### The control step, mode by mode -/

section
variable (c : Ctl) (ph : Nat) (e live pulse : Bool)

theorem off_fire (hm : c.mode = .off) (hp : pulse = true) :
    cstep c ph e live pulse = ({c with mode := .idle},quiet) := by
  unfold cstep; rw [hm]; exact if_pos hp

theorem off_stay (hm : c.mode = .off) (hp : pulse = false) :
    cstep c ph e live pulse = (c,quiet) := by
  unfold cstep; rw [hm]; exact if_neg (by rw [hp]; decide)

theorem idle_fire (hm : c.mode = .idle) (hp : ph = 128 ∨ ph = 256) (he : e = true) :
    cstep c ph e live pulse = ({c with mode := .armed, g := c.g+1, j4 := c.j4+1},quiet) := by
  unfold cstep; rw [hm]; exact if_pos ⟨hp,he⟩

theorem idle_stay (hm : c.mode = .idle) (no : ¬((ph = 128 ∨ ph = 256) ∧ e = true)) :
    cstep c ph e live pulse = (c,quiet) := by
  unfold cstep; rw [hm]; exact if_neg no

theorem armed_fire (hm : c.mode = .armed) (hp : ph = 2) :
    cstep c ph e live pulse = ({c with mode := .wait1},quiet) := by
  unfold cstep; rw [hm]; exact if_pos hp

theorem armed_stay (hm : c.mode = .armed) (hp : ph ≠ 2) :
    cstep c ph e live pulse = (c,quiet) := by
  unfold cstep; rw [hm]; exact if_neg hp

theorem wait1_fire (hm : c.mode = .wait1)
    (hp : ph = (if c.j4.val = 1 then pA c.j4.val else pB c.j4.val)) (he : e = true) :
    cstep c ph e live pulse =
      ({c with mode := .wait2, cnt := if c.j4.val = 1 then 17 else 5},quiet) := by
  unfold cstep; rw [hm]; exact if_pos ⟨hp,he⟩

theorem wait1_stay (hm : c.mode = .wait1)
    (no : ¬(ph = (if c.j4.val = 1 then pA c.j4.val else pB c.j4.val) ∧ e = true)) :
    cstep c ph e live pulse = (c,quiet) := by
  unfold cstep; rw [hm]; exact if_neg no

theorem wait2_live (hm : c.mode = .wait2) (hp : ph = pA c.j4.val) (he : e = true)
    (hl : live = true) :
    cstep c ph e live pulse = ({c with mode := .pend, cnt := 5, cur := false, stop := false, g0 := true, pc := 0},⟨false,true⟩) := by
  unfold cstep; rw [hm]; exact (if_pos ⟨hp,he⟩).trans (if_pos hl)

theorem wait2_dead (hm : c.mode = .wait2) (hp : ph = pA c.j4.val) (he : e = true)
    (hl : live = false) :
    cstep c ph e live pulse = ({c with mode := .halted},⟨true,false⟩) := by
  unfold cstep; rw [hm]; exact (if_pos ⟨hp,he⟩).trans (if_neg (by rw [hl]; decide))

theorem wait2_tick (hm : c.mode = .wait2) (no : ¬(ph = pA c.j4.val ∧ e = true))
    (hp : ph = tph c.g.val true) :
    cstep c ph e live pulse = ({c with cnt := dec18 c.cnt},quiet) := by
  unfold cstep; rw [hm]; exact (if_neg no).trans (if_pos hp)

theorem wait2_stay (hm : c.mode = .wait2) (no : ¬(ph = pA c.j4.val ∧ e = true))
    (hp : ph ≠ tph c.g.val true) : cstep c ph e live pulse = (c,quiet) := by
  unfold cstep; rw [hm]; exact (if_neg no).trans (if_neg hp)

theorem pend_fire (hm : c.mode = .pend) (hp : ph = tph c.g.val c.cur) (ht : c.cnt.val = 1) :
    cstep c ph e live pulse = ({c with mode := if c.pc.val = 1 then .idle else .act, cnt := 0, stop := stopNext c ph e, r0 := false, r1 := false, r2 := false, r3 := false, r4 := false},quiet) := by
  unfold cstep; rw [hm]; exact (if_pos hp).trans (if_pos ht)

theorem pend_tick (hm : c.mode = .pend) (hp : ph = tph c.g.val c.cur) (ht : c.cnt.val ≠ 1) :
    cstep c ph e live pulse = ({c with cnt := dec18 c.cnt, stop := stopNext c ph e},quiet) := by
  unfold cstep; rw [hm]; exact (if_pos hp).trans (if_neg ht)

theorem pend_stay (hm : c.mode = .pend) (hp : ph ≠ tph c.g.val c.cur) :
    cstep c ph e live pulse = ({c with stop := stopNext c ph e},quiet) := by
  unfold cstep; rw [hm]; exact if_neg hp

theorem act_shift (hm : c.mode = .act) (hp : ph = wph c.g.val c.cur) :
    cstep c ph e live pulse = ({c with r0 := e, r1 := c.r0, r2 := c.r1, r3 := c.r2, r4 := c.r3},quiet) := by
  unfold cstep; rw [hm]; exact if_pos hp

theorem act_live (hm : c.mode = .act) (hw : ph ≠ wph c.g.val c.cur)
    (hp : ph = hph c.g.val c.cur) (he : e = true) (h4 : c.r4 = true) (hl : live = true) :
    cstep c ph e live pulse = (launch c,⟨false,true⟩) := by
  unfold cstep; rw [hm]
  exact ((if_neg hw).trans (if_pos ⟨hp,he,h4⟩)).trans (if_pos hl)

theorem act_dead (hm : c.mode = .act) (hw : ph ≠ wph c.g.val c.cur)
    (hp : ph = hph c.g.val c.cur) (he : e = true) (h4 : c.r4 = true) (hl : live = false) :
    cstep c ph e live pulse = ({c with mode := .halted},⟨true,false⟩) := by
  unfold cstep; rw [hm]
  exact ((if_neg hw).trans (if_pos ⟨hp,he,h4⟩)).trans (if_neg (by rw [hl]; decide))

theorem act_stay (hm : c.mode = .act) (hw : ph ≠ wph c.g.val c.cur)
    (no : ¬(ph = hph c.g.val c.cur ∧ e = true ∧ c.r4 = true)) :
    cstep c ph e live pulse = ({c with stop := stopNext c ph e},quiet) := by
  unfold cstep; rw [hm]
  exact (if_neg hw).trans (if_neg no)

theorem halted_stay (hm : c.mode = .halted) : cstep c ph e live pulse = (c,quiet) := by
  unfold cstep; rw [hm]

end

#print axioms run_phase
end CA.Echo.Zone
