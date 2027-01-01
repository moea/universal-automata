import ZoneLogicDecode

/-! # The control step, register by register

Every register of the control part after one slot, as a function of the
mode, of the phase tests and of the registers that it depends on. The phase
tests are Boolean parameters here. `ZoneLogicLatch` compares each function
with the gates that feed the register. -/
namespace CA.ZoneLine.Logic
open CA.Echo.Zone
set_option maxHeartbeats 4000000

/-- A restart or a stop: the second park echo in `wait2`, or a herald in
`act`. -/
def taken (m : Mode) (tA her r4 e : Bool) : Bool :=
  match m with
  | .wait2 => tA && e
  | .act => her && e && r4
  | _ => false

/-- The second park echo of a zone, with a move to make. -/
def enters (m : Mode) (tA e live : Bool) : Bool :=
  match m with | .wait2 => tA && e && live | _ => false

/-- A herald, with a move to make. -/
def launches (m : Mode) (her r4 e live : Bool) : Bool :=
  match m with | .act => her && e && r4 && live | _ => false

def modeN (m : Mode) (clk tim tA tB mrk her c1 p1 q1 r4 e live pulse : Bool) : Mode :=
  match m with
  | .off => if pulse then .idle else .off
  | .idle => if clk && e then .armed else .idle
  | .armed => if tim then .wait1 else .armed
  | .wait1 => if (if q1 then tA else tB) && e then .wait2 else .wait1
  | .wait2 => if tA && e then (if live then .pend else .halted) else .wait2
  | .pend => if mrk && c1 then (if p1 then .idle else .act) else .pend
  | .act => if her && e && r4 then (if live then .pend else .halted) else .act
  | .halted => .halted

def gN (m : Mode) (clk e : Bool) (g : Fin 3) : Fin 3 :=
  match m with | .idle => if clk && e then g+1 else g | _ => g

def jN (m : Mode) (clk e : Bool) (j : Fin 4) : Fin 4 :=
  match m with | .idle => if clk && e then j+1 else j | _ => j

def cntN (m : Mode) (tA tB dum mrk her q1 r4 e live : Bool) (n : Fin 18) : Fin 18 :=
  match m with
  | .wait1 => if (if q1 then tA else tB) && e then (if q1 then 17 else 5) else n
  | .wait2 => if tA && e then (if live then 5 else n) else if dum then dec18 n else n
  | .pend => if mrk then dec18 n else n
  | .act => if her && e && r4 && live then 5 else n
  | _ => n

def curN (m : Mode) (tA her r4 e live cur : Bool) : Bool :=
  if enters m tA e live then false else if launches m her r4 e live then !cur else cur

def stopN (m : Mode) (tA stp wat her r4 e live stop : Bool) : Bool :=
  match m with
  | .wait2 => if tA && e && live then false else stop
  | .pend => stop || (stp && e)
  | .act => if wat then stop else if her && e && r4 then stop else stop || (stp && e)
  | _ => stop

def g0N (m : Mode) (tA her r4 e live g0 : Bool) : Bool :=
  if enters m tA e live then true else if launches m her r4 e live then false else g0

def pcN (m : Mode) (tA her r4 e live cur stop : Bool) (j : Fin 4) (n : Fin 6) : Fin 6 :=
  if enters m tA e live then 0
  else if launches m her r4 e live then
    (if n.val ≠ 0 then (if j.val = 0 then dec6 n else 1)
     else if stop = true ∧ cur = decide (j.val = 0) then 5 else 0)
  else n

/-- A bit of the shift register; `s` is the bit that moves into it. -/
def rN (m : Mode) (mrk wat c1 s r : Bool) : Bool :=
  match m with
  | .pend => if mrk && c1 then false else r
  | .act => if wat then s else r
  | _ => r

/-! ### Agreement with `cstep` -/

variable (c : Ctl) (ph : Nat) (e live pulse : Bool)

/-- The phase tests, for a state of the control part. -/
abbrev sClk := decide (ph = 128 ∨ ph = 256)
abbrev sTim := decide (ph = 2)
abbrev sA := decide (ph = pA c.j4.val)
abbrev sB := decide (ph = pB c.j4.val)
abbrev sStp := decide (ph = scl c.j4.val)
abbrev sDum := decide (ph = tph c.g.val true)
abbrev sMrk := decide (ph = tph c.g.val c.cur)
abbrev sPrk := decide (ph = ppk c.cur)
abbrev sWat := decide (ph = wph c.g.val c.cur)
abbrev sHer := decide (ph = hph c.g.val c.cur)

theorem dec_one (n : Fin 18) (h : n.val = 1) : dec18 n = 0 := by
  apply Fin.ext; show n.val-1 = 0; omega

/-- The step of the control part is the step of its registers. -/
theorem cstep_eq (apart : (sWat c ph && sHer c ph) = false) :
    cstep c ph e live pulse =
      (⟨modeN c.mode (sClk ph) (sTim ph) (sA c ph) (sB c ph) (sMrk c ph) (sHer c ph)
          (decide (c.cnt.val = 1)) (decide (c.pc.val = 1)) (decide (c.j4.val = 1)) c.r4 e live pulse,
        gN c.mode (sClk ph) e c.g, jN c.mode (sClk ph) e c.j4,
        cntN c.mode (sA c ph) (sB c ph) (sDum c ph) (sMrk c ph) (sHer c ph)
          (decide (c.j4.val = 1)) c.r4 e live c.cnt,
        curN c.mode (sA c ph) (sHer c ph) c.r4 e live c.cur,
        stopN c.mode (sA c ph) (sStp c ph) (sWat c ph) (sHer c ph) c.r4 e live c.stop,
        g0N c.mode (sA c ph) (sHer c ph) c.r4 e live c.g0,
        pcN c.mode (sA c ph) (sHer c ph) c.r4 e live c.cur c.stop c.j4 c.pc,
        rN c.mode (sMrk c ph) (sWat c ph) (decide (c.cnt.val = 1)) e c.r0,
        rN c.mode (sMrk c ph) (sWat c ph) (decide (c.cnt.val = 1)) c.r0 c.r1,
        rN c.mode (sMrk c ph) (sWat c ph) (decide (c.cnt.val = 1)) c.r1 c.r2,
        rN c.mode (sMrk c ph) (sWat c ph) (decide (c.cnt.val = 1)) c.r2 c.r3,
        rN c.mode (sMrk c ph) (sWat c ph) (decide (c.cnt.val = 1)) c.r3 c.r4⟩,
       ⟨taken c.mode (sA c ph) (sHer c ph) c.r4 e && !live,
        taken c.mode (sA c ph) (sHer c ph) c.r4 e && live⟩) := by
  obtain ⟨m,g,j4,cnt,cur,stop,g0,pc,r0,r1,r2,r3,r4⟩ := c
  cases m
  case off => cases pulse <;> rfl
  case halted => rfl
  case armed =>
    by_cases h : ph = 2 <;>
      simp [cstep,h,modeN,gN,jN,cntN,curN,stopN,g0N,pcN,rN,taken,enters,launches,quiet]
  case idle =>
    by_cases h : ph = 128 ∨ ph = 256 <;> cases e <;>
      simp [cstep,h,modeN,gN,jN,cntN,curN,stopN,g0N,pcN,rN,taken,enters,launches,quiet]
  case wait1 =>
    by_cases k : j4.val = 1
    · by_cases h : ph = pA j4.val <;> cases e <;>
        simp [cstep,k,h,modeN,gN,jN,cntN,curN,stopN,g0N,pcN,rN,taken,enters,launches,quiet] <;>
        simp_all
    · by_cases h : ph = pB j4.val <;> cases e <;>
        simp [cstep,k,h,modeN,gN,jN,cntN,curN,stopN,g0N,pcN,rN,taken,enters,launches,quiet]
  case wait2 =>
    by_cases h : ph = pA j4.val <;> by_cases d : ph = tph g.val true <;> cases e <;> cases live <;>
      simp [cstep,d,h,modeN,gN,jN,cntN,curN,stopN,g0N,pcN,rN,taken,enters,launches,quiet]
    all_goals simp_all
  case pend =>
    by_cases h : ph = tph g.val cur <;> by_cases k : cnt.val = 1 <;>
      simp [cstep,stopNext,h,k,modeN,gN,jN,cntN,curN,stopN,g0N,pcN,rN,taken,enters,launches,quiet]
    all_goals simp_all [dec_one]
  case act =>
    by_cases w : ph = wph g.val cur
    · have nh : ph ≠ hph g.val cur := by
        intro h
        have a1 : decide (ph = wph g.val cur) = true := decide_eq_true w
        have a2 : decide (ph = hph g.val cur) = true := decide_eq_true h
        have a3 : (decide (ph = wph g.val cur) && decide (ph = hph g.val cur)) = false := apart
        rw [a1,a2] at a3
        exact absurd a3 (by decide)
      simp [cstep,modeN,gN,jN,cntN,curN,stopN,g0N,pcN,rN,taken,enters,launches,quiet,w]
      simp_all
    · by_cases h : ph = hph g.val cur <;> cases e <;> cases r4 <;> cases live <;>
        simp [cstep,stopNext,launch,w,h,modeN,gN,jN,cntN,curN,stopN,g0N,pcN,rN,taken,enters,launches,quiet]
      all_goals simp_all

#print axioms cstep_eq
end CA.ZoneLine.Logic
