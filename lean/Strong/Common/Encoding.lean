import Certify

/-! Relate the physically placed gate DAG to the serial machine. Bit
positions in the environment follow Board.lean. Only the directional
projection of the previous letter is kept. -/
namespace CA.Board
open Rule54Lean Tag SourceMachine Stream15 Stream15.Controller
def control (e : Env) := code (e 6) (e 7) (e 8) (e 9)
-- The selected bank returns active-low signals. Certify.lean proves
-- node_seen, node_lo, node_hi and node_end at these DAG indices.
abbrev sampleValid := v367
abbrev sampleLeft := v385
abbrev sampleRight := v394
abbrev sampleLast := v376

def sampled (e : Env) : Sample :=
  if sampleValid e then some ((sampleLeft e,sampleRight e),sampleLast e) else none

def command (e : Env) := (v560 e,v563 e,v576 e,v587 e)
def outputs (v : Sample) := (valid v,last v,(side v).1,(side v).2)
def bits (e : Env) := (e 13,e 14,e 15,e 16,e 17)
def flags : Mode → Bool × Bool × Bool × Bool × Bool
  | .wait _ => (true,false,false,false,false)
  | .run _ _ => (false,true,false,false,false)
  | .flush _ _ => (false,false,true,false,false)
  | .tail _ => (false,false,false,true,false)
  | .pad => (false,false,false,false,true)
  | .done => (false,false,false,false,false)

def agree (e : Env) (d : Dir) : Mode → Prop
  | .wait w | .tail w => e 19=w
  | .run w x | .flush w x => e 19=w ∧ e 18=carry d x
  | .pad | .done => True

structure Enc (e : Env) (c : Core) : Prop where
  state : control e = c.hd.q.val
  scan : enters c.s=false → e 10=c.hd.scan
  dir : e 12=decide (c.d=.right)
  step : bits e=flags c.s
  data : agree e c.d c.s

def armed (e : Env) := e 4=true ∧ e 5=false
def follows (e b : Env) := ∀ i, 2≤i → i<48 → b i=feedback e i

theorem copy_control {e b : Env} (h : follows e b) (boot : e 48=false)
    (idle : v107 e=false) : control b=control e := by
  unfold control
  rw [h 6 (by decide) (by decide),h 7 (by decide) (by decide),
      h 8 (by decide) (by decide),h 9 (by decide) (by decide)]
  simp only [reg_q0,reg_q1,reg_q2,reg_q3,boot,idle,Bool.false_eq_true,ite_false]

theorem action_of (e : Env) (c : Core) (rep : Enc e c)
    (ready : c.s=.done) (edge : v16 e=true) :
    out_halt e = true ↔ u15 c.hd.q c.hd.scan=none := by
  have u := u15_unique_halt c.hd.q c.hd.scan
  have z := rep.scan (by rw [ready]; rfl)
  rw [port_halt]
  change (v16 e && decide (control e=9) && e 10)=true ↔ _
  rw [edge,rep.state,z]
  rw [←Option.isNone_iff_eq_none, u]
  simp [Fin.ext_iff]; intro; rfl

theorem rom_value (e : Env) (c : Core) (rep : Enc e c)
    (ready : c.s=.done) (u : Move State) (instr : u15 c.hd.q c.hd.scan = some u)
    (f : Move State → Bool) : rom (e 6) (e 7) (e 8) (e 9) (e 10) f = f u := by
  have st := rep.state
  unfold control at st
  unfold rom
  rw [rep.scan (by rw [ready]; rfl)]
  simp [st,instr]

theorem code_bits : ∀ q : State,
    code (q.val.testBit 0) (q.val.testBit 1) (q.val.testBit 2) (q.val.testBit 3) = q.val :=
  by decide +kernel

theorem reset {e b : Env} {c : Core} (h : follows e b) (no : e 48=false)
    (rep : Enc e c) (ready : c.s=.done) (edge : v16 e=true)
    (u : Move State) (instr : u15 c.hd.q c.hd.scan=some u) :
    Enc b ⟨⟨u.next,false⟩,u.dir,.wait u.write⟩ ∧ command e=outputs none := by
  have go : v107 e=true := by
    have q := action_of e c rep ready edge
    rw [instr] at q
    have ne : v98 e=false := by
      change v98 e=true ↔ _ at q
      simp_all only [reduceCtorEq,iff_false,Bool.not_eq_true]
    rw [node_begin,edge,ne]; rfl
  have st := rep.step
  rw [ready] at st
  simp only [bits,flags,Prod.mk.injEq] at st
  have off : v358 e=false := by simp [node_listen,edge]
  have f := rom_value e c rep ready u instr
  have t (j : Nat) (hj : 2≤j) (hk : j<48) := h j hj hk
  obtain ⟨r0,r1,r2,r3,r4⟩ := st
  have grab : v405 e=false := by simp [node_grab,off]
  constructor
  · constructor
    · unfold control
      rw [t 6 (by decide) (by decide),t 7 (by decide) (by decide),
          t 8 (by decide) (by decide),t 9 (by decide) (by decide)]
      simp only [reg_q0,reg_q1,reg_q2,reg_q3,no,go,Bool.false_eq_true,ite_false,ite_true,
        node_t0,node_t1,node_t2,node_t3,edge,Bool.true_and,f,code_bits]
    · intro k; contradiction
    · rw [t 12 (by decide) (by decide),reg_right,node_direction,go,edge,f]; rfl
    · unfold bits
      rw [t 13 (by decide) (by decide),t 14 (by decide) (by decide),
          t 15 (by decide) (by decide),t 16 (by decide) (by decide),t 17 (by decide) (by decide)]
      simp [reg_wait,reg_run,reg_flush,reg_tail,reg_pad,go,off,grab,r1,r2,r3,r4,flags]
    · change b 19 = _
      rw [t 19 (by decide) (by decide),reg_w,go,node_write,edge,f]; rfl
  · simp [command,node_cmdV,node_cmdE,node_cmdL,node_cmdR,off,outputs,valid,side,last,zero]


set_option maxHeartbeats 4000000
theorem copy {e b : Env} {c : Core} (h : follows e b) (no : e 48=false)
    (rep : Enc e c) (off : v16 e=false) (idle : v358 e=false) :
    Enc b c ∧ command e=outputs none := by
  have go : v107 e=false := by simp [node_begin,off]
  have grab : v405 e=false := by simp [node_grab,idle]
  have h10 : b 10=e 10 := by
    rw [h 10 (by decide) (by decide),reg_bit]; simp [no,node_start,grab]
  have h18 : b 18=e 18 := by
    rw [h 18 (by decide) (by decide),reg_x]; simp [grab]
  have h19 : b 19=e 19 := by
    rw [h 19 (by decide) (by decide),reg_w]; simp [go,idle]
  constructor
  · constructor
    · rw [copy_control h no go,rep.state]
    · rw [h10]; exact rep.scan
    · rw [h 12 (by decide) (by decide),reg_right,if_neg (by simp [go]),rep.dir]
    · rw [←rep.step]
      unfold bits
      rw [h 13 (by decide) (by decide),h 14 (by decide) (by decide),h 15 (by decide) (by decide),
          h 16 (by decide) (by decide),h 17 (by decide) (by decide)]
      simp [reg_wait,reg_run,reg_flush,reg_tail,reg_pad,go,idle,grab]
    · have data := rep.data
      cases z : c.s <;> rw [z] at data <;> first | (simp only [agree,h18,h19]; exact data) | exact data
  · simp [command,node_cmdV,node_cmdE,node_cmdL,node_cmdR,idle,outputs,valid,side,last,zero]

/-- On a live row all run-mode input locations are valid. Padded
opportunities may have completely unrelated data and flags. -/
def regular (c : Core) (v : Sample) : Prop :=
  ∀ w x, c.s=.run w x → v.isSome=true

theorem step_data {e b : Env} {c : Core} (h : follows e b) (no : e 48=false)
    (rep : Enc e c) (off : v16 e=false) (live : v358 e=true)
    :
    Enc b (update c (sampled e)).1 ∧ command e = outputs (update c (sampled e)).2 := by
  have go : v107 e=false := by simp [node_begin,off]
  have st := copy_control h no go
  have r10 := h 10 (by decide) (by decide)
  have r12 := h 12 (by decide) (by decide)
  have r13 := h 13 (by decide) (by decide)
  have r14 := h 14 (by decide) (by decide)
  have r15 := h 15 (by decide) (by decide)
  have r16 := h 16 (by decide) (by decide)
  have r17 := h 17 (by decide) (by decide)
  have r18 := h 18 (by decide) (by decide)
  have r19 := h 19 (by decide) (by decide)
  rw [reg_bit,node_start,node_grab] at r10
  rw [reg_right] at r12
  rw [reg_wait,node_grab] at r13
  rw [reg_run,node_grab] at r14
  rw [reg_flush,node_grab] at r15
  rw [reg_tail] at r16
  rw [reg_pad] at r17
  rw [reg_x,node_grab] at r18
  rw [reg_w] at r19
  unfold command
  rw [node_cmdE,node_cmdL,node_cmdR,node_cmdV]
  rcases c with ⟨q,d,m⟩
  rcases rep with ⟨state,scan,dir,step,data⟩
  dsimp only at *
  cases m <;>
    simp only [bits,flags,Prod.mk.injEq] at step <;>
    obtain ⟨p1,p2,p3,p4,p5⟩ := step
  all_goals
    cases d <;> cases a : v367 e
  all_goals
    cases k : v376 e <;>
      simp [sampled,sampleValid,sampleLeft,sampleRight,sampleLast,a,k,no,live,go,p1,p2,p3,p4,p5,enters,agree,carry] at r10 r12 r13 r14 r15 r16 r17 r18 r19 scan dir data ⊢
  all_goals
    simp only [dir] at r10 r12 r18 ⊢
    try obtain ⟨dw,dx⟩ := data
    constructor
    · constructor <;>
        simp_all [update,Stream15.tick,consume,enters,valid,side,take,agree,carry,flags,bits]
    · simp_all [update,Stream15.tick,consume,enters,valid,side,last,outputs,Stream15.join,zero]

theorem schedule {e b : Env} (h : follows e b) (q : Nat)
    (p1 : e 2=decide (q%3=1)) (p2 : e 3=decide (q%3=2)) :
    b 2=decide ((q+1)%3=1) ∧ b 3=decide ((q+1)%3=2) := by
  rw [h 2 (by decide) (by decide),h 3 (by decide) (by decide),reg_p1,reg_p2,p1,p2]
  have a : q%3=0 ∨ q%3=1 ∨ q%3=2 := by omega
  rcases a with x|x|x
  · simp [x,show (q+1)%3=1 by omega]
  · simp [x,show (q+1)%3=2 by omega]
  · simp [x,show (q+1)%3=0 by omega]

theorem boot {e b : Env} (h : follows e b) (hdr : Header)
    (first : e 48=true) (q : code (e 50) (e 51) (e 52) (e 53) = hdr.q.val)
    (bit : e 62=hdr.scan) (unarmed : e 4=false) (notStopped : e 5=false)
    (flags0 : bits e=flags .done) (dir : e 12=false) :
    Enc b (Controller.ready hdr) ∧ armed b ∧ command e=outputs none := by
  have off : v16 e=false := by simp [node_edge,unarmed]
  have go : v107 e=false := by simp [node_begin,off]
  have idle : v358 e=false := by simp [node_listen,unarmed]
  have grab : v405 e=false := by simp [node_grab,idle]
  simp only [bits,flags,Prod.mk.injEq] at flags0
  obtain ⟨r0,r1,r2,r3,r4⟩ := flags0
  refine ⟨⟨?_,?_,?_,?_,by trivial⟩,?_,?_⟩
  · unfold control
    rw [h 6 (by decide) (by decide),h 7 (by decide) (by decide),
        h 8 (by decide) (by decide),h 9 (by decide) (by decide)]
    simp [reg_q0,reg_q1,reg_q2,reg_q3,first,q,Controller.ready]
  · intro _
    rw [h 10 (by decide) (by decide),reg_bit,if_pos first,bit]; rfl
  · rw [h 12 (by decide) (by decide),reg_right,if_neg (by simp [go]),dir]; rfl
  · unfold bits
    rw [h 13 (by decide) (by decide),h 14 (by decide) (by decide),h 15 (by decide) (by decide),
        h 16 (by decide) (by decide),h 17 (by decide) (by decide)]
    simp [reg_wait,reg_run,reg_flush,reg_tail,reg_pad,idle,grab,go,r0,r1,r2,r3,r4]
    rfl
  · rw [armed,h 4 (by decide) (by decide),h 5 (by decide) (by decide),reg_armed,
        reg_stopped,node_halt,off,notStopped,first]
    simp
  · simp [command,node_cmdV,node_cmdE,node_cmdL,node_cmdR,idle,outputs,valid,side,last,zero]

#print axioms boot
#print axioms reset
#print axioms copy
#print axioms step_data
#print axioms action_of
end CA.Board
