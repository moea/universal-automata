import ZoneLogicRegs
import ZoneLogicCount

/-! # The circuit follows the device

One slot of the circuit from the packed registers of a state gives the
packed registers of the next state, and its three output pins are the alarm
and the write and query of the next slot. -/
namespace CA.ZoneLine.Logic
open Rule54Lean Tag SourceMachine
open CA.Echo.Zone
open CA.SerialLine.Logic (Data)
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem cdecide_eq (c : Ctl) (ph : Nat) (w l2 : Bool) :
    (cdecide c ph || (w && l2)) =
      writeN c.mode (sTim ph) (sDum c ph) (sMrk c ph) (sPrk c ph) w (decide (c.cnt.val = 1)) l2 c.pc := by
  obtain ⟨m,g,j4,cnt,cur,stop,g0,pc,r0,r1,r2,r3,r4⟩ := c
  cases m <;> simp [cdecide,writeN]

/-! ### The interpreter -/

/-- The data part after one slot. -/
def work (rst rd : Bool) (a : Data) (b : Bool) : Data :=
  if rst = true then relaunch a else if rd = true then a.sample b else a

/-- The part of the data that a restart leaves alone. -/
theorem relaunch_keeps (a : Data) :
    (relaunch a).scan = a.scan ∧ (relaunch a).run = a.run ∧ (relaunch a).tail = a.tail ∧
    (relaunch a).pad = a.pad ∧ (relaunch a).left = a.left ∧ (relaunch a).right = a.right ∧
    (relaunch a).valid = a.valid ∧ (relaunch a).payload = a.payload ∧
    (relaunch a).saved = a.saved := by
  unfold relaunch
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem table_ok : ∀ (n : State) (d : Dir) (n' : Move State) (rst : Bool),
    next_q0 (n'.next.val.testBit 0) rst (n.val.testBit 0) =
      (if rst = true then n'.next else n).val.testBit 0 ∧
    next_q1 (n'.next.val.testBit 1) rst (n.val.testBit 1) =
      (if rst = true then n'.next else n).val.testBit 1 ∧
    next_q2 (n'.next.val.testBit 2) rst (n.val.testBit 2) =
      (if rst = true then n'.next else n).val.testBit 2 ∧
    next_q3 (n'.next.val.testBit 3) rst (n.val.testBit 3) =
      (if rst = true then n'.next else n).val.testBit 3 ∧
    next_move (decide (n'.dir = .right)) rst (decide (d = .right)) =
      decide ((if rst = true then n'.dir else d) = .right) := by
  have bits : ∀ (x y rst : Bool),
      next_q0 x rst y = (if rst = true then x else y) ∧
      next_q1 x rst y = (if rst = true then x else y) ∧
      next_q2 x rst y = (if rst = true then x else y) ∧
      next_q3 x rst y = (if rst = true then x else y) ∧
      next_move x rst y = (if rst = true then x else y) := by decide +kernel
  intro n d n' rst
  obtain ⟨a,_,_,_,_⟩ := bits (n'.next.val.testBit 0) (n.val.testBit 0) rst
  obtain ⟨_,b,_,_,_⟩ := bits (n'.next.val.testBit 1) (n.val.testBit 1) rst
  obtain ⟨_,_,c,_,_⟩ := bits (n'.next.val.testBit 2) (n.val.testBit 2) rst
  obtain ⟨_,_,_,e,_⟩ := bits (n'.next.val.testBit 3) (n.val.testBit 3) rst
  obtain ⟨_,_,_,_,f⟩ := bits (decide (n'.dir = .right)) (decide (d = .right)) rst
  rw [a,b,c,e,f]
  cases rst <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem sample_ok : ∀ (rst rd : Bool) (d : Dir) (scan seek right payload saved v : Bool),
    next_scan (ev_sample rd rst) (decide (d = .right)) scan seek right payload v =
      (if rst = true then scan else if rd = true then
        (({d,scan,seek,right,payload} : Data).sample (!v)).scan else scan) ∧
    next_saved (ev_sample rd rst) (decide (d = .right)) right payload saved v =
      (if rst = true then saved else if rd = true then
        (({d,right,payload,saved} : Data).sample (!v)).saved else saved) := by decide +kernel

theorem flow_ok : ∀ (rst rd seek run tail pad left right valid v : Bool),
    next_seek rst (ev_sample rd rst) seek right =
      (if rst = true then true else if rd = true then
        (({seek,right} : Data).sample (!v)).seek else seek) ∧
    next_run (ev_sample rd rst) seek run right valid =
      (if rst = true then run else if rd = true then
        (({seek,run,right,valid} : Data).sample (!v)).run else run) ∧
    next_tail (ev_sample rd rst) run tail right valid =
      (if rst = true then tail else if rd = true then
        (({run,tail,right,valid} : Data).sample (!v)).tail else tail) ∧
    next_pad (ev_sample rd rst) tail pad right =
      (if rst = true then pad else if rd = true then
        (({tail,pad,right} : Data).sample (!v)).pad else pad) ∧
    next_left (ev_sample rd rst) seek run tail pad left right v =
      (if rst = true then left else if rd = true then
        (({seek,run,tail,pad,left,right} : Data).sample (!v)).left else left) ∧
    next_right (ev_sample rd rst) left right =
      (if rst = true then right else if rd = true then
        (({left,right} : Data).sample (!v)).right else right) ∧
    next_valid (ev_sample rd rst) seek run tail pad left right valid v =
      (if rst = true then valid else if rd = true then
        (({seek,run,tail,pad,left,right,valid} : Data).sample (!v)).valid else valid) := by
  decide +kernel

theorem carry_ok : ∀ (rst rd w run left right payload carry saved v : Bool),
    next_payload (ev_sample rd rst) left payload v =
      (if rst = true then payload else if rd = true then
        (({left,payload} : Data).sample (!v)).payload else payload) ∧
    next_carry w rst (ev_sample rd rst) run right carry saved =
      (if rst = true then w else if rd = true then
        (({run,right,carry,saved} : Data).sample (!v)).carry else carry) := by decide +kernel

theorem hold_ok : ∀ (rst rd : Bool) (d : Dir)
    (run tail pad left right valid carry hold l2 v : Bool),
    next_hold rst (ev_sample rd rst) (decide (d = .right)) run tail pad left right valid carry hold v =
      (if rst = true then false else if rd = true then
        (({d,run,tail,pad,left,right,valid,carry} : Data).sent (!v)) else hold) ∧
    next_l2 rst (ev_sample rd rst) hold l2 =
      (if rst = true then false else if rd = true then hold else l2) := by decide +kernel

/-- The fields of the data part after one slot, one at a time. -/
theorem work_fields (rst rd : Bool) (a : Data) (b : Bool) :
    let w := work rst rd a b
    w.scan = (if rst = true then a.scan else if rd = true then (a.sample b).scan else a.scan) ∧
    w.saved = (if rst = true then a.saved else if rd = true then (a.sample b).saved else a.saved) ∧
    w.run = (if rst = true then a.run else if rd = true then (a.sample b).run else a.run) ∧
    w.tail = (if rst = true then a.tail else if rd = true then (a.sample b).tail else a.tail) ∧
    w.pad = (if rst = true then a.pad else if rd = true then (a.sample b).pad else a.pad) ∧
    w.left = (if rst = true then a.left else if rd = true then (a.sample b).left else a.left) ∧
    w.right = (if rst = true then a.right else if rd = true then (a.sample b).right else a.right) ∧
    w.valid = (if rst = true then a.valid else if rd = true then (a.sample b).valid else a.valid) ∧
    w.payload =
      (if rst = true then a.payload else if rd = true then (a.sample b).payload else a.payload) := by
  obtain ⟨k1,k2,k3,k4,k5,k6,k7,k8,k9⟩ := relaunch_keeps a
  cases rst
  · cases rd <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨k1,k9,k2,k3,k4,k5,k6,k7,k8⟩

/-- The fields that a restart changes, when the frame has a move. -/
theorem work_moves (rst rd : Bool) (a : Data) (b : Bool) (ok : rst = true → live a = true) :
    let w := work rst rd a b
    w.seek = (if rst = true then true else if rd = true then (a.sample b).seek else a.seek) ∧
    w.carry = (if rst = true then rom a.q a.scan (·.write) else if rd = true then
      (a.sample b).carry else a.carry) ∧
    (∀ i, w.q.val.testBit i = (if rst = true then rom a.q a.scan (fun z => z.next.val.testBit i)
      else a.q.val.testBit i)) ∧
    decide (w.d = .right) = (if rst = true then rom a.q a.scan (fun z => decide (z.dir = .right))
      else decide (a.d = .right)) := by
  cases rst
  · cases rd <;> exact ⟨rfl,rfl,fun _ => rfl,rfl⟩
  · have on := ok rfl
    unfold live at on
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp on
    have e : relaunch a = {a with q := z.next, d := z.dir, carry := z.write, seek := true} := by
      unfold relaunch; rw [hz]
    have w : work true rd a b = relaunch a := rfl
    have r (f : Move State → Bool) : rom a.q a.scan f = f z := by unfold rom; rw [hz]; rfl
    simp only [w,e,r]
    exact ⟨rfl,rfl,fun _ => rfl,rfl⟩

/-! ### All registers at once -/

/-- The restart of the interpreter in this slot. -/
def restart (a : Dev) (f v : Bool) : Bool := (a.ctl f v).2.rst

/-- The named signals of the circuit as tests on the state. -/
def specCut (a : Dev) (f v : Bool) : Cut where
  at_clock := sClk a.ph.val
  at_time := sTim a.ph.val
  at_pA := sA a.c a.ph.val
  at_pB := sB a.c a.ph.val
  at_stop := sStp a.c a.ph.val
  at_dummy := sDum a.c a.ph.val
  at_mark := sMrk a.c a.ph.val
  at_park := sPrk a.c a.ph.val
  at_write := decide (a.ph.val = wpre a.c.g.val a.c.cur)
  at_watch := sWat a.c a.ph.val
  at_herald := sHer a.c a.ph.val
  at_read := a.sampling
  c_one := decide (a.c.cnt.val = 1)
  pc_one := decide (a.c.pc.val = 1)
  dead := !(live a.d)
  rom_q0 := rom a.d.q a.d.scan (fun z => z.next.val.testBit 0)
  rom_q1 := rom a.d.q a.d.scan (fun z => z.next.val.testBit 1)
  rom_q2 := rom a.d.q a.d.scan (fun z => z.next.val.testBit 2)
  rom_q3 := rom a.d.q a.d.scan (fun z => z.next.val.testBit 3)
  rom_d := rom a.d.q a.d.scan (fun z => decide (z.dir = .right))
  rom_w := rom a.d.q a.d.scan (·.write)
  ev_reset := restart a f v
  ev_sample := ev_sample a.sampling (restart a f v)

theorem apart (a : Dev) : (sWat a.c a.ph.val && sHer a.c a.ph.val) = false :=
  (apart_ok a.ph a.c.g a.c.j4 a.c.cur).1

theorem restart_eq (a : Dev) (f v : Bool) : restart a f v =
    (taken a.c.mode (sA a.c a.ph.val) (sHer a.c a.ph.val) a.c.r4 (!v) && live a.d) := by
  unfold restart Dev.ctl
  rw [cstep_eq _ _ _ _ _ (apart a)]

theorem cut_ok (a : Dev) (f l v : Bool) : cutOf (bus a f l v) = specCut a f v := by
  obtain ⟨p1,p2,p3,p4,p5⟩ := phase_ok a.ph a.c.j4
  obtain ⟨c1,c2,c3,c4,c5,c6⟩ := channel_ok a.ph a.c.g a.c.cur
  have rd := read_ok a.ph a.c.g a.c.j4 a.c.cur a.c.g0
  obtain ⟨t0,t1,t2,t3,t4,t5,t6⟩ := rom_ok a.d.q a.d.scan
  have e1 : on_at_pA (bus a f l v) = sA a.c a.ph.val := p3
  have e2 : on_at_herald (bus a f l v) = sHer a.c a.ph.val := c6
  have e3 : on_dead (bus a f l v) = !(live a.d) := t0
  have rs : on_ev_reset (bus a f l v) = restart a f v := by
    have h := (reset_ok a.c.mode (sA a.c a.ph.val) (sHer a.c a.ph.val) (live a.d) a.c.r4 v).1
    rw [←restart_eq a f v,←e1,←e2,←e3] at h
    exact h
  have sm : on_ev_sample (bus a f l v) = ev_sample a.sampling (restart a f v) := by
    have h : on_at_read (bus a f l v) = a.sampling := rd
    rw [←rs,←h]
    rfl
  exact Cut.ext p1 p2 p3 p4 p5 c1 c2 c3 c4 c5 c6 rd (one_ok a.c.cnt) (park_ok a.c.pc)
    t0 t1 t2 t3 t4 t5 t6 rs sm

theorem data_eq (a : Dev) (f v : Bool) :
    (a.next f v).d = work (restart a f v) a.sampling a.d (!v) := rfl

theorem next_ctl (a : Dev) (f v : Bool) : (a.next f v).c = (a.ctl f v).1 := rfl

/-- **One slot of the circuit is one slot of the device.** -/
theorem latched (a : Dev) (f l v : Bool) :
    latch (bus a f l v) = packed (a.next f v) := by
  unfold latch
  rw [cut_ok]
  obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,_⟩ := count_ok a.ph
  have rs := restart_eq a f v
  have ctl := congrArg Prod.fst
    (cstep_eq a.c a.ph.val (!v) (live a.d) f (apart a))
  have lv : restart a f v = true → live a.d = true := by
    rw [rs]; intro h; exact (Bool.and_eq_true_iff.mp h).2
  have ap := apart_ok a.ph a.c.g a.c.j4 a.c.cur
  obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8,w9⟩ := work_fields (restart a f v) a.sampling a.d (!v)
  obtain ⟨x1,x2,x3,x4⟩ := work_moves (restart a f v) a.sampling a.d (!v) lv
  have k := counter_ok a.c.mode a.c.j4 (sA a.c a.ph.val) (sB a.c a.ph.val) (sDum a.c a.ph.val)
    (sMrk a.c a.ph.val) (sHer a.c a.ph.val) (live a.d) a.c.r4 v a.c.cnt ap.2
  rw [←rs] at k
  obtain ⟨k0,k1,k2,k3,k4⟩ := k
  have fl (x : Bool) := flags_ok a.c.mode (sA a.c a.ph.val) (sStp a.c a.ph.val) (sWat a.c a.ph.val)
    (sHer a.c a.ph.val) (live a.d) a.c.r4 v x ap.1
  rw [←rs] at fl
  have pk := parks_ok a.c.mode (sA a.c a.ph.val) (sHer a.c a.ph.val) (live a.d) a.c.r4 v
    a.c.cur a.c.stop a.c.j4 a.c.pc
  have zo := zone_ok a.c.mode (sClk a.ph.val) v a.c.g a.c.j4
  have sh (s r : Bool) := shift_ok a.c.mode (sMrk a.c a.ph.val) (sWat a.c a.ph.val)
    (decide (a.c.cnt.val = 1)) v s r
  have m0 := mode0_ok a.c.mode (sClk a.ph.val) (sTim a.ph.val) (sA a.c a.ph.val) (sB a.c a.ph.val)
    (sMrk a.c a.ph.val) (sHer a.c a.ph.val) (decide (a.c.cnt.val = 1)) (decide (a.c.pc.val = 1))
    (live a.d) a.c.r4 v f a.c.j4
  have m1 := mode1_ok a.c.mode (sClk a.ph.val) (sTim a.ph.val) (sA a.c a.ph.val) (sB a.c a.ph.val)
    (sMrk a.c a.ph.val) (sHer a.c a.ph.val) (decide (a.c.cnt.val = 1)) (decide (a.c.pc.val = 1))
    (live a.d) a.c.r4 v f a.c.j4
  have m2 := mode2_ok a.c.mode (sClk a.ph.val) (sTim a.ph.val) (sA a.c a.ph.val) (sB a.c a.ph.val)
    (sMrk a.c a.ph.val) (sHer a.c a.ph.val) (decide (a.c.cnt.val = 1)) (decide (a.c.pc.val = 1))
    (live a.d) a.c.r4 v f a.c.j4
  rw [←rs] at m0 m2
  have sa := sample_ok (restart a f v) a.sampling a.d.d a.d.scan a.d.seek a.d.right a.d.payload
    a.d.saved v
  have fw := flow_ok (restart a f v) a.sampling a.d.seek a.d.run a.d.tail a.d.pad a.d.left a.d.right
    a.d.valid v
  have ca := carry_ok (restart a f v) a.sampling (rom a.d.q a.d.scan (·.write)) a.d.run a.d.left
    a.d.right a.d.payload a.d.carry a.d.saved v
  have ho := hold_ok (restart a f v) a.sampling a.d.d a.d.run a.d.tail a.d.pad a.d.left a.d.right
    a.d.valid a.d.carry a.hold a.l2 v
  have sel : ∀ (x y rst : Bool),
      next_q0 x rst y = (if rst = true then x else y) ∧
      next_q1 x rst y = (if rst = true then x else y) ∧
      next_q2 x rst y = (if rst = true then x else y) ∧
      next_q3 x rst y = (if rst = true then x else y) ∧
      next_move x rst y = (if rst = true then x else y) := by decide +kernel
  have cc {β : Type} (g : Ctl → β) := congrArg g ctl
  apply Bits.ext
  · exact n0
  · exact n1
  · exact n2
  · exact n3
  · exact n4
  · exact n5
  · exact n6
  · exact n7
  · exact n8
  · exact m0.trans (cc (fun c => mb c.mode 0)).symm
  · exact m1.trans (cc (fun c => mb c.mode 1)).symm
  · exact m2.trans (cc (fun c => mb c.mode 2)).symm
  · exact zo.1.trans (cc (fun c => c.g.val.testBit 0)).symm
  · exact zo.2.1.trans (cc (fun c => c.g.val.testBit 1)).symm
  · exact zo.2.2.1.trans (cc (fun c => c.j4.val.testBit 0)).symm
  · exact zo.2.2.2.trans (cc (fun c => c.j4.val.testBit 1)).symm
  · exact k0.trans (cc (fun c => c.cnt.val.testBit 0)).symm
  · exact k1.trans (cc (fun c => c.cnt.val.testBit 1)).symm
  · exact k2.trans (cc (fun c => c.cnt.val.testBit 2)).symm
  · exact k3.trans (cc (fun c => c.cnt.val.testBit 3)).symm
  · exact k4.trans (cc (fun c => c.cnt.val.testBit 4)).symm
  · exact (fl a.c.cur).1.trans (cc Ctl.cur).symm
  · exact (fl a.c.stop).2.1.trans (cc Ctl.stop).symm
  · exact (fl a.c.g0).2.2.trans (cc Ctl.g0).symm
  · exact pk.1.trans (cc (fun c => c.pc.val.testBit 0)).symm
  · exact pk.2.1.trans (cc (fun c => c.pc.val.testBit 1)).symm
  · exact pk.2.2.trans (cc (fun c => c.pc.val.testBit 2)).symm
  · exact (sh false a.c.r0).1.trans (cc Ctl.r0).symm
  · exact (sh a.c.r0 a.c.r1).2.1.trans (cc Ctl.r1).symm
  · exact (sh a.c.r1 a.c.r2).2.2.1.trans (cc Ctl.r2).symm
  · exact (sh a.c.r2 a.c.r3).2.2.2.1.trans (cc Ctl.r3).symm
  · exact (sh a.c.r3 a.c.r4).2.2.2.2.trans (cc Ctl.r4).symm
  · exact (sel _ _ _).1.trans (x3 0).symm
  · exact (sel _ _ _).2.1.trans (x3 1).symm
  · exact (sel _ _ _).2.2.1.trans (x3 2).symm
  · exact (sel _ _ _).2.2.2.1.trans (x3 3).symm
  · exact (sel _ _ _).2.2.2.2.trans x4.symm
  · exact sa.1.trans w1.symm
  · exact fw.1.trans x1.symm
  · exact fw.2.1.trans w3.symm
  · exact fw.2.2.1.trans w4.symm
  · exact fw.2.2.2.1.trans w5.symm
  · exact fw.2.2.2.2.1.trans w6.symm
  · exact fw.2.2.2.2.2.1.trans w7.symm
  · exact fw.2.2.2.2.2.2.trans w8.symm
  · exact ca.1.trans w9.symm
  · exact ca.2.trans x2.symm
  · exact sa.2.trans w2.symm
  · exact ho.1
  · exact ho.2

/-- The output pins: the alarm of this slot, the write of the next one with
the loader added, and the query of the next one. -/
theorem outs (a : Dev) (f l v : Bool) :
    halt (bus a f l v) = a.alarm f v ∧
    write (bus a f l v) = (l || a.decision) ∧
    probe (bus a f l v) = (a.next f v).query := by
  unfold halt write probe
  rw [cut_ok]
  refine ⟨?_,?_,?_⟩
  · refine (reset_ok a.c.mode _ _ (live a.d) a.c.r4 v).2.trans ?_
    unfold Dev.alarm Dev.ctl
    rw [cstep_eq _ _ _ _ _ (apart a)]
    rfl
  · refine (write_ok a.c.mode _ _ _ _ _ _ a.l2 l a.c.pc).trans ?_
    unfold Dev.decision
    rw [cdecide_eq]
    rfl
  · obtain ⟨_,_,_,_,_,_,_,_,_,pr⟩ := count_ok a.ph
    refine pr.trans ?_
    unfold Dev.query
    apply decide_eq_decide.mpr
    show _ ↔ ((a.ph+1 : Fin 384).val) % 3 ≠ 0
    rw [Fin.val_add]
    have := a.ph.isLt
    show _ ↔ (a.ph.val+1 % 384) % 384 % 3 ≠ 0
    omega

#print axioms latched
#print axioms outs
end CA.ZoneLine.Logic
