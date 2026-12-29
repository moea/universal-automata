import SerialClock

/-! One selected reply every twelve slots and a six-slot delay.
    Keep one bit until the write phase. The write and query pins depend
    only on the current state. The raw port result feeds the update and
    the halt pin. Clock and input train writes are supplied at startup. -/
namespace Stream15.Serial

structure Device where
  timer : Timer
  core : Circuit
  wait : Fin 13
  pending : Bool

def Device.initial (r : Reg) : Device :=
  ⟨⟨0,false⟩,(ready r).core,0,false⟩

def Device.query (s : Device) : Bool := s.timer.query

def Device.issued (s : Device) : Bool :=
  if (s.timer.phase.val=9 ∨ s.timer.phase.val=11) ∧ s.wait.val=6
  then s.pending else false

def Device.alarm (s : Device) (v : Bool) : Bool :=
  Serial.alarm ⟨s.core,0,fun _ => false⟩ (s.timer.commandOut v)

def Device.step (s : Device) (enable v : Bool) : Device :=
  let t := s.timer.next enable
  match s.timer.commandOut v with
  | some short => ⟨t,boot (readout s.core),if short then 6 else 12,false⟩
  | none =>
    if s.wait.val = 0 then
      let z := Serial.step s.core (!v)
      ⟨t,z.1,11,z.2⟩
    else
      ⟨t,s.core,⟨s.wait.val-1,by omega⟩,s.pending⟩

def runDevice (r : Reg) (e : Nat) (v : Nat → Bool) : Nat → Device
  | 0 => .initial r
  | k+1 => (runDevice r e v k).step (decide (k=e)) (v k)

private def unpack (w : Fin 13) (p : Bool) (j : Fin 6) : Bool :=
  if w.val = j.val+6 then p else false

private def expand (s : Device) : Board := ⟨s.core,s.wait,unpack s.wait s.pending⟩

private theorem empty (w : Fin 13) : unpack w false = fun _ => false := by
  funext j; simp [unpack]

private theorem incoming (p b : Bool) :
    unpack 11 b = shift (unpack 0 p) b := by
  funext j
  unfold shift unpack
  simp only [show (11 : Fin 13).val=11 from rfl,show (0 : Fin 13).val=0 from rfl]
  split
  · rw [dif_neg (by omega)]
  · split
    · rw [if_neg (by omega)]
    · omega

private theorem idle {w : Fin 13} (p : Bool)
    (ok : w.val = 12 → p = false) :
    unpack ⟨w.val-1,by omega⟩ p = shift (unpack w p) false := by
  funext j
  unfold unpack shift
  simp only
  split
  · split
    · exact (if_pos (by omega)).symm
    · exact ok (by omega)
  · split
    · exact (if_neg (by omega)).symm
    · rfl

private def Clean (s : Device) : Prop := s.wait.val = 12 → s.pending = false

private theorem progress (s : Device) (enable v : Bool) (ok : Clean s) :
    let t := s.step enable v
    t.timer = s.timer.next enable ∧ Clean t ∧
    expand t = tickSlot (expand s) (s.timer.commandOut v) (!v) := by
  simp only [Device.step,expand,Clean,tickSlot]
  cases s.timer.commandOut v with
  | some short => simp [order,empty]
  | none =>
    simp only
    split
    · rename_i due
      rw [show s.wait=0 from Fin.ext due]
      simp
      exact ⟨fun h => by contradiction,incoming _ _⟩
    · simp only [idle _ ok]
      exact ⟨trivial,fun h => by omega,trivial⟩

private theorem release (w : Fin 13) (p : Bool) :
    unpack w p 0 = if w.val=6 then p else false := by rfl

/-- The wait counter identifies the only occupied stage of the delay.
    The phase mask removes any same-slot dependence of the write pulse
    on the response to a read. -/
theorem compact (r : Reg) (e : Nat) (v : Nat → Bool) (a : Nat → Board)
    (load : a 0 = ready r)
    (steps : ∀ k, a (k+1) = tickSlot (a k) (command e v k) (!(v k)))
    (phase : ∀ k, pulse (a k) (command e v k) = true → k%12=9 ∨ k%12=11) (q : Nat) :
    let d := runDevice r e v q
    d.query = CA.Together.query q ∧ d.issued = pulse (a q) (command e v q) ∧
    d.alarm (v q) = alarm (a q) (command e v q) := by
  have inv (k : Nat) :
      let d := runDevice r e v k
      d.timer = driver (fun i => decide (i=e)) k ∧ Clean d ∧ expand d = a k := by
    induction k with
    | zero =>
      rw [load]
      refine ⟨rfl,fun _ => rfl,?_⟩
      simp only [runDevice,Device.initial,expand,empty]; rfl
    | succ k ih =>
      obtain ⟨t,ok,b⟩ := ih
      obtain ⟨next,clean,slot⟩ := progress _ (decide (k=e)) (v k) ok
      rw [t] at next
      rw [b,t,(timer e v k).2,←steps] at slot
      exact ⟨next,clean,slot⟩
  obtain ⟨t,_,b⟩ := inv q
  refine ⟨by rw [Device.query,t]; exact (timer e v q).1,?_,?_⟩
  · rw [Device.issued,t,(timer_state e q).1]
    by_cases h : q%12=9 ∨ q%12=11
    · have rest : command e v q = none := by unfold command; rw [if_neg (by omega)]
      rw [←b,rest,pulse]
      simp [expand,h,release]
    · rw [if_neg (fun z => h z.1)]
      exact (Bool.eq_false_iff.mpr (fun hit => h (phase q hit))).symm
  · rw [Device.alarm,t,(timer e v q).2,←b]
    rfl

#print axioms compact
end Stream15.Serial
