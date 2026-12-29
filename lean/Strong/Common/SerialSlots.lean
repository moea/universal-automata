import Serial

/-! Slot controller for a single diagonal. A clock command starts a new
    instruction. Selected data replies then arrive every twelve slots.
    The serializer already costs six reply intervals. Delaying its output
    by 54 further slots realizes the 126-slot read to write interval. -/
namespace Stream15.Serial
open Rule54Lean SourceMachine

structure Board where
  core : Circuit
  wait : Fin 13
  pipe : Fin 54 → Bool

def ready (r : Reg) : Board :=
  ⟨match r with
    | some (q,b) => .done q b
    | none => .stop, 0, fun _ => false⟩

def offset (short : Bool) : Nat := if short then 7 else 13

def order (s : Board) (short : Bool) : Board :=
  ⟨boot (readout s.core),if short then 6 else 12,fun _ => false⟩

def shift (p : Fin 54 → Bool) (b : Bool) (i : Fin 54) :=
  if h : i.val+1 < 54 then p ⟨i.val+1,h⟩ else b

def tickSlot (s : Board) (cmd : Option Bool) (value : Bool) : Board :=
  match cmd with
  | some short => order s short
  | none =>
    if s.wait.val = 0 then
      let z := step s.core value
      ⟨z.1,11,shift s.pipe z.2⟩
    else
      ⟨s.core,⟨s.wait.val-1,by omega⟩,shift s.pipe false⟩

def pulse (s : Board) (cmd : Option Bool) := cmd.isNone && s.pipe 0

/-- A single command can signal an undefined transition. A stopped
    circuit has no loaded register, so later commands give no alarm. -/
def alarm (s : Board) (cmd : Option Bool) : Bool :=
  match cmd,readout s.core with
  | some _,some (q,b) => (u15 q b).isNone
  | _,_ => false

theorem alarm_iff (s : Board) (short : Bool) (f : Frame)
    (h : readout s.core = some (f.state,f.bit)) :
    alarm s (some short) = true ↔ advance f = none := by
  simp only [alarm,h,advance]
  cases u15 f.state f.bit <;> simp

theorem alarm_off (s : Board) (cmd : Option Bool) (h : readout s.core = none) :
    alarm s cmd = false := by cases cmd <;> simp [alarm,h]

def delayed (s : Circuit) (u : Nat → Bool) (off k : Nat) : Bool :=
  if off+54 ≤ k ∧ (k-(off+54))%12=0 then write s u ((k-(off+54))/12) else false

private def Aligned (a : Board) (s : Circuit) (u : Nat → Bool) (off k : Nat) : Prop :=
  a.core = drive s u ((k+11-off)/12) ∧
  a.wait.val+k = off + 12*((k+11-off)/12) ∧
  ∀ i : Fin 54, a.pipe i = delayed s u off (k+i.val)

private theorem order_ok (a : Board) (short : Bool) (u : Nat → Bool) :
    Aligned (order a short) (boot (readout a.core)) u (offset short) 1 := by
  refine ⟨by cases short <;> rfl,by cases short <;> rfl,fun i => ?_⟩
  rw [delayed,if_neg (by unfold offset; split <;> omega)]
  rfl

private theorem transit {p : Fin 54 → Bool} {s : Circuit} {u : Nat → Bool} {off k : Nat}
    (align : ∀ i : Fin 54, p i = delayed s u off (k+i.val))
    {b : Bool} (hb : b = delayed s u off (k+54)) (i : Fin 54) :
    shift p b i = delayed s u off (k+1+i.val) := by
  unfold shift
  split
  · rw [align]
    congr 1
    simp only
    omega
  · rw [hb,show k+1+i.val=k+54 by omega]

private theorem preserve {a : Board} {s : Circuit} {u : Nat → Bool} {off k : Nat}
    (ok : Aligned a s u off k) (x : Bool)
    (reply : ∀ i, k = off + 12*i → x = u i) :
    Aligned (tickSlot a none x) s u off (k+1) := by
  obtain ⟨core,count,pipe⟩ := ok
  simp only [tickSlot]
  split
  next due =>
    have on : k = off+12*((k+11-off)/12) := by omega
    have inc : (k+1+11-off)/12=(k+11-off)/12+1 := by omega
    refine ⟨?_,?_,transit pipe ?_⟩
    · simp only [core,reply _ on,inc,drive]
    · simp only; omega
    · rw [delayed,if_pos (by omega),show (k+54-(off+54))/12=(k+11-off)/12 by omega]
      simp only [write,core,reply _ on]
  next early =>
    have same : (k+1+11-off)/12=(k+11-off)/12 := by omega
    refine ⟨?_,?_,transit pipe ?_⟩
    · rw [same]; exact core
    · simp only; omega
    · rw [delayed,if_neg (by omega)]

theorem block (a : Nat → Board) (cmd : Nat → Option Bool) (data : Nat → Bool)
    (steps : ∀ t, a (t+1) = tickSlot (a t) (cmd t) (data t)) (c h : Nat) (short : Bool)
    (start : cmd c = some short) (quiet : ∀ k, 0 < k → k < h → cmd (c+k) = none) :
    let s := boot (readout (a c).core)
    let u := fun i => data (c+offset short+12*i)
    (∀ k, 0 < k → k ≤ h → (a (c+k)).core = drive s u ((k+11-offset short)/12)) ∧
    (∀ k, k < h → pulse (a (c+k)) (cmd (c+k)) = delayed s u (offset short) k) := by
  let s := boot (readout (a c).core)
  let u := fun i => data (c+offset short+12*i)
  have sync (k : Nat) (pos : 0 < k) (le : k ≤ h) :
      Aligned (a (c+k)) s u (offset short) k := by
    induction k with
    | zero => contradiction
    | succ k ih =>
      by_cases e : k=0
      · subst k
        rw [steps,start]
        exact order_ok _ _ _
      rw [←Nat.add_assoc,steps,quiet k (by omega) (by omega)]
      apply preserve (ih (by omega) (by omega))
      intro i eq
      rw [eq,←Nat.add_assoc]
  refine ⟨fun k pos le => (sync k pos le).1,fun k lt => ?_⟩
  cases k with
  | zero =>
    rw [Nat.add_zero,start,delayed,if_neg (by omega)]
    rfl
  | succ k =>
    rw [quiet _ (by omega) lt]
    exact (sync _ (by omega) (by omega)).2.2 0

theorem ready_readout (r : Reg) : readout (ready r).core = r := by
  cases r <;> rfl

theorem startup (a : Nat → Board) (cmd : Nat → Option Bool) (data : Nat → Bool)
    (steps : ∀ t, a (t+1) = tickSlot (a t) (cmd t) (data t))
    (r : Reg) (load : a 0 = ready r) (c : Nat) (quiet : ∀ k < c, cmd k = none) :
    readout (a c).core = r ∧ (∀ k < c, pulse (a k) (cmd k) = false) := by
  have rest (k : Nat) (le : k ≤ c) : (a k).core = (ready r).core ∧ (a k).pipe = fun _ => false := by
    induction k with
    | zero => rw [load]; exact ⟨rfl,rfl⟩
    | succ k ih =>
      obtain ⟨core,pipe⟩ := ih (by omega)
      rw [steps,quiet k (by omega)]
      have inert : step (ready r).core (data k) = ((ready r).core,false) := by cases r <;> rfl
      have off : shift (fun _ => false) false = fun _ => false := by
        funext i
        simp [shift]
      simp only [tickSlot,core,pipe,inert,off]
      split <;> exact ⟨rfl,rfl⟩
  refine ⟨by rw [(rest c (by omega)).1,ready_readout],fun k lt => ?_⟩
  rw [pulse,(rest k (by omega)).2]
  exact Bool.and_false _

#print axioms block
#print axioms startup
#print axioms alarm_iff
end Stream15.Serial
