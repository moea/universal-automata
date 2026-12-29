import LogicCore
import LogicDelay
import LogicQuiet

/-! At command slots, the previous tape sweep has ended and all five
    pending bits have left the register. The new command therefore sees
    exactly the state and scan bit justified by the streaming machine. -/
namespace CA.SerialLine.Logic
open Stream15
open Stream15.Serial (Circuit Reg)
open Rule54Lean Tag SourceMachine
set_option maxHeartbeats 2500000

def finish : Reg → Circuit
  | none => .stop
  | some (q,b) => .done q b

def Ready (a : Chip) (r : Reg) := Rep a.data (finish r) ∧ a.pipe = fun _ => false

theorem rests (t : Data) (r : Reg) (ok : Rep t (finish r)) : quiet t := by
  rw [ok.1]
  cases r <;> simp [quiet,project,finish,rest]

theorem opening (a : Chip) (r : Reg) (ok : Ready a r) (short v : Bool) :
    let z := a.work (some short) v
    Rep z.data (Serial.boot r) ∧ z.pipe = (fun _ => false) ∧
    (Serial.boot r ≠ .stop → z.short = short ∧ z.skip=true) := by
  have h := ok.1.1
  have p := ok.2
  obtain ⟨tm,t,sh,sk,pipe⟩ := a
  simp only at h p
  rw [h,p]
  cases r with
  | none => simp [Chip.work,finish,Serial.boot,Rep,project,rest,legal,Data.launch]
  | some r =>
    obtain ⟨q,b⟩ := r
    cases ins : u15 q b <;>
      simp [Chip.work,finish,Serial.boot,Rep,project,rest,legal,Data.launch,ins]

theorem halt_ok (a : Chip) (r : Reg) (ok : Ready a r) (b : Serial.Board)
    (h : Serial.readout b.core = r) (v : Bool) :
    a.halt v = Serial.alarm b (a.timer.commandOut v) := by
  rw [Chip.halt,ok.1.1]
  cases r <;> cases a.timer.commandOut v <;> simp [finish,project,rest,Serial.alarm,h]

variable {m : Nat} {x : Frame} (big : 8*(126+24*x.row.length)+1 ≤ 2^m)
    (even : m%2 = 0) (r : Nat) (hr : r ∈ [453,461]) (pos : 0 < x.row.length)
include big even hr pos

theorem drained (n : Nat) :
    let s := Serial.boot (reg x n)
    let u := samples r m x n
    let c := edge m n
    Serial.drive s u ((c+11-offset c)/12) = finish (reg x (n+1)) ∧
      ∀ j, gap n + 3*(x.row.length+2*n)+12 ≤ j → Serial.write s u j = false := by
  have dead (stopped : Board.running x (n+1) = false) (h : Serial.boot (reg x n) = .stop) :
      Serial.drive (Serial.boot (reg x n)) (samples r m x n)
        ((edge m n+11-offset (edge m n))/12) = finish (reg x (n+1)) ∧
      ∀ j, gap n + 3*(x.row.length+2*n)+12 ≤ j →
        Serial.write (Serial.boot (reg x n)) (samples r m x n) j = false := by
    rw [h,reg,if_neg (by rw [stopped]; decide)]
    exact ⟨(Serial.stopped _ _).1,fun j _ => (Serial.stopped _ _).2⟩
  cases on : Board.running x n with
  | false => exact dead (by simp [Board.running,on]) (by simp [Serial.boot,reg,on])
  | true =>
    have init : Serial.boot (reg x n) = Serial.init (frame x n) := by rw [reg,if_pos on]; rfl
    cases e : advance (frame x n) with
    | none => exact dead (by simp [Board.running,on,e]) (init.trans (Serial.halt _ e))
    | some y =>
      have next : frame x (n+1) = y := by rw [Hardware.next_frame,Stream15.after,e]; rfl
      have run : Board.running x (n+1) = true := by simp [Board.running,on,e]
      have nonempty : (frame x n).row ≠ [] := by
        intro z; have h := size_frame x n; rw [z,List.length_nil] at h; omega
      obtain ⟨pre,data,endMark⟩ := scan big even r hr n on pos
      have trans := Serial.round _ y e nonempty _ _ pre data endMark
      dsimp only
      rw [init,trans.1 _ (by rw [size_frame]; exact enough big n),reg,if_pos run,next]
      refine ⟨rfl,fun j hj => ?_⟩
      rw [trans.2,if_neg (by omega)]
      have len := size_frame x (n+1)
      rw [next] at len
      exact Serial.outside _ _ (by omega)

/- Match both active and stopped instructions. In the stopped case the
    timer continues but the outgoing wire remains dark. -/
omit big even hr pos in
theorem span (a : Nat → Chip) (c : Nat) (short : Bool) (v u : Nat → Bool)
    (h : Reg) (pos : 0<c) (off : if short then c%12=8 else c%12=4)
    (samples : ∀ i, u i = !(v (c+Serial.offset short+12*i)))
    (time : ∀ q, (a q).timer.phase.val=q%12)
    (start : Ready (a c) h)
    (go : a (c+1) = { (a c).work (some short) (!(v c)) with timer := (a (c+1)).timer })
    (step : ∀ k, 0<k → k<c → a (c+k+1) = { (a (c+k)).work none (!(v (c+k))) with
      timer := (a (c+k+1)).timer })
    (early : ∃ n, (∀ j, n ≤ j → Serial.write (Serial.boot h) u j = false) ∧
      n+5 ≤ (c+11-Serial.offset short)/12) :
    Rep (a (c+c)).data (Serial.drive (Serial.boot h) u ((c+11-Serial.offset short)/12)) ∧
    (a (c+c)).pipe = (fun _ => false) ∧
    (∀ k, 0<k → k<c → (a (c+k)).ahead = Serial.delayed (Serial.boot h) u (Serial.offset short) (k+1)) := by
  have init : Rep (a (c+1)).data (Serial.boot h) ∧ (a (c+1)).pipe = (fun _ => false) ∧
      (Serial.boot h ≠ .stop → (a (c+1)).short = short ∧ (a (c+1)).skip=true) := by
    rw [go]
    exact opening (a c) h start short (!(v c))
  by_cases stopped : Serial.boot h = .stop
  · obtain ⟨rep,empty,_⟩ := init
    rw [stopped] at rep ⊢
    have inert := idle a (c+1) (c-1) v (fun _ => none) empty (rests _ none rep)
      (fun _ _ => Or.inl rfl) (fun k lt => by
        rw [show c+1+k=c+(k+1) by omega]; exact step _ (by omega) (by omega))
    have fixed (k : Nat) (lo : 0<k) (hi : k≤c) :
        (a (c+k)).data = (a (c+1)).data ∧ (a (c+k)).pipe = fun _ => false := by
      have z := inert (k-1) (by omega)
      rw [show c+1+(k-1)=c+k by omega] at z
      exact z
    have last := fixed c pos (by omega)
    rw [last.1,(Serial.stopped _ _).1]
    refine ⟨rep,last.2,fun k lo hi => ?_⟩
    rw [no_ahead _ (fixed k lo (by omega)).2,stopped_delay]
  obtain ⟨n,offBits,room⟩ := early
  have active := init.2.2 stopped
  have z := Logic.interval Rep consume a c c short v u (Serial.boot h) pos off samples time
    init.1 ⟨active.1,active.2,init.2.1⟩ step
  exact ⟨z.1 c pos (by omega),z.2.2 n offBits room,z.2.1⟩

#print axioms consume
#print axioms drained
#print axioms span
end CA.SerialLine.Logic
