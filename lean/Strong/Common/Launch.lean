import Pipeline
import Frames
import Long

/-! Boot and latch invariants for the board driven by the physical lines. -/
namespace CA.Board
open Rule54Lean Tag SourceMachine Stream15 Stream15.Controller
open Echo

def running (x : Frame) : Nat → Bool
  | 0 => true
  | n+1 => running x n && (advance (frame x n)).isSome

private theorem running_step (x : Frame) (n : Nat) :
    running x (n+1) = ((advance x).isSome && running (after x) n) := by
  induction n with
  | zero => simp [running,frame]
  | succ n ih =>
    rw [running,ih,frame,Bool.and_assoc]
    rfl

theorem stops_iff (x : Frame) (n : Nat) :
    StopsIn advance n x ↔ running x n = true ∧ advance (frame x n) = none := by
  induction n generalizing x with
  | zero =>
    constructor
    · rintro ⟨h⟩
      exact ⟨rfl,h⟩
    · exact fun h => .stop h.2
  | succ n ih =>
    rw [running_step,frame,Bool.and_eq_true]
    constructor
    · intro h
      cases h with
      | more e rest =>
        obtain ⟨a,b⟩ := (ih _).mp rest
        simp only [Stream15.after,e,Option.getD_some,Option.isSome_some,a,b,and_self]
    · rintro ⟨⟨live,on⟩,halt⟩
      cases e : advance x with
      | none => simp [e] at live
      | some y =>
        simp only [Stream15.after,e,Option.getD_some] at on halt
        exact .more e ((ih y).mpr ⟨on,halt⟩)

def written (x : Frame) (n : Nat) : List Stream15.Letter :=
  if running x n then (frame x n).row else []

def pending (e : Env) (x : Frame) :=
  armed e ∧ ∃ d, Enc e ⟨⟨x.state,x.bit⟩,d,.done⟩

theorem quiet {e : Env} (no : v358 e=false) : command e=outputs none := by
  unfold command
  rw [node_cmdE,node_cmdL,node_cmdR,node_cmdV,no]
  rfl

theorem sound_sleep {e : Env} (stop : e 5=true) :
    out_halt e=false ∧ command e=outputs none := by
  exact ⟨by simp [out_halt,node_halt,node_edge,stop], quiet (by simp [node_listen,stop])⟩

namespace Program
variable (P : Program)
def Size := (2*(2*6+3*(P.x.row.length+4))+1) ≤ 2^P.m
def checkAt (n : Nat) := 2*start P.m n
def Ready (n : Nat) :=
  if running P.x n then pending (E P (P.checkAt n)) (frame P.x n)
  else E P (P.checkAt n) 5=true

theorem before (q : Nat) (hi : q≤2^P.m) :
    E P q 4=false ∧ E P q 5=false ∧ bits (E P q)=flags .done ∧ E P q 12=false := by
  induction q with
  | zero =>
    simp [bits,flags,P.initial]
  | succ q ih =>
    have ⟨a,b,c,d⟩ := ih (by omega)
    have off : E P q 48=false := by rw [P.first,decide_eq_false (by omega)]
    have no : v16 (E P q)=false := by simp [node_edge,a]
    have shut : v358 (E P q)=false := by simp [node_listen,a]
    simp only [bits,flags,Prod.mk.injEq] at c
    obtain ⟨w,x,y,z,u⟩ := c
    have step := P.next q
    unfold follows at step
    simp [bits,flags,step,reg_armed,reg_stopped,reg_right,reg_wait,reg_run,
      reg_flush,reg_tail,reg_pad,node_begin,node_grab,node_halt,no,shut,off,a,b,d,w,x,y,z,u]

theorem through (j q : Nat) (r : 2^P.m<q) (_lo : 2^P.m≤2^j)
    (s : 2^j<q) (hi : q<2*2^j) :
    E P q 48=false ∧ E P q 49=true := by
  have f := Hardware.Live.boundary P.z j q (by omega) hi
  simp only [P.first,P.clock q (by omega),decide_eq_false (show q≠2^P.m by omega),
    Bool.not_eq_true',true_and]
  exact Bool.eq_false_iff.mpr (fun h => by have := f.mp h; omega)

theorem live_until (t u : Nat) (a : armed (E P t)) (l : t≤u)
    (hn : ∀ q, t≤q → q<u → v16 (E P q)=false) : armed (E P u) := by
  induction u with
  | zero =>
    obtain rfl : t=0 := by omega
    exact a
  | succ q ih =>
    by_cases b : t=q+1
    · rwa [←b]
    have ⟨one,two⟩ := ih (by omega) (fun i li ri => hn i li (by omega))
    have step := P.next q
    unfold follows at step
    simp [armed,step,reg_armed,reg_stopped,one,two,node_halt,hn q (by omega) (by omega)]

theorem launch : P.Ready 0 ∧
    ∀ q<P.checkAt 0, out_halt (E P q)=false ∧ command (E P q)=outputs none := by
  let t := 2^P.m
  have pos : 0<t := Nat.two_pow_pos _
  have ⟨a,b,c,d⟩ := P.before t (Nat.le_refl _)
  have hdr : E P t 48=true := by simp [P.first,t]
  let h : Header := ⟨P.x.state,P.x.bit⟩
  have ⟨rep,ar,cmd⟩ := boot (P.next t) h hdr P.header.1 P.header.2 a b c d
  have wait : ∀ q, t<q → q<2*t → E P q 48=false ∧ v16 (E P q)=false := by
    intro q lo hi
    obtain ⟨x,y⟩ := P.through P.m q lo (Nat.le_refl _) lo hi
    exact ⟨x,by simp [node_edge,y]⟩
  have fin := waiting (E P) P.next (t+1) (t-1) (Controller.ready h) rfl rep
    (by intro i hi; exact wait _ (by omega) (by omega))
  rw [show t+1+(t-1)=2*t by omega] at fin
  refine ⟨?_,?_⟩
  · have k := P.live_until (t+1) (2*t) ar (by omega)
      (fun q l r => (wait q l r).2)
    exact show pending (E P (2*t)) P.x from ⟨k,.left,fin.1⟩
  intro q hi
  change q<2*t at hi
  by_cases early : q≤t
  · have off := (P.before q early).1
    exact ⟨by simp [out_halt,node_halt,node_edge,off],quiet (by simp [node_listen,off])⟩
  have w := wait q (by omega) hi
  have j := fin.2 (q-(t+1)) (by omega)
  rw [show t+1+(q-(t+1))=q by omega] at j
  exact ⟨by simp [out_halt,node_halt,w.2],j⟩

#print axioms launch
end Program
end CA.Board
