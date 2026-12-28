import Encoding
import LoaderU15
import PortEngine

/-! Register-level stimulus for the placed board. The initialized
register array and physical input wires define a unique board state
at each slot. Arbitrary rows remain a parameter of the bank signals. -/
namespace CA.Board
open Stream15 CA.Echo
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

structure Program where
  z : Port.Setup
  m : Nat
  even : m%2=0
  x : Frame
  pos : 0<x.row.length
  rows : Rows

def returning (z : Port.Setup) (W A : Port.Stream) (q : Nat) :=
  if 0<q then !(Port.sense z W A q) else false

theorem raw_eq (z : Port.Setup) (W A : Port.Stream) (ok : Port.Allowed W A) (q : Nat) :
    returning z W A q = Port.reply W A q := by
  unfold returning
  split
  · rename_i h
    rw [Port.sense,Bool.not_not,Port.sampled _ z.host _ z.exp z.size W A ok _ z.off z.lo z.hi q h]
  · rw [show q=0 by omega,Port.reply,ok.1]
    rfl

def Program.raw (P : Program) (c : Nat) (f : Sample → Bool) (q : Nat) :=
  returning P.z (Port.writes P.m 6 P.x.row.length c (track f P.rows)) (Port.listens c) q

def Program.inputs (P : Program) (q : Nat) : Env
  | 48 => Loader.loads P.m P.x P.pos 0 q
  | 49 => returning P.z Port.clockWrite Port.clockRead q
  | 50 => Loader.loads P.m P.x P.pos 2 q
  | 51 => Loader.loads P.m P.x P.pos 3 q
  | 52 => Loader.loads P.m P.x P.pos 4 q
  | 53 => Loader.loads P.m P.x P.pos 5 q
  | 54 => P.raw 1 valid q
  | 55 => P.raw 2 valid q
  | 56 => P.raw 1 last q
  | 57 => P.raw 2 last q
  | 58 => P.raw 1 (fun v => (side v).1) q
  | 59 => P.raw 2 (fun v => (side v).1) q
  | 60 => P.raw 1 (fun v => (side v).2) q
  | 61 => P.raw 2 (fun v => (side v).2) q
  | 62 => Loader.loads P.m P.x P.pos 1 q
  | 63 => Loader.loads P.m P.x P.pos 6 q
  | 64 => Loader.loads P.m P.x P.pos 7 q
  | 65 => Loader.loads P.m P.x P.pos 8 q
  | 66 => Loader.loads P.m P.x P.pos 9 q
  | i => decide (i=1)

def E (P : Program) : Nat → Env
  | 0 => fun i => if 2≤i ∧ i<48 then false else P.inputs 0 i
  | q+1 => fun i => if 2≤i ∧ i<48 then feedback (E P q) i else P.inputs (q+1) i

namespace Program
variable (P : Program)

theorem next (q : Nat) : follows (E P q) (E P (q+1)) := by
  intro i lo hi
  simp [E,lo,hi]

theorem initial (i : Nat) (lo : 2≤i) (hi : i<48) : E P 0 i=false := by
  simp [E,lo,hi]

theorem at_input (q i : Nat) (hi : 48≤i) : E P q i = P.inputs q i := by
  cases q <;> simp [E,show ¬i<48 by omega]

theorem clock (q : Nat) (hq : 0<q) :
    E P q 49 = !(Port.sense P.z Port.clockWrite Port.clockRead q) := by
  rw [P.at_input q 49 (by decide),inputs,returning,if_pos hq]

theorem clock0 : E P 0 49 = false := by
  rw [P.at_input 0 49 (by decide)]
  rfl

theorem first (q : Nat) : E P q 48 = decide (q=2^P.m) := by
  rw [P.at_input q 48 (by decide)]
  exact congrArg Prod.fst (Loader.header P.m P.x P.pos q)

theorem header : code (E P (2^P.m) 50) (E P (2^P.m) 51)
    (E P (2^P.m) 52) (E P (2^P.m) 53) = P.x.state.val ∧
    E P (2^P.m) 62 = P.x.bit := by
  have h := Loader.header P.m P.x P.pos (2^P.m)
  simp only [Prod.mk.injEq,decide_true,Bool.true_and] at h
  rw [P.at_input _ 50 (by decide),P.at_input _ 51 (by decide),
    P.at_input _ 52 (by decide),P.at_input _ 53 (by decide),P.at_input _ 62 (by decide)]
  simp only [inputs,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,code_bits,and_self]

theorem load (i : Nat) :
    let e := E P (2^P.m+3*i)
    (e 63,e 64,e 65,e 66) = outputs ((packet P.x.row).getD i none) := by
  dsimp only
  rw [P.at_input _ 63 (by decide),P.at_input _ 64 (by decide),
    P.at_input _ 65 (by decide),P.at_input _ 66 (by decide)]
  exact Loader.data P.m P.x P.pos i

theorem no_load (q : Nat) (h : ∀ i<P.x.row.length, q≠2^P.m+3*i) :
    let e := E P q
    (e 63,e 64,e 65,e 66) = outputs none := by
  dsimp only
  rw [P.at_input _ 63 (by decide),P.at_input _ 64 (by decide),
    P.at_input _ 65 (by decide),P.at_input _ 66 (by decide)]
  simp only [inputs,Loader.idle P.m P.x P.pos q h]
  rfl

theorem raw_off (c : Nat) (f : Sample → Bool) (q : Nat) (off : Port.listens c q=false) :
    P.raw c f q = false := by
  rw [raw,raw_eq _ _ _ (Port.bank_ok _ _ _ _ (by decide) _),Port.reply,off]
  rfl

theorem choose (n q : Nat) (pos : 0<q) (res : q%3=(2*start P.m n)%3)
    (sel : E P q 11=decide (q%3=2)) (f : Sample → Bool) :
    (!(if E P q 11 then P.raw 1 f q else P.raw 2 f q)) =
      Port.sample P.z P.m 6 P.x.row.length n (track f P.rows) q := by
  have a := power_phase (P.m+n)
  change start P.m n%3 = _ at a
  unfold Port.sample raw returning
  rw [sel,if_pos pos,if_pos pos]
  split at a
  · rw [a,decide_eq_true (show q%3=2 by omega),if_pos rfl,Bool.not_not]
  · rw [a,decide_eq_false (show ¬q%3=2 by omega),if_neg (by decide),Bool.not_not]

theorem response (n q : Nat) (lo : 2*start P.m n ≤ q) (_hi : q < 4*start P.m n)
    (res : q%3=(2*start P.m n)%3) (sel : E P q 11=decide (q%3=2)) :
    sampled (E P q) = Physical.response P.z P.m P.x.row.length n P.rows q := by
  have positive : 0 < start P.m n := Nat.two_pow_pos _
  have atq := P.choose n q (by omega) res sel
  rw [sampled,sampleValid,sampleLast,sampleLeft,sampleRight,node_seen,node_end,node_lo,node_hi,
    P.at_input _ 54 (by decide),P.at_input _ 55 (by decide),P.at_input _ 56 (by decide),
    P.at_input _ 57 (by decide),P.at_input _ 58 (by decide),P.at_input _ 59 (by decide),
    P.at_input _ 60 (by decide),P.at_input _ 61 (by decide)]
  simp only [inputs,atq,Physical.response]

#print axioms next
#print axioms first
#print axioms header
#print axioms load
#print axioms response
end Program
end CA.Board
