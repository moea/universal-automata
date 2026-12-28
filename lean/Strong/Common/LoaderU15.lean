import Loader
import Closed

/-! Connecting the finite ten-lane input to arbitrary U15 frames.
Neither the identity of the encoded machine nor a halting bound enters
the timing of the physical loader. -/
namespace CA.Loader
open Stream15 Rule54Lean Tag SourceMachine U15Universal
set_option maxHeartbeats 1800000

def numeric (f : Letter → Bool) : List Letter → Nat
  | [] => 0
  | x::xs => 2*numeric f xs + (f x).toNat

def ofFrame (m : Nat) (x : Frame) (h : 0 < x.row.length) : Word where
  T := 2^m
  width := x.row.length
  nonempty := h
  state := x.state.val
  scan := x.bit
  left := numeric Prod.fst x.row
  right := numeric Prod.snd x.row

def loads (m : Nat) (x : Frame) (h : 0 < x.row.length) (j : Index) (q : Nat) :=
  (ofFrame m x h).bit j q

theorem header (m : Nat) (x : Frame) (h : 0 < x.row.length) (q : Nat) :
    let l := loads m x h
    let on := decide (q=2^m)
    (l 0 q,l 1 q,l 2 q,l 3 q,l 4 q,l 5 q) =
      (on,on && x.bit,on && x.state.val.testBit 0,on && x.state.val.testBit 1,
          on && x.state.val.testBit 2,on && x.state.val.testBit 3) := by
  let pick := 2^m ≤ q ∧ q < 2^m+3*x.row.length ∧ (q-2^m)%3=0
  have first : (decide pick && decide ((q-2^m)/3=0)) = decide (q=2^m) := by
    apply Bool.eq_iff_iff.mpr
    simp only [pick,Bool.and_eq_true,decide_eq_true_eq]
    omega
  unfold pick at first
  simp only [loads,ofFrame,Word.bit,Word.letter,←Bool.and_assoc,first]

theorem idle (m : Nat) (x : Frame) (h : 0 < x.row.length) (q : Nat)
    (none : ∀ i < x.row.length, q≠2^m+3*i) : ∀ j : Index, loads m x h j q = false := by
  intro j
  cases bit : loads m x h j q
  · rfl
  obtain ⟨i,hi,eq,_⟩ := ((ofFrame m x h).when_on j q).mp bit
  exact False.elim (none i hi eq)

private theorem tail_bit (a : Nat) (b : Bool) (i : Nat) :
    (2*a+b.toNat).testBit (i+1) = a.testBit i := by
  rw [Nat.testBit_succ,show (2*a+b.toNat)/2=a by cases b <;> simp <;> omega]

private theorem head_bit (a : Nat) (b : Bool) :
    (2*a+b.toNat).testBit 0 = b := by
  rw [Nat.testBit_zero]
  exact low _ _

theorem transmitted (xs : List Letter) (i : Nat) :
    (packet xs).getD i none =
      if i<xs.length then
        some (((numeric Prod.fst xs).testBit i,(numeric Prod.snd xs).testBit i),decide (i+1=xs.length))
      else none := by
  induction xs generalizing i with
  | nil => simp [packet]
  | cons x xs ih =>
    cases i with
    | zero =>
      have last : xs.isEmpty = decide (0+1=(x::xs).length) := by cases xs <;> simp
      simp only [packet,List.getD_cons_zero,numeric,head_bit,last]
      simp
    | succ i =>
      rw [packet,List.getD_cons_succ,ih]
      simp only [numeric,List.length_cons,Nat.succ_lt_succ_iff,Nat.succ.injEq,tail_bit]

theorem data (m : Nat) (x : Frame) (h : 0 < x.row.length) (i : Nat) :
    let l := loads m x h
    let q := 2^m+3*i
    let v := (packet x.row).getD i none
    (l 6 q,l 7 q,l 8 q,l 9 q) = (valid v,last v,(side v).1,(side v).2) := by
  dsimp only
  rw [transmitted]
  have u : (2^m+3*i-(2^m:Nat))/3 = i := by omega
  have a : (2^m ≤ 2^m+3*i ∧ 2^m+3*i<2^m+3*x.row.length ∧
      (2^m+3*i-2^m)%3=0) ↔ i<x.row.length := by omega
  simp only [loads,Word.bit,ofFrame,a,u,Word.letter]
  by_cases on : i<x.row.length
  · simp [on,valid,side,last]
  simp [on,valid,side,last,zero]

theorem sample (m : Nat) (x : Frame) (h : 0 < x.row.length) (z : Gate.Point)
    (j : Index) (q : Nat) :
    (source 461 (by decide) (anchor z j) ((ofFrame m x h).train j)).emit (16+q*Fabric.Q) =
      Gate.draw (Gate.packet (anchor z j) .Y (loads m x h j q)) := by
  rw [output,Fabric.at_edge]
  simp [jack,CA.Wire.Jack.showAt,Gate.packet,loads]

#print axioms header
#print axioms data
#print axioms idle
#print axioms sample

theorem numeric_word (n a b : Nat) (hl : a<2^n) (hr : b<2^n) :
    numeric Prod.fst (word n a b)=a ∧ numeric Prod.snd (word n a b)=b := by
  induction n generalizing a b with
  | zero =>
    simp only [Nat.pow_zero] at hl hr
    simp only [word,numeric]
    omega
  | succ n ih =>
    rw [Nat.pow_succ] at hl hr
    obtain ⟨u,v⟩ := ih (a/2) (b/2) (by omega) (by omega)
    simp [word,numeric,u,v,decomp]

theorem width_pos {n : Nat} (M : Machine (Fin n)) (z : Fin n × Tape) :
    0 < (input M z).row.length := by
  simp [input,Stream15.encode,length,width]

def compiled {n : Nat} (M : Machine (Fin n)) (z : Fin n × Tape) :=
  ofFrame (Hardware.delay (input M z).row.length) (input M z) (width_pos M z)

theorem configuration {n : Nat} (M : Machine (Fin n)) (z : Fin n × Tape) :
    let c := compile M 0 z
    let w := compiled M z
    w.T = 2^Hardware.delay (width c) ∧ w.width = width c ∧
      w.state = c.state.val ∧ w.scan = c.bit ∧ w.left = c.left ∧ w.right = c.right := by
  intro c w
  obtain ⟨l,r⟩ := enough c
  obtain ⟨u,v⟩ := numeric_word (width c) c.left c.right l r
  unfold c at u v
  simp [w,compiled,ofFrame,input,Stream15.encode,length,c,u,v]

theorem timing (x : Frame) : Hardware.delay x.row.length%2=0 ∧
    (8*(2*6+3*(x.row.length+4))+1) ≤ 2^Hardware.delay x.row.length := by
  exact ⟨by unfold Hardware.delay; omega,Hardware.delay_ok _⟩

#print axioms configuration
#print axioms timing
end CA.Loader
