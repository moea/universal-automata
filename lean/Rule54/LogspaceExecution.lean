import LogspacePrimitives

/-! A deterministic stack machine for the printer language. Each frame has a
static program label and at most three bounded registers. Loop back edges
discard the frame for the previous iteration. The transcript in Trace is
a proof index, never an argument to the step function. -/
namespace Detector.Loader.Execution

abbrev Reg (B : Nat) := Fin (B+1)

def reg (B a : Nat) : Reg B := ⟨min B a, by omega⟩

variable {B D : Nat}

theorem val {a : Nat} (h : a ≤ B) : (reg B a).val = a := Nat.min_eq_right h

@[simp] theorem reg_zero : reg B 0 = 0 := Fin.ext (Nat.min_eq_right (Nat.zero_le _))

theorem fits (a : Reg B) : a.val ≤ B := Nat.le_of_lt_succ a.isLt

inductive Frame (B : Nat) where
  | run (p : Expr) (x y : Reg B)
  | next (p : Expr) (x y : Reg B)
  | join (p : Expr) (x y a : Reg B)
  | loop (parity : Bool) (body : Expr) (x acc : Reg B)
  | back (parity : Bool) (body : Expr) (x j acc : Reg B)
  | send (bit : Expr) (i : Reg B)
  | put (bit : Expr) (i len : Reg B)

abbrev State (B : Nat) := List (Frame B) × Reg B

/-- The only output transition is put. An empty stack is terminal. -/
def tick (w : List Bool) : State B → State B × List Bool
  | ([],r) => (([],r),[])
  | (.run p x y :: s,r) =>
    match p with
    | .x => ((s,x),[])
    | .y => ((s,y),[])
    | .size => ((s,reg B (sizeReg B w)),[])
    | .lit n => ((s,reg B n),[])
    | .read a | .table _ a | .round a | .add a _ | .sub a _ | .band a _
    | .ifLt a _ _ _ | .call a _ | .sum a _ | .parity a _ =>
      ((.run a x y :: .next p x y :: s,r),[])
  | (.next p x y :: s,r) =>
    match p with
    | .read _ => ((s,reg B (readReg w r.val).toNat),[])
    | .table t _ => ((s,reg B (readReg t r.val).toNat),[])
    | .round _ => ((s,reg B (roundReg B r.val)),[])
    | .add _ b | .sub _ b | .band _ b | .ifLt _ b _ _ =>
      ((.run b x y :: .join p x y r :: s,r),[])
    | .call _ f => ((.run f r 0 :: s,r),[])
    | .sum _ f => ((.loop false f x 0 :: s,r),[])
    | .parity _ f => ((.loop true f x 0 :: s,r),[])
    | _ => ((s,r),[])
  | (.join p x y a :: s,r) =>
    match p with
    | .add _ _ => ((s,reg B (addReg B a.val r.val)),[])
    | .sub _ _ => ((s,reg B (a.val-r.val)),[])
    | .band _ _ => ((s,reg B (bandReg B a.val r.val)),[])
    | .ifLt _ _ yes no => ((.run (if a.val < r.val then yes else no) x y :: s,r),[])
    | _ => ((s,r),[])
  | (.loop parity f x acc :: s,r) =>
    if r.val = 0 then ((s,acc),[]) else
    let j := reg B (r.val-1)
    ((.run f j x :: .back parity f x j acc :: s,r),[])
  | (.back parity f x j acc :: s,r) =>
    let v := if parity then ((r.val == 1) ^^ (acc.val == 1)).toNat
      else addReg B acc.val r.val
    ((.loop parity f x (reg B v) :: s,j),[])
  | (.send bit i :: s,r) =>
    if i.val < r.val then ((.run bit i 0 :: .put bit i r :: s,r),[]) else ((s,r),[])
  | (.put bit i len :: s,r) =>
    ((.send bit (reg B (i.val+1)) :: s,len),[r.val == 1])

/-- Every transition checks the stack budget D. -/
inductive Trace (w : List Bool) (B D : Nat) : State B → List Bool → State B → Prop
  | one {a b out} : a.1.length ≤ D → tick w a = (b,out) → Trace w B D a out b
  | trans {a b c out rest} : Trace w B D a out b → Trace w B D b rest c →
      Trace w B D a (out ++ rest) c

/-- Maximum number of live frames, computed from syntax alone. -/
def depth : Expr → Nat
  | .read a | .table _ a | .round a => depth a + 1
  | .add a b | .sub a b | .band a b | .call a b | .sum a b | .parity a b =>
    max (depth a) (depth b) + 1
  | .ifLt a b yes no => max (max (depth a) (depth b)) (max (depth yes) (depth no)) + 1
  | _ => 1

theorem positive (p : Expr) : 1 ≤ depth p := by cases p <;> simp [depth]

variable {w : List Bool}

private theorem Trace.thenDo {a b c : State B} {out : List Bool}
    (h : Trace w B D a [] b) (g : Trace w B D b out c) : Trace w B D a out c :=
  h.trans g

private theorem lead {a c : State B} {out : List Bool}
    (fit : a.1.length ≤ D) (empty : (tick w a).2 = [])
    (g : Trace w B D (tick w a).1 out c) : Trace w B D a out c :=
  (Trace.one fit (show tick w a = ((tick w a).1,[]) from Prod.ext rfl empty)).thenDo g

private def Executes (w : List Bool) (B D : Nat) (p : Expr) : Prop :=
  ∀ (x y r : Reg B) (s : List (Frame B)), depth p + s.length ≤ D →
    Trace w B D (.run p x y :: s,r) [] (s,reg B (p.eval w B x.val y.val))

private theorem sum_exec (hB : 1 ≤ B) {f : Expr} (hf : Executes w B D f)
    (x : Reg B) (s : List (Frame B)) (hd : depth f + 1 + s.length ≤ D)
    (n a : Nat) (hn : n ≤ B) (ha : a ≤ B) :
    Trace w B D (.loop false f x (reg B a) :: s,reg B n) []
      (s,reg B (sumLoop B (fun i => f.eval w B i x.val) n a)) := by
  induction n generalizing a with
  | zero => exact .one (by simp; omega) (by simp [tick,sumLoop])
  | succ n ih =>
    apply lead (by simp; omega) (by simp [tick,val hn])
    simp only [tick,val hn,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    apply Trace.thenDo (hf _ _ _ _ (by simp; omega))
    apply lead (by simp; omega) rfl
    have hn' : n ≤ B := by omega
    simp only [tick,val hn',val ha,val (f.bounded w hB hn' (fits x)),
      Bool.false_eq_true,if_false,addReg_eq,sumLoop]
    exact ih _ hn' (Nat.min_le_left _ _)

private theorem parity_exec (hB : 1 ≤ B) {f : Expr} (hf : Executes w B D f)
    (x : Reg B) (s : List (Frame B)) (hd : depth f + 1 + s.length ≤ D)
    (n : Nat) (a : Bool) (hn : n ≤ B) :
    Trace w B D (.loop true f x (reg B a.toNat) :: s,reg B n) []
      (s,reg B (xorLoop (fun i => f.eval w B i x.val == 1) n a).toNat) := by
  induction n generalizing a with
  | zero => exact .one (by simp; omega) (by simp [tick,xorLoop])
  | succ n ih =>
    apply lead (by simp; omega) (by simp [tick,val hn])
    simp only [tick,val hn,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    apply Trace.thenDo (hf _ _ _ _ (by simp; omega))
    apply lead (by simp; omega) rfl
    have hn' : n ≤ B := by omega
    simp only [tick,val hn',val (Nat.le_trans (bit_bounded a) hB),
      val (f.bounded w hB hn' (fits x)),if_true,xorLoop]
    have e : (a.toNat == 1) = a := by cases a <;> rfl
    rw [e]
    exact ih _ hn'

private theorem executes (hB : 1 ≤ B) (p : Expr) : Executes w B D p := by
  induction p <;> intro x y r s hd <;> simp only [depth] at hd
  case x => exact .one (by simp; omega) (by simp [tick,Expr.eval,Fin.ext_iff,val (fits x)])
  case y => exact .one (by simp; omega) (by simp [tick,Expr.eval,Fin.ext_iff,val (fits y)])
  case lit => exact .one (by simp; omega) (by simp [tick,Expr.eval,reg])
  case size => exact .one (by simp; omega) (by simp [tick,Expr.eval,sizeReg_eq])
  all_goals apply lead (by simp; omega) rfl
  all_goals simp only [tick]
  case read a ia | table _ a ia | round a ia =>
    apply Trace.thenDo (ia _ _ _ _ (by simp; omega))
    have ha := a.bounded w hB (fits x) (fits y)
    exact .one (by simp; omega) (by simp [tick,Expr.eval,val ha,readReg_eq,roundReg_eq ha])
  case call a f ia hf =>
    apply Trace.thenDo (ia _ _ _ _ (by simp; omega))
    apply lead (by simp; omega) rfl
    simpa only [tick,Expr.eval,val (a.bounded w hB (fits x) (fits y)),Fin.val_zero] using
      hf (reg B (a.eval w B x.val y.val)) 0 (reg B (a.eval w B x.val y.val)) s (by omega)
  case sum a f ia hf =>
    apply Trace.thenDo (ia _ _ _ _ (by simp; omega))
    apply lead (by simp; omega) rfl
    simpa only [tick,Expr.eval,reg_zero] using
      sum_exec hB hf x s (by omega) _ 0 (a.bounded w hB (fits x) (fits y)) (Nat.zero_le _)
  case parity a f ia hf =>
    apply Trace.thenDo (ia _ _ _ _ (by simp; omega))
    apply lead (by simp; omega) rfl
    simpa only [tick,Expr.eval,Bool.toNat_false,reg_zero] using
      parity_exec hB hf x s (by omega) _ false (a.bounded w hB (fits x) (fits y))
  case add a b ia ib | sub a b ia ib | band a b ia ib =>
    apply Trace.thenDo (ia _ _ _ _ (by simp; omega))
    apply lead (by simp; omega) rfl
    simp only [tick]
    apply Trace.thenDo (ib _ _ _ _ (by simp; omega))
    have ha := a.bounded w hB (fits x) (fits y)
    have hb := b.bounded w hB (fits x) (fits y)
    exact .one (by simp; omega) (by simp [tick,Expr.eval,val ha,val hb,addReg_eq,bandReg_eq ha hb])
  case ifLt a b yes no ia ib iy ino =>
    apply Trace.thenDo (ia _ _ _ _ (by simp; omega))
    apply lead (by simp; omega) rfl
    simp only [tick]
    apply Trace.thenDo (ib _ _ _ _ (by simp; omega))
    apply lead (by simp; omega) rfl
    simp only [tick,Expr.eval,val (a.bounded w hB (fits x) (fits y)),
      val (b.bounded w hB (fits x) (fits y))]
    split
    · exact iy _ _ _ _ (by omega)
    · exact ino _ _ _ _ (by omega)

def initial (p : Writer) (B : Nat) : State B :=
  ([.run p.length 0 0, .send p.bit 0],0)

def frames (p : Writer) := max (depth p.length) (depth p.bit) + 1

private theorem emits (bit : Expr) (hB : 1 ≤ B) (hd : depth bit + 1 ≤ D)
    (n i : Nat) (hi : i+n ≤ B) :
    Trace w B D ([.send bit (reg B i)], reg B (i+n))
      (List.ofFn (fun j : Fin n => bit.eval w B (i+j.val) 0 == 1)) ([],reg B (i+n)) := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.add_zero,List.ofFn_zero]
    exact .one (by simp; omega) (by simp [tick])
  | succ n ih =>
    have h : i ≤ B := by omega
    have less : i < i+(n+1) := by omega
    rw [List.ofFn_succ]
    apply lead (by simp; omega) (by simp [tick, val h, val hi,less])
    simp only [tick, val h, val hi,less,if_true]
    apply Trace.thenDo (executes hB bit _ _ _ _ (by simpa using hd))
    have body := bit.bounded w hB h (Nat.zero_le _)
    have more := ih (i+1) (by omega)
    rw [show i+1+n = i+(n+1) by omega] at more
    have arg (j : Fin n) : i+j.succ.val = i+1+j.val := by simp; omega
    simp only [arg, Fin.val_zero, Nat.add_zero]
    exact Trace.trans (out:=[bit.eval w B i 0 == 1]) (.one (by simp; have := positive bit; omega)
      (by simp only [tick, val h, val body])) more

/-- A complete terminating execution. The expression depth is independent
of the input length, including inside the loops. -/
theorem writes (p : Writer) (w : List Bool) (hB : 1 ≤ B) :
    ∃ r, Trace w B (frames p) (initial p B) (p.output w B) ([],r) := by
  refine ⟨reg B (p.length.eval w B 0 0), ?_⟩
  apply Trace.thenDo (executes hB p.length _ _ _ _ (by simp [frames]; omega))
  simpa only [Writer.output,reg_zero,Nat.zero_add,Fin.val_zero] using
    emits (w := w) p.bit hB (D := frames p) (by simp [frames]; omega) (p.length.eval w B 0 0) 0
      (by rw [Nat.zero_add]; exact p.length.bounded w hB (Nat.zero_le _) (Nat.zero_le _))

end Detector.Loader.Execution
