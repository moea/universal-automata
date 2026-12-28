import BankPhysical

/-! Open memory ports. A slot takes two possible incoming packet cuts
and produces a storage plane plus a possible outgoing packet. The network
supplies and accepts the packets. The storage is never reinitialized. -/
namespace CA.Echo.Port
open Diagonal.Pair.Echo

abbrev Stream := Nat → Bool

/-- Writes strictly before slot q, newest first. -/
def history (W : Stream) : Nat → List Nat
  | 0 => []
  | h+1 => if W h then h :: history W h else history W h

def Allowed (W A : Stream) : Prop :=
  A 0 = false ∧ ∀ h, W h = true →
    A h = false ∧ ∀ m, m < h → W m = true → m%3=h%3

def AllowedGap (W A : Stream) : Prop :=
  A 0 = false ∧ ∀ h, W h = true →
    A h = false ∧ ∀ m, m < h → W m = true → ¬Diagonal.Pair.Power (h-m)

theorem Allowed.gap {W A : Stream} (old : Allowed W A) : AllowedGap W A := by
  refine ⟨old.1, fun h hh => ⟨(old.2 h hh).1, ?_⟩⟩
  intro m lt hw hit
  have := (old.2 h hh).2 m lt hw
  exact power_mod _ hit (by omega)

theorem in_history (W : Stream) (q m : Nat) :
    m ∈ history W q ↔ m < q ∧ W m = true := by
  induction q with
  | zero => simp [history]
  | succ q ih =>
    rw [history]
    split
    · rename_i on
      rw [List.mem_cons,ih]
      constructor
      · rintro (eq|⟨lt,b⟩)
        · subst m; exact ⟨by omega,on⟩
        exact ⟨by omega,b⟩
      · rintro ⟨lt,b⟩
        by_cases same : m=q
        · exact .inl same
        exact .inr ⟨by omega,b⟩
    · rename_i off
      rw [ih]
      constructor
      · rintro ⟨lt,b⟩; exact ⟨by omega,b⟩
      · rintro ⟨lt,b⟩
        have ne : m≠q := fun eq => off (eq ▸ b)
        exact ⟨by omega,b⟩

theorem history_order (W : Stream) (q : Nat) : (history W q).Pairwise (· > ·) := by
  induction q with
  | zero => exact List.Pairwise.nil
  | succ q ih =>
    rw [history]
    split
    · exact List.pairwise_cons.mpr ⟨fun m hm => ((in_history W q m).mp hm).1,ih⟩
    exact ih

def move (s : Int) (p : C) : C := fun x y => p (x-s) (y-s)
def writeCut (b : Bool) := if b then live (top ||| bottom) else dark
def readCut (s : Int) (b : Bool) := if b then move s (live CA.Echo.probe) else dark
def send (s : Int) (b : Bool) := if b then move s (live through) else dark

def before (k : Nat) (W : Stream) (q : Nat) := slice k (history W q) (q*2^k-4) 0
def after (k : Nat) (W : Stream) (q : Nat) := slice k (history W (q+1)) (q*2^k+5) 0
def reply (W A : Stream) (q : Nat) : Bool := A q && !(echo (history W q) q)

/-- The two incoming cuts are four physical ticks apart. -/
def flight (r : Nat) (s : Int) (w a : Bool) (p : C) :=
  run r 14 (mix (run r 4 (mix p (writeCut w))) (readCut s a))

theorem move_run (r t : Nat) (s : Int) (p : C) :
    run r t (move s p) = move s (run r t p) := by
  have e (d : C) : move s d = Bank.view d (20-s) := by
    funext x y
    unfold move Bank.view
    rw [show x-20+(20-s)=x-s by omega,show y-20+(20-s)=y-s by omega]
  rw [e,Bank.view_run,e]

theorem move_slice (k : Nat) (ws : List Nat) (t : Nat) (s : Int) :
    move s (slice k ws t s) = slice k ws t 0 := by
  funext x y
  unfold move slice
  rw [show x-s-20+s=x-20+0 by omega,show y-s-20+s=y-20+0 by omega]

theorem read_shift (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (ws : List Nat) (q : Nat) (hq : 0<q) (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int)) :
    let p := slice k ws (q*2^k-2) 0
    run r 14 (mix p (readCut s true)) =
      mix (run r 14 p) (send s (!(echo ws q))) := by
  have e := congrArg (move s) (physicalRead r hr k hk ws q hq s hs xl xr)
  dsimp only at e ⊢
  have m (p a : C) : move s (mix p a) = mix (move s p) (move s a) := rfl
  rw [←move_run,m,m,←move_run,move_slice] at e
  rw [show readCut s true = move s (live CA.Echo.probe) from rfl,e]
  cases echo ws q <;> rfl

private theorem range (W : Stream) (q k : Nat) (size : 32 ≤ 2^k) :
    ∀ w ∈ history W q, w*2^k ≤ q*2^k-4 := by
  intro w hw
  have a := Nat.mul_le_mul_right (2^k) (show w+1 ≤ q from ((in_history _ _ _).mp hw).1)
  rw [Nat.succ_mul] at a
  omega

private theorem join (r a b : Nat) (p : C) : run r b (run r a p) = run r (a+b) p :=
  (iter_add _ _ _ _).symm

/-- The entire outgoing plane after an arbitrary read, write, or idle slot. -/
theorem transactionGap (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (size : 32 ≤ 2^k) (W A : Stream) (ok : AllowedGap W A) (q : Nat) (hq : 0<q)
    (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int)) :
    flight r s (W q) (A q) (before k W q) =
      mix (after k W q) (send s (reply W A q)) := by
  have ample := Nat.mul_le_mul_right (2^k) (show 1 ≤ q by omega)
  rw [Nat.one_mul] at ample
  have past := range W q k size
  unfold flight before after reply
  cases w : W q with
  | true =>
    obtain ⟨off,sep⟩ := ok.2 q w
    rw [off,history,w]
    simp only [ite_true,Bool.false_and,writeCut,readCut,send,Bool.false_eq_true,ite_false,mix_zero]
    have impact := physicalWriteGap r hr k (by omega) size (history W q) q hq
      (fun m hm lt => sep m lt ((in_history _ _ _).mp hm).2)
    dsimp only at impact
    have old := Bank.free r hr k (by omega) _ _ 4 past 0
    rw [show q*2^k-4+4=q*2^k by omega] at old
    have cur : ∀ w ∈ history W (q+1), w*2^k ≤ q*2^k := by
      intro w hw
      exact Nat.mul_le_mul_right (2^k) (show w ≤ q by
        have := ((in_history _ _ _).mp hw).1
        omega)
    have next := Bank.free r hr k (by omega) _ _ 5 cur 0
    simp only [history,w,ite_true] at next
    rw [join,show 4+14=8+2*5 by decide,←join,impact,old,Bank.append_mark _ (by omega)]
    exact next
  | false =>
    rw [history,w]
    simp only [writeCut,Bool.false_eq_true,ite_false,mix_zero]
    have start := Bank.free r hr k (by omega) _ _ 2 past 0
    rw [show q*2^k-4+2=q*2^k-2 by omega] at start
    have mid : ∀ m ∈ history W q, m*2^k ≤ q*2^k-2 :=
      fun m hm => by have := past m hm; omega
    have finish := Bank.free r hr k (by omega) _ _ 7 mid 0
    rw [show q*2^k-2+7=q*2^k+5 by omega] at finish
    rw [show 4=2*2 by decide,start]
    cases a : A q
    · simp only [readCut,Bool.false_eq_true,ite_false,Bool.false_and,send,mix_zero]
      exact finish
    · rw [read_shift r hr k hk _ _ hq s hs xl xr,Bool.true_and]
      exact congrArg (fun p => mix p (send s (!(echo (history W q) q)))) finish

theorem transaction (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (size : 32 ≤ 2^k) (W A : Stream) (ok : Allowed W A) (q : Nat) (hq : 0<q)
    (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int)) :
    flight r s (W q) (A q) (before k W q) =
      mix (after k W q) (send s (reply W A q)) :=
  transactionGap r hr k hk size W A ok.gap q hq s hs xl xr

/-- Evolution between port cuts. -/
theorem coast (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (size : 32 ≤ 2^k) (W : Stream) (q : Nat) :
    run r (2*(2^k-9)) (after k W q) = before k W (q+1) := by
  have past : ∀ w ∈ history W (q+1), w*2^k ≤ q*2^k+5 := by
    intro w hw
    have lt := ((in_history _ _ _).mp hw).1
    have a := Nat.mul_le_mul_right (2^k) (show w ≤ q by omega)
    omega
  unfold before after
  rw [Bank.free r hr k (by omega) _ _ _ past 0,Nat.succ_mul,
      show q*2^k+5+(2^k-9)=q*2^k+2^k-4 by omega]

/-- Sample one pixel inside the possible outgoing packet, off the line. -/
def sensor (s : Int) (p : C) := p (s+23) (s+19)

/-- Remove the observed outgoing packet at the open port. It is handed
to the rest of the circuit. No bit of the memory is selected or written
by this operation. -/
def residual (s : Int) (p : C) := mix p (send s (sensor s p))

theorem observe (s : Int) (k : Nat) (W : Stream) (q : Nat) (b : Bool) :
    sensor s (mix (after k W q) (send s b)) = b := by
  unfold sensor mix after
  rw [slice_off _ _ _ _ _ _ (by omega),Bool.false_xor]
  cases b with
  | false => rfl
  | true =>
    change live through (s+23-s) (s+19-s) = true
    rw [show s+23-s=23 by omega,show s+19-s=19 by omega]
    decide +kernel

theorem residual_exact (s : Int) (k : Nat) (W : Stream) (q : Nat) (b : Bool) :
    residual s (mix (after k W q) (send s b)) = after k W q := by
  rw [residual,observe]
  funext x y
  unfold mix
  cases after k W q x y <;> cases send s b x y <;> rfl

def boot (r k : Nat) (W : Stream) :=
  run r (2*(2^k-4)) (run r 8 (writeCut (W 0)))

theorem boot_exact (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (W : Stream) : boot r k W = before k W 1 := by
  have past : ∀ w ∈ history W 1, w*2^k ≤ 0 := by
    intro w hw
    have a := ((in_history _ _ _).mp hw).1
    rw [show w=0 by omega,Nat.zero_mul]
    exact Nat.le_refl _
  have blank : slice k [] 0 0 = dark := by
    funext x y
    simp [slice,field,state,Diagonal.Pair.paint,Diagonal.Pair.line,fold,dark]
  have start : run r 8 (writeCut (W 0)) = slice k (history W 1) 0 0 := by
    rw [show (1:Nat)=0+1 from rfl,history]
    cases W 0
    · change run r 8 dark = slice k [] 0 0
      rw [blank]
      exact empty r hr 4
    · change run r 8 (live (top ||| bottom)) = slice k [0] 0 0
      have put := Bank.append_mark k (by omega) [] 0
      rw [Nat.zero_mul,blank,zero_mix] at put
      exact (inject r hr).trans put
  unfold boot before
  rw [start,Bank.free r hr k (by omega) _ _ _ past 0,Nat.zero_add,Nat.one_mul]

/-- Input plane at the cut preceding slot n+1, defined by running the
previous physical interactions. No history or logical reply occurs in
this definition. -/
def execute (r k : Nat) (s : Int) (W A : Stream) : Nat → C
  | 0 => boot r k W
  | n+1 => run r (2*(2^k-9))
      (residual s (flight r s (W (n+1)) (A (n+1)) (execute r k s W A n)))

theorem exact_execution_gap (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (size : 32 ≤ 2^k) (W A : Stream) (ok : AllowedGap W A)
    (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int)) (n : Nat) :
    execute r k s W A n = before k W (n+1) := by
  induction n with
  | zero => exact boot_exact r hr k hk W
  | succ n ih =>
    rw [execute,ih,transactionGap r hr k hk size W A ok _ (by omega) s hs xl xr,
        residual_exact,coast r hr k hk size W]

theorem exact_execution (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (size : 32 ≤ 2^k) (W A : Stream) (ok : Allowed W A)
    (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int)) (n : Nat) :
    execute r k s W A n = before k W (n+1) :=
  exact_execution_gap r hr k hk size W A ok.gap s hs xl xr n

def result (r k : Nat) (s : Int) (W A : Stream) (q : Nat) :=
  sensor s (flight r s (W q) (A q) (execute r k s W A (q-1)))

theorem sampledGap (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (size : 32 ≤ 2^k) (W A : Stream) (ok : AllowedGap W A)
    (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int))
    (q : Nat) (hq : 0<q) :
    result r k s W A q = reply W A q := by
  unfold result
  rw [exact_execution_gap r hr k hk size W A ok s hs xl xr, Nat.sub_add_cancel hq,
      transactionGap r hr k hk size W A ok q hq s hs xl xr,observe]

theorem sampled (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (size : 32 ≤ 2^k) (W A : Stream) (ok : Allowed W A)
    (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int))
    (q : Nat) (hq : 0<q) :
    result r k s W A q = reply W A q :=
  sampledGap r hr k hk size W A ok.gap s hs xl xr q hq

#print axioms transaction
#print axioms exact_execution
#print axioms sampled
end CA.Echo.Port
