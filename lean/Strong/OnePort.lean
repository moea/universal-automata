import Epoch
import Slots

/-! A shared diagonal for the four fields of successive tape words.

This supplement uses the same physical rules and the open memory port.
Run it after retaining a fresh build of Strong with --keep DIR.

    export ELAN_TOOLCHAIN=leanprover/lean4:v4.23.0
    export LEAN_PATH="$DIR/Rule453:$DIR/main/.lake/build/lib/lean:$DIR/upstream/.verify"
    lean -s65536 lean/Strong/OnePort.lean

The result quantifies over both hosts. Theorem H uses a separate controller
with two banks of four lines each.

Generalise the isolated port in Strong/Common/Epoch.lean by allowing
any two write slots separated by a non-power of two. The lemma
CA.Diagonal.Pair.Echo.quiet_before gives the required blank window directly.
Adapted from Interface.physicalWrite and the port execution proof. -/
namespace CA.Echo
open Sparse461 Diagonal.Pair.Echo
theorem write_safe (r : Nat) (hr : r ∈ [453,461])
    (k : Nat) (hk : 1 ≤ k) (big : 32 ≤ 2^k)
    (L : List Nat) (h : Nat) (hh : 0<h)
    (phase : ∀ m ∈ L, m<h → ¬Diagonal.Pair.Power (h-m)) :
    let p := slice k L (h*2^k-4) 0
    run r 8 (mix p (live (top ||| bottom))) = mix (run r 8 p) (live mark) := by
  intro p
  apply embed r 8 p dark _ _ _ _ writeSupport
  · intro i j l u
    by_cases e : i=j
    · subst j
      exact quiet_before k hk L h 4 hh (by decide) (by omega) phase (i-20+0) (by omega) (by omega)
    · exact slice_off _ _ _ _ _ _ e
  · rw [zero_mix,show run r 8 dark = dark from empty r hr 4,zero_mix,inject r hr]

namespace Port

def AllowedGap (W A : Stream) : Prop :=
  A 0 = false ∧ ∀ h, W h = true →
    A h = false ∧ ∀ m, m < h → W m = true → ¬Diagonal.Pair.Power (h-m)

private theorem gRange (W : Stream) (q k : Nat) (size : 32 ≤ 2^k) :
    ∀ w ∈ history W q, w*2^k ≤ q*2^k-4 := by
  intro w hw
  have a := Nat.mul_le_mul_right (2^k) (show w+1 ≤ q from ((in_history _ _ _).mp hw).1)
  rw [Nat.succ_mul] at a
  omega

private theorem gJoin (r a b : Nat) (p : C) : run r b (run r a p) = run r (a+b) p :=
  (iter_add _ _ _ _).symm

theorem transactionGap (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (size : 32 ≤ 2^k) (W A : Stream) (ok : AllowedGap W A) (q : Nat) (hq : 0<q)
    (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int)) :
    flight r s (W q) (A q) (before k W q) =
      mix (after k W q) (send s (reply W A q)) := by
  have ample := Nat.mul_le_mul_right (2^k) (show 1 ≤ q by omega)
  rw [Nat.one_mul] at ample
  have past := gRange W q k size
  unfold flight before after reply
  cases w : W q with
  | true =>
    obtain ⟨off,sep⟩ := ok.2 q w
    rw [off,history,w]
    simp only [ite_true,Bool.false_and,writeCut,readCut,send,Bool.false_eq_true,ite_false,mix_zero]
    have impact := write_safe r hr k (by omega) size (history W q) q hq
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
    rw [gJoin,show 4+14=8+2*5 by decide,←gJoin,impact,old,Bank.append_mark _ (by omega)]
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

theorem sampledGap (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (size : 32 ≤ 2^k) (W A : Stream) (ok : AllowedGap W A)
    (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int))
    (q : Nat) (hq : 0<q) :
    result r k s W A q = reply W A q := by
  unfold result
  rw [exact_execution_gap r hr k hk size W A ok s hs xl xr, Nat.sub_add_cancel hq,
      transactionGap r hr k hk size W A ok q hq s hs xl xr,observe]

#print axioms sampledGap
end Port
end CA.Echo

/-! Alternative to the isolated schedule in Strong/Common/OneLine.lean.
With an even initial exponent, write phases alternate between 1 and 2
modulo 6. Their read phases alternate between 5 and 4. Older words are
too far away to echo and overlapping writes are 3 modulo 6 slots away.
Each pair occupies 4 fields at 6 slots per field. The next word can use
a fixed lag of 63 from each read. This verifies the isolated port only.
A complete controller and physical routing remain open. -/
namespace CA.OnePort
open CA CA.Echo CA.Echo.Port CA.Diagonal.Pair CA.Diagonal.Pair.Echo
set_option maxHeartbeats 2000000

def write (T n a : Nat) := T + 63*(n+1) + 6*a

theorem schedule (T n a : Nat) :
    write (2*T) (n+1) a = write T n a + T + 63 := by unfold write; omega

theorem room_for_word {m b : Nat} (big : 8*(126+24*b)+1 ≤ 2^m)
    (n i j : Nat) (hi : i < b+2*n) (hj : j<4) :
    start m n ≤ write (start m n) n (4*i+j) ∧
    8 * write (start m n) n (4*i+j) < 9 * start m n := by
  have h : 8*(63*(n+2)+24*(b+2*n)) < start m n := by
    clear hi
    induction n with
    | zero => simp only [start,Nat.add_zero]; omega
    | succ n ih => rw [double]; omega
  unfold write
  omega

def sample (T q : Nat) : Prop :=
  2*T ≤ q ∧ 4*q ≤ 9*T ∧ q%6 = (if T%6 = 4 then 5 else 4)

def possible (T w : Nat) : Prop :=
  w%3 ≠ 0 ∧ (8*w ≤ 9*T ∨ w%6 = (if T%6 = 4 then 2 else 1))

theorem phase {T : Nat} (p : Power T) (lo : 4 ≤ T) : T%6=4 ∨ T%6=2 := by
  have no:=power_mod _ p
  obtain ⟨a,rfl⟩ := p
  cases a with
  | zero => contradiction
  | succ k => rw [Nat.pow_succ] at *; omega

theorem unique {T q w : Nat} (p : Power T) (lo : 4 ≤ T)
    (s : sample T q) (past : possible T w) (lt : w < q) :
    Power (q-w) ↔ w+T=q := by
  have ph := phase p lo
  obtain ⟨a,rfl⟩ := p
  obtain ⟨l,h,r⟩ := s
  obtain ⟨z,old|fresh⟩ := past
  · constructor
    · rintro ⟨k,e⟩
      by_cases early : k<a
      · have b := Nat.pow_le_pow_right (show 0<2 by decide) early
        rw [Nat.pow_succ] at b
        omega
      by_cases late : a+2≤k
      · have b := Nat.pow_le_pow_right (show 0<2 by decide) late
        rw [Nat.pow_succ,Nat.pow_succ] at b
        omega
      rcases (show k=a ∨ k=a+1 by omega) with rfl|rfl
      · omega
      · rw [Nat.pow_succ] at e
        split at r <;> omega
    · intro e; exact ⟨a,by omega⟩
  · constructor
    · intro hit
      have gap : (q-w)%3=0 := by
        split at r <;> split at fresh <;> omega
      exact False.elim (power_mod _ hit gap)
    · intro e; exact ⟨a,by omega⟩

theorem read {T q : Nat} {W : Stream} (p : Power T) (lo : 4 ≤ T)
    (s : sample T q) (past : ∀ w < q, W w = true → possible T w) :
    echo (history W q) q = W (q-T) := by
  have lower := s.1
  have h : ∀ ws : List Nat, ws.Nodup → (∀ w ∈ ws, w ∈ history W q) →
      (echo ws q = true ↔ q-T ∈ ws) := by
    intro ws
    induction ws with
    | nil => simp [echo,fold]
    | cons w ws ih =>
      intro nd sub
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
      obtain ⟨lt,on⟩ := (in_history W q w).mp (sub w (by simp))
      have b := ih tail (fun v hv => sub v (by simp [hv]))
      have a := (unique p lo s (past w lt on) lt)
      have hit : tap q w = true ↔ w=q-T := by rw [tap_spec,a]; omega
      change (tap q w ^^ echo ws q) = true ↔ _
      by_cases e : w=q-T
      · subst w
        have no : echo ws q = false := Bool.eq_false_iff.mpr (fun u => absent (b.mp u))
        simp [hit.mpr rfl,no]
      · have no := Bool.eq_false_iff.mpr (fun u => e (hit.mp u))
        simp [no,b,Ne.symm e]
  have := s.1
  apply Bool.eq_iff_iff.mpr
  rw [h _ (history_order W q |>.imp (fun a => Nat.ne_of_gt a)) (fun _ a => a), in_history]
  exact and_iff_right (by omega)

def Scheduled (m b : Nat) (W : Stream) : Prop :=
  ∀ w, W w = true → ∃ n i j, i < b+2*n ∧ j<4 ∧
    w = write (start m n) n (4*i+j)

variable {m b : Nat} (big : 8*(126+24*b)+1 ≤ 2^m)
include big

theorem ample (n : Nat) : 4 ≤ start m n := by
  have h := Nat.pow_le_pow_right (show 0<2 by decide) (show m ≤ m+n by omega)
  unfold start
  omega


variable (even : m%2=0)
include even

theorem parity (n : Nat) :
    start m n % 6 = if n%2=0 then 4 else 2 := by
  have a:=power_phase (m+n)
  have f:=phase (T:=start m n) ⟨m+n,rfl⟩ (ample big n)
  unfold start at *
  split at a <;> split <;> omega

theorem residue (n a : Nat) :
    write (start m n) n a%6 = if n%2=0 then 1 else 2 := by
  have h:=parity big even n
  unfold write
  split at h <;> split <;> omega

theorem selected (n i j : Nat) (hi : i < b+2*n) (hj : j<4) :
    sample (start m n) (write (start m n) n (4*i+j) + start m n) := by
  have h:=parity big even n
  have d:=residue big even n (4*i+j)
  have f:=room_for_word big n i j hi hj
  unfold sample
  split at h <;> split at d <;> split <;> omega

theorem admissible {W A : Stream} (sw : Scheduled m b W)
    (reads : ∀ q, A q = true → q%6=4 ∨ q%6=5) : AllowedGap W A := by
  constructor
  · cases h : A 0
    · rfl
    · have := reads 0 h; omega
  · intro w hw
    obtain ⟨n,i,j,hi,hj,rfl⟩ := sw _ hw
    have a:= residue big even n (4*i+j)
    have f := room_for_word big n i j hi hj
    constructor
    · cases e : A (write (start m n) n (4*i+j))
      · rfl
      · have := reads _ e; split at a <;> omega
    · intro w lt hw hit
      obtain ⟨k,u,v,hu,hv,rfl⟩ := sw _ hw
      have c:= residue big even k (4*u+v)
      have g:= room_for_word big k u v hu hv
      by_cases e : n=k
      · subst k
        have h:=power_mod _ hit
        omega
      have gap : 1 < write (start m n) n (4*i+j) - write (start m k) k (4*u+v) := by
        rcases Nat.lt_or_gt_of_ne e with p | p
        · have h : start m (n+1) ≤ start m k := Nat.pow_le_pow_right (by decide) (by omega)
          rw [double] at h
          omega
        · have h : start m (k+1) ≤ start m n := Nat.pow_le_pow_right (by decide) (by omega)
          rw [double] at h
          have := ample big k
          omega
      have no:=power_mod _ hit
      obtain ⟨t,d⟩:=hit
      cases t with
      | zero => simp only [Nat.pow_zero] at d; omega
      | succ t => rw [Nat.pow_succ] at d; split at a <;> split at c <;> omega

theorem pastOK {W : Stream} (sw : Scheduled m b W) {q n : Nat}
    (s : sample (start m n) q) : ∀ w < q, W w = true → possible (start m n) w := by
  intro w lt hw
  obtain ⟨k,i,j,hi,hj,rfl⟩ := sw _ hw
  have pos := ample big k
  have f := room_for_word big k i j hi hj
  have h:=residue big even k (4*i+j)
  refine ⟨by split at h <;> omega, ?_⟩
  by_cases old : k ≤ n
  · left
    have h : start m k ≤ start m n := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  right
  have next : k = n+1 := by
    apply Classical.byContradiction
    intro h
    have l : start m (n+2) ≤ start m k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [double,double] at l
    have := s.2.1
    omega
  subst k
  have ph:=parity big even n
  split at h <;> split at ph <;> split <;> omega

/-- The output of the paper's isolated physical port for every selected
    slot, even while a new word is being written into that same port. -/
theorem port_read (r : Nat) (hr : r ∈ [453,461]) {W A : Stream}
    (sw : Scheduled m b W) (sa : ∀ q, A q = true → q%6 = 4 ∨ q%6 = 5)
    {q n : Nat} (s : sample (start m n) q) (on : A q = true) :
    result r 176 0 W A q = !(W (q - start m n)) := by
  have allow := admissible big even sw sa
  have pos := ample big n
  have := s.1
  rw [sampledGap r hr 176 (by decide) (by decide) W A allow 0 (by decide)
        (by decide) (by decide) q (by omega), reply, on, Bool.true_and,
        read ⟨m+n,rfl⟩ pos s (pastOK big even sw s)]
  rfl

#print axioms port_read
end CA.OnePort
