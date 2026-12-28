import Epoch
import Slots

/-! A shared diagonal for the four fields of successive tape words.
Theorem H uses a separate controller with two banks of four lines each.
This open port uses the more general gap condition in Epoch.lean. -/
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
  have uniq : ∀ w ∈ history W q, tap q w = true ↔ w=q-T := by
    intro w hw
    obtain ⟨lt,on⟩ := (in_history _ _ _).mp hw
    rw [tap_spec,unique p lo s (past w lt on) lt]
    omega
  apply Bool.eq_iff_iff.mpr
  rw [Bank.fold_match _ _ _ ((history_order W q).imp (fun a => Nat.ne_of_gt a)) uniq, in_history]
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
