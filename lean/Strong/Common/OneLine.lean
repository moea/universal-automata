import Epoch
import Slots

/- One data line, plus the separate clock. This is a scheduling lemma
   for the existing physical port, without a controller or a layout. -/
namespace CA.OneLine
open CA CA.Echo CA.Echo.Port CA.Diagonal.Pair CA.Diagonal.Pair.Echo

-- T is a power of two at least four. Consecutive frames have phases 4,8.
theorem phase {T : Nat} (p : Power T) (lo : 4 ≤ T) :
    T % 12 = 4 ∨ T % 12 = 8 := by
  obtain ⟨a,rfl⟩ := p
  match a with
  | 0 | 1 => contradiction
  | k+2 =>
    clear lo
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega

def shift (T : Nat) := if T % 12 = 4 then 8 else 1
-- Four fields of pair i occupy a = 4*i, ..., 4*i+3.
def write (T n a : Nat) := T + 120*(n+1) + shift T + 12*a

theorem schedule {T n a : Nat} (p : Power T) (lo : 4 ≤ T) :
    write T n a % 3 = 0 ∧
    (write T n a + T) % 12 = (if T%12 = 4 then 4 else 5) ∧
    write (2*T) (n+1) a = write T n a + T + (if T%12 = 4 then 113 else 127) := by
  have := phase p lo
  unfold write shift
  split <;> split <;> omega

theorem room_for_word {m b : Nat} (big : 64*(120 + 48*(b+10)) ≤ 2^m)
    (n i j : Nat) (hi : i < b+2*n) (hj : j<4) :
    start m n ≤ write (start m n) n (4*i+j) ∧
    8 * write (start m n) n (4*i+j) < 9 * start m n := by
  have h : 8*(120*(n+2)+8+48*(b+2*n)) < start m n := by
    clear hi
    induction n with
    | zero => simp only [start,Nat.add_zero]; omega
    | succ n ih => rw [double]; omega
  unfold write shift
  split <;> omega

-- The shutter can be open throughout the search, including before the first field.
def sample (T q : Nat) : Prop :=
  2*T ≤ q ∧ 4*q ≤ 9*T ∧ q%12 = (if T%12 = 4 then 4 else 5)

-- Prior words end before 9T/8. Writes from the new frame may overlap the read.
def possible (T w : Nat) : Prop :=
  w%3 = 0 ∧ (8*w ≤ 9*T ∨ w%12 = (if T%12 = 4 then 9 else 0))

theorem admissible (W A : Stream) (writes : ∀ w, W w = true → w%3 = 0)
    (reads : ∀ q, A q = true → q%12 = 4 ∨ q%12 = 5) : Allowed W A := by
  constructor
  · cases h : A 0
    · rfl
    · have := reads 0 h; omega
  · intro q h
    have eq := writes q h
    refine ⟨?_, fun w _ hw => (writes w hw).trans eq.symm⟩
    cases e : A q
    · rfl
    · have := reads q e; omega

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
      have gap : (q-w)%12=7 ∨ (q-w)%12=5 := by
        split at r <;> split at fresh <;> omega
      have := phase hit (by omega)
      omega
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

#print axioms schedule
#print axioms room_for_word
#print axioms admissible
#print axioms read
end CA.OneLine

namespace CA.OneLine
open CA CA.Echo CA.Echo.Port CA.Diagonal.Pair CA.Diagonal.Pair.Echo

def Scheduled (m b : Nat) (W : Stream) : Prop :=
  ∀ w, W w = true → ∃ n i j, i < b+2*n ∧ j<4 ∧
    w = write (start m n) n (4*i+j)

variable {m b : Nat} (big : 64*(120 + 48*(b+10)) ≤ 2^m)
include big

theorem ample (n : Nat) : 4 ≤ start m n := by
  have h := Nat.pow_le_pow_right (show 0<2 by decide) (show m ≤ m+n by omega)
  unfold start
  omega

theorem pastOK {W : Stream} (sw : Scheduled m b W) {q n : Nat}
    (s : sample (start m n) q) : ∀ w < q, W w = true → possible (start m n) w := by
  intro w lt hw
  obtain ⟨k,i,j,hi,hj,rfl⟩ := sw _ hw
  have pos := ample big k
  have f := room_for_word big k i j hi hj
  refine ⟨(schedule (n:=k) ⟨m+k,rfl⟩ pos).1, ?_⟩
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
  have ph := phase (T := start m n) ⟨m+n,rfl⟩ (ample big n)
  unfold write shift
  rw [double]
  split <;> split <;> omega

/-- The output of the paper's isolated physical port for every selected
    slot, even while a new word is being written into that same port. -/
theorem port_read (r : Nat) (hr : r ∈ [453,461]) {W A : Stream}
    (sw : Scheduled m b W) (sa : ∀ q, A q = true → q%12 = 4 ∨ q%12 = 5)
    {q n : Nat} (s : sample (start m n) q) (on : A q = true) :
    result r 176 0 W A q = !(W (q - start m n)) := by
  have allow : Allowed W A := by
    apply admissible W A _ sa
    intro w hw
    obtain ⟨k,i,j,_,_,rfl⟩ := sw w hw
    exact (schedule ⟨m+k,rfl⟩ (ample big k)).1
  have pos := ample big n
  have := s.1
  rw [sampled r hr 176 (by decide) (by decide) W A allow 0 (by decide)
        (by decide) (by decide) q (by omega), reply, on, Bool.true_and,
        read ⟨m+n,rfl⟩ pos s (pastOK big sw s)]
  rfl

#print axioms port_read
end CA.OneLine
