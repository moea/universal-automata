import ZoneDevice
import Host

/-! The first zone for a given input, the slot of the alarm, and the bound
    on that slot for the compiled input of a binary machine. -/
namespace CA.ZoneLine
open Rule54Lean Tag SourceMachine U15Universal
open CA.Echo.Zone
set_option maxHeartbeats 1800000

/-- A first zone for a word of the given length. It is divisible by three,
so the registers of the device start empty, and its delay is at least 8192
times the length plus two. -/
def firstZone (len : Nat) : Nat := 3*max 3 (((len+2).log2+10)/6)

theorem first_zone (len : Nat) :
    9 ≤ firstZone len ∧ firstZone len % 3 = 0 ∧ 8192*(len+2) ≤ dly (J0 (firstZone len)) ∧
    2^(J0 (firstZone len)) ≤ 2^37+2^21*((len+2)*(len+2)) := by
  have lo : 2^(len+2).log2 ≤ len+2 := Nat.log2_self_le (by omega)
  have hi : len+2 < 2^((len+2).log2+1) := Nat.lt_log2_self
  unfold firstZone
  generalize (len+2).log2 = L at lo hi ⊢
  have hk : max 3 ((L+10)/6) = 3 ∨ 6*max 3 ((L+10)/6) ≤ L+10 := by omega
  have lk : 3 ≤ max 3 ((L+10)/6) ∧ L+5 ≤ 6*max 3 ((L+10)/6) := ⟨by omega,by omega⟩
  generalize max 3 ((L+10)/6) = k at hk lk
  have up : 2^(L+14) ≤ 2^(2*(3*k)+9) := Nat.pow_le_pow_right (by decide) (by omega)
  have sp : 2^(L+14) = 2^(L+1)*8192 := by rw [show L+14 = (L+1)+13 by omega,Nat.pow_add]
  refine ⟨by omega,by omega,by rw [dly_J0]; omega,?_⟩
  have ej : J0 (3*k) = 12*k+1 := by unfold J0; omega
  rw [ej]
  rcases hk with e | kl
  · subst e
    have : 0 ≤ 2^21*((len+2)*(len+2)) := Nat.zero_le _
    show 2^37 ≤ _
    omega
  · have b := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 12*k+1 ≤ (L+L)+21 by omega)
    have sq := Nat.mul_le_mul lo lo
    rw [Nat.pow_add 2 (L+L) 21,Nat.pow_add 2 L L] at b
    have : 0 ≤ 2^37 := Nat.zero_le _
    omega

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

/-- The first zone for the compiled input. -/
def zone : Nat := firstZone (Stream15.input M z).row.length

theorem zone_ok : 8 ≤ zone M z ∧ zone M z % 3 = 0 ∧
    8192*((Stream15.input M z).row.length+2) ≤ dly (J0 (zone M z)) := by
  obtain ⟨a,b,c,_⟩ := first_zone (Stream15.input M z).row.length
  exact ⟨Nat.le_trans (by decide) a,b,c⟩

/-- The alarm of the device for the compiled input. -/
noncomputable def signal (q : Nat) : Bool :=
  aout (s0 (Stream15.input M z) (zone M z)) (E0 (zone M z)-1) (rd (Stream15.input M z) (zone M z)) q

/-- The alarm is raised in one slot at most, the slot in which the frame
without a move is taken up. -/
theorem alarm_slot (q : Nat) : signal M z q = true ↔
    ∃ n, StopsIn (tmStep u15) n (compile M 0 z) ∧ q = hsn (zone M z) n := by
  obtain ⟨h8,_,fit⟩ := zone_ok M z
  refine ((zone_controller _ (CA.Loader.width_pos M z) _ h8 fit).2.2.2.1 q).trans ?_
  exact exists_congr fun n =>
    and_congr (Stream15.exact_time n _ _ (Stream15.enough (compile M 0 z))) Iff.rfl

theorem alarm_iff : (∃ n, StopsIn (sourceStep M) n z) ↔ ∃ q, signal M z q = true := by
  obtain ⟨h8,_,fit⟩ := zone_ok M z
  exact (Stream15.universal M z).trans (detects _ _ h8 fit (CA.Loader.width_pos M z))

/-- After `n` moves of U15 on a word of length `len` the alarm comes before
slot `2^38 + 2^22 (len+2)^2 + 2^27 n^2`. -/
theorem slot_bound (n : Nat) : hsn (zone M z) n <
    2^38+2^22*(((Stream15.input M z).row.length+2)*((Stream15.input M z).row.length+2))+2^27*(n*n) := by
  obtain ⟨_,_,_,size⟩ := first_zone (Stream15.input M z).row.length
  have h := halt_bound (zone M z) (zone_ok M z).1 n
  change 2^(J0 (zone M z)) ≤ _ at size
  rw [Nat.pow_succ] at h
  omega

#print axioms first_zone
#print axioms alarm_slot
#print axioms alarm_iff
#print axioms slot_bound
end CA.ZoneLine
