import ZoneTheorem
import LoaderU15

/-! # The zone device on the port

The pins of the device of `ZoneControl` when it receives the replies of the
port to the prescribed stream, bounded halting at the level of slots, the
statement for arbitrary source machines, and the first zones for which the
device starts with all registers empty. -/
namespace CA.Echo.Zone
open CA.Echo.Port Stream15
open Rule54Lean SourceMachine

section
variable (x : Frame) (a0 : Nat) (h8 : 8 ≤ a0) (fit : 8192*(x.row.length+2) ≤ dly (J0 a0))

omit h8 fit in
theorem query_pin (q : Nat) : (S x a0 q).query = qry q := by
  unfold Dev.query qry
  rw [S_ph]
  exact decide_eq_decide.mpr (by omega)

include h8 fit

/-- Halting within `m` moves is an alarm up to the slot where frame `m` is
taken up; that slot is below `2^(J0+1) + 2^27 m^2`. -/
theorem within (pos : 0 < x.row.length) (m : Nat) :
    (∃ k, k ≤ m ∧ Tag.StopsIn advance k x) ↔
      ∃ q, q ≤ hsn a0 m ∧ aout (s0 x a0) (E0 a0-1) (rd x a0) q = true := by
  have zc := (zone_controller x pos a0 h8 fit).2.2.2.1
  constructor
  · rintro ⟨k,le,st⟩
    exact ⟨hsn a0 k,hsn_mono a0 h8 le,(zc _).mpr ⟨k,st,rfl⟩⟩
  · rintro ⟨q,le,on⟩
    obtain ⟨k,st,e⟩ := (zc q).mp on
    refine ⟨k,?_,st⟩
    apply Classical.byContradiction
    intro c
    have := hsn_mono a0 h8 (show m+1 ≤ k by omega)
    have := hsn_lt a0 h8 m
    omega

/-- The device on the port. With the start, its write pin gives the
prescribed stream; it queries every slot not divisible by three; it raises
the alarm in the slot where the halting frame is taken up. The write of a
slot is a register decided in the slot before. -/
theorem device_on_port (pos : 0 < x.row.length) (q : Nat) :
    ((LW x a0 q ∨ (S x a0 q).wr = true) ↔ wr x a0 q = true) ∧
    (S x a0 q).query = qry q ∧
    ((S x a0 q).alarm (decide (q = E0 a0-1)) (rd x a0 q) = true ↔
      ∃ m, Tag.StopsIn advance m x ∧ q = hsn a0 m) := by
  obtain ⟨_,fb,_,al,_⟩ := zone_controller x pos a0 h8 fit
  exact ⟨fb q,query_pin x a0 q,al q⟩

#print axioms within
#print axioms device_on_port
end

/-- Halting of any binary machine on a finite tape, at one diagonal, with
the zone device and a first zone chosen from the input: the alarm is raised
if and only if the machine halts. -/
theorem zone_universal {N : Nat} (M : Tag.Machine (Fin N)) (z : Fin N × Tape) :
    ∃ a0, 8 ≤ a0 ∧ 8192*((Stream15.input M z).row.length+2) ≤ dly (J0 a0) ∧
      ((∃ k, Tag.StopsIn (U15Universal.sourceStep M) k z) ↔
        ∃ q, aout (s0 (Stream15.input M z) a0) (E0 a0-1) (rd (Stream15.input M z) a0) q = true) := by
  obtain ⟨a0,h8,fit,_⟩ := choose_a0 (Stream15.input M z).row.length
  refine ⟨a0,h8,fit,?_⟩
  rw [Stream15.universal]
  exact detects _ a0 h8 fit (CA.Loader.width_pos M z)

/-! ### First zones with empty registers -/

/-- When `a0` is divisible by three and the input frame has state zero and
scanned bit zero, every register of the device is empty at the start. -/
theorem s0_empty (x : Frame) (a0 : Nat) (h3 : a0 % 3 = 0) (st : x.state = 0)
    (sc : x.bit = false) : s0 x a0 = {} := by
  unfold s0
  rw [st,sc]
  have eg : (⟨(J0 a0+2) % 3,Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 :=
    Fin.ext (by show (J0 a0+2) % 3 = 0; unfold J0; omega)
  have ej : (⟨(J0 a0+3) % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 :=
    Fin.ext (by show (J0 a0+3) % 4 = 0; unfold J0; omega)
  rw [eg,ej]

/-- A first zone with `a0` divisible by three exists whose clock period is
quadratic in the length of the input word. -/
theorem choose_a0_3 (len : Nat) : ∃ a0, 9 ≤ a0 ∧ a0 % 3 = 0 ∧ 8192*(len+2) ≤ dly (J0 a0) ∧
    2^(J0 a0) ≤ 2^37+2^21*((len+2)*(len+2)) := by
  have least : ∀ d a, a = 9+3*d → 8192*(len+2) ≤ 2^(2*a+9) →
      ∃ a0, 9 ≤ a0 ∧ a0 % 3 = 0 ∧ 8192*(len+2) ≤ 2^(2*a0+9) ∧
        (a0 = 9 ∨ ¬(8192*(len+2) ≤ 2^(2*(a0-3)+9))) := by
    intro d
    induction d with
    | zero => intro a e f; exact ⟨a,by omega,by omega,f,.inl (by omega)⟩
    | succ d ih =>
      intro a e f
      by_cases g : 8192*(len+2) ≤ 2^(2*(a-3)+9)
      · exact ih (a-3) (by omega) g
      · exact ⟨a,by omega,by omega,f,.inr g⟩
  have top : 8192*(len+2) ≤ 2^(2*(9+3*len)+9) := by
    have := lt_two_pow (6*len+14)
    rw [show 2*(9+3*len)+9 = 13+(6*len+14) by omega,Nat.pow_add]
    omega
  obtain ⟨a0,l,h3,f,alt⟩ := least len (9+3*len) rfl top
  refine ⟨a0,l,h3,by rw [dly_J0]; exact f,?_⟩
  rcases alt with e | small
  · subst e
    have : 0 ≤ 2^21*((len+2)*(len+2)) := Nat.zero_le _
    show 2^37 ≤ _
    omega
  · have e7 : 2^(2*(a0-3)+9) = 8*2^(2*a0) := by
      rw [show 2*(a0-3)+9 = 2*a0+3 by omega,Nat.pow_add]; omega
    have e4 : 2^(J0 a0) = 2*(2^(2*a0)*2^(2*a0)) := by
      unfold J0
      rw [show 4*a0+1 = 2*a0+2*a0+1 by omega,Nat.pow_succ,Nat.pow_add]; omega
    have lt : 2^(2*a0) ≤ 1024*(len+2) := by omega
    have sq := Nat.mul_le_mul lt lt
    have e64 : 1024*(len+2)*(1024*(len+2)) = 1048576*((len+2)*(len+2)) := by
      rw [Nat.mul_assoc,Nat.mul_left_comm (len+2) 1024,←Nat.mul_assoc]
    omega

#print axioms zone_universal
#print axioms s0_empty
#print axioms choose_a0_3
end CA.Echo.Zone
