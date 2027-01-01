import ZoneTiming

/-! # A schedule of quadratic length with its own timing

Slots repeat with period 384. Every write is in a slot divisible by three.
After clock echo `2^J` the controller is active in a zone of `[2^J, 2^(J+1))`.
Inside the zone every generation of the tape word is read at one delay
`dly J` and rewritten `lag` slots later. This file fixes the numbers of
one zone and proves that the next zone inherits them. -/
namespace CA.Echo.Zone
open CA.Echo.Reuse

def lag : Nat := 1600

/-- Exponent of the delay used in zone `J`. It is odd and grows by two
every fourth zone. -/
def dexp (J : Nat) : Nat := 2*((J-1)/4)+9
def dly (J : Nat) : Nat := 2^dexp J
/-- Ratio of the clock interval to the delay. -/
def rr (J : Nat) : Nat := 2^(J-dexp J)

/-- Residue of `2^(J-1)` modulo 384. -/
def ech (J : Nat) : Nat := if J % 2 = 1 then 256 else 128
def kap (J : Nat) : Nat := if J % 2 = 1 then 259 else 131
def yy (J : Nat) : Nat := 1667+3*(J%3)+(if J % 2 = 1 then 0 else 128)
def xlag (J : Nat) : Nat := yy J+(if J % 4 = 1 then 4800 else 0)

theorem dly_pos (J : Nat) : 0 < dly J := Nat.two_pow_pos _
theorem rr_pos (J : Nat) : 0 < rr J := Nat.two_pow_pos _

theorem pow_split (J : Nat) (h : 33 ≤ J) : 2^J = dly J * rr J := by
  unfold dly rr
  rw [←Nat.pow_add]
  congr 1
  unfold dexp; omega

theorem rr_big (J : Nat) (h : 33 ≤ J) : 256 ≤ rr J := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 8 ≤ J-dexp J by unfold dexp; omega)
  exact this

theorem dly_big (J : Nat) (h : 33 ≤ J) : 2^25 ≤ dly J :=
  Nat.pow_le_pow_right (by decide) (by unfold dexp; omega)

/-- The delay and the ratio determine each other up to the position in
the cycle of four zones. -/
theorem dly_rr (J : Nat) (h : 33 ≤ J) : dly J * 2^((J-1)%4) = 131072 * rr J := by
  unfold dly rr
  rw [←Nat.pow_add,show (131072 : Nat) = 2^17 by decide,←Nat.pow_add]
  congr 1
  unfold dexp; omega

theorem dly_next (J : Nat) (h : 33 ≤ J) :
    dly (J+1) = if (J+1) % 4 = 1 then 4*dly J else dly J := by
  unfold dly
  split
  · rename_i q
    rw [show dexp (J+1) = dexp J+2 by unfold dexp; omega,Nat.pow_add]
    omega
  · rename_i q
    rw [show dexp (J+1) = dexp J by unfold dexp; omega]

theorem rr_next (J : Nat) (h : 33 ≤ J) :
    if (J+1) % 4 = 1 then 2*rr (J+1) = rr J else rr (J+1) = 2*rr J := by
  unfold rr
  split
  · rename_i q
    rw [show J-dexp J = (J+1-dexp (J+1))+1 by unfold dexp; omega,Nat.pow_succ]
    omega
  · rename_i q
    rw [show J+1-dexp (J+1) = (J-dexp J)+1 by unfold dexp; omega,Nat.pow_succ]
    omega

theorem pow_odd_mod (k : Nat) : 2^(2*k+7) % 384 = 128 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+7 = (2*k+7)+2 by omega,Nat.pow_add]
    omega

theorem pow_even_mod (k : Nat) : 2^(2*k+8) % 384 = 256 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+8 = (2*k+8)+2 by omega,Nat.pow_add]
    omega

theorem dly_mod (J : Nat) : dly J % 384 = 128 := by
  unfold dly dexp
  rw [show 2*((J-1)/4)+9 = 2*((J-1)/4+1)+7 by omega]
  exact pow_odd_mod _

theorem pow_mod (J : Nat) (h : 7 ≤ J) : 2^J % 384 = ech (J+1) := by
  unfold ech
  rcases Nat.mod_two_eq_zero_or_one J with e | e
  · rw [if_pos (by omega),show J = 2*((J-8)/2)+8 by omega]
    exact pow_even_mod _
  · rw [if_neg (by omega),show J = 2*((J-7)/2)+7 by omega]
    exact pow_odd_mod _

theorem dly_int (J : Nat) : ((dly J : Nat) : Int) = (2:Int)^dexp J := by
  unfold dly
  exact Int.natCast_pow 2 _

/-- One zone: its clock exponent, the slots of the two park echoes and the
index of the frame that was parked for it. -/
structure Z where
  J : Nat
  t1 : Nat
  t2 : Nat
  N : Nat

def per (z : Z) : Nat := dly z.J+lag
/-- Marker of generation `k`. -/
def mk (z : Z) (k : Nat) : Nat := z.t2+yy z.J+k*per z
/-- Slot at which generation `k` is heard again at the delay of the zone. -/
def her (z : Z) (k : Nat) : Nat := mk z k+dly z.J
/-- The pulse written after the clock echo, and its echo that ends the zone. -/
def tim (J : Nat) : Nat := 2^J+kap J
def stp (J : Nat) : Nat := tim J+2^(J-1)
/-- The first generation whose echo comes after the stop. -/
def k0 (z : Z) : Nat := (stp z.J-her z 0)/per z+1
def p1 (z : Z) : Nat := if (z.J+1) % 4 = 1 then k0 z+1+(k0 z+1)%2 else k0 z+1+(k0 z)%2
def p2 (z : Z) : Nat := p1 z+(if (z.J+1) % 4 = 1 then 4 else 1)
/-- Park pulse of generation `k`. -/
def pul (z : Z) (k : Nat) : Nat := mk z k-3-3*(z.J%3)
def next (z : Z) : Z := ⟨z.J+1,pul z (p1 z)+2^z.J,pul z (p2 z)+2^z.J,z.N+p2 z+1⟩

structure Good (z : Z) : Prop where
  big : 33 ≤ z.J
  sp : z.t1+xlag z.J+dly z.J+lag = z.t2+yy z.J
  res : z.t2 % 384 = 6+ech z.J
  lo : 5*2^z.J < 4*z.t1
  hi : 4*z.t2 ≤ 5*2^z.J+28*dly z.J
  nb : z.N*2^22 ≤ 9*(4*dly z.J+131072*rr z.J)

theorem mk_succ (z : Z) (k : Nat) : mk z (k+1) = mk z k+per z := by
  unfold mk; rw [Nat.succ_mul]; omega

theorem mk_add (z : Z) (j d : Nat) : mk z (j+d) = mk z j+d*per z := by
  unfold mk; rw [Nat.add_mul]; omega

theorem mk_mono (z : Z) {j k : Nat} (h : j ≤ k) : mk z j ≤ mk z k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [mk_add]; omega

theorem mk_lt (z : Z) {j k : Nat} (h : j < k) : mk z j+per z ≤ mk z k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [mk_add,mk_succ]; omega

theorem per_mod (z : Z) : per z % 384 = 192 := by
  have := dly_mod z.J
  unfold per lag; omega

theorem mul_per_mod (z : Z) (k : Nat) : (k*per z) % 384 = if k % 2 = 0 then 0 else 192 := by
  have p := per_mod z
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul]
    split at ih <;> split <;> omega

theorem her_add (z : Z) (j d : Nat) : her z (j+d) = her z j+d*per z := by
  unfold her; rw [mk_add]; omega

theorem pow_half (J : Nat) (h : 1 ≤ J) : 2^J = 2*2^(J-1) := by
  rw [show J = (J-1)+1 by omega,Nat.pow_succ]
  simp only [Nat.add_sub_cancel]; omega

theorem yy_range (J : Nat) : 1667 ≤ yy J ∧ yy J ≤ 1801 := by
  unfold yy; split <;> omega

theorem kap_range (J : Nat) : 131 ≤ kap J ∧ kap J ≤ 259 := by
  unfold kap; split <;> omega

/-- `(x/P)*P ≤ x < (x/P)*P+P`. -/
theorem div_bracket (x P : Nat) (h : 0 < P) : (x/P)*P ≤ x ∧ x < (x/P)*P+P := by
  have a := Nat.div_add_mod x P
  have b := Nat.mod_lt x h
  rw [Nat.mul_comm] at a
  omega

theorem p_range (z : Z) : k0 z+1 ≤ p1 z ∧ p1 z ≤ k0 z+2 ∧ p2 z ≤ k0 z+6 ∧ p2 z % 2 = 0 ∧
    p1 z < p2 z := by
  unfold p2 p1
  split <;> omega

section
variable {z : Z} (g : Good z)
include g

theorem wide : 256*dly z.J ≤ 2^z.J := by
  rw [pow_split _ g.big,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (rr_big _ g.big)

theorem m0_lo : 5*2^z.J < 4*mk z 0 := by
  have := g.lo; have := g.sp; have := yy_range z.J
  unfold mk xlag lag at *
  split at * <;> omega

theorem m0_hi : 4*mk z 0 ≤ 5*2^z.J+28*dly z.J+7204 := by
  have := g.hi; have := yy_range z.J
  unfold mk; omega

theorem her0_stp : her z 0 < stp z.J := by
  have := m0_hi g; have := wide g; have := kap_range z.J
  have h := pow_half z.J (by have := g.big; omega)
  have := dly_big _ g.big
  unfold her stp tim; omega

theorem k0_spec : 1 ≤ k0 z ∧ her z (k0 z-1) ≤ stp z.J ∧ stp z.J < her z (k0 z) := by
  have lt := her0_stp g
  have pos : 0 < per z := by unfold per; have := dly_pos z.J; omega
  obtain ⟨a,b⟩ := div_bracket (stp z.J-her z 0) (per z) pos
  have e1 : her z (k0 z-1) = her z 0+((stp z.J-her z 0)/per z)*per z := by
    have : k0 z-1 = 0+(stp z.J-her z 0)/per z := by unfold k0; rw [Nat.add_sub_cancel,Nat.zero_add]
    rw [this,her_add]
  have e2 : her z (k0 z) = her z 0+((stp z.J-her z 0)/per z*per z+per z) := by
    have : k0 z = 0+((stp z.J-her z 0)/per z+1) := by unfold k0; rw [Nat.zero_add]
    rw [this,her_add,Nat.succ_mul]
  refine ⟨Nat.le_add_left 1 _,?_,?_⟩
  · rw [e1]; omega
  · rw [e2]; omega

theorem k0_dly : 4*(k0 z*dly z.J) ≤ 2^z.J+1036 := by
  have pos : 0 < per z := by unfold per; have := dly_pos z.J; omega
  obtain ⟨a,_⟩ := div_bracket (stp z.J-her z 0) (per z) pos
  have le : (stp z.J-her z 0)/per z*dly z.J ≤ (stp z.J-her z 0)/per z*per z :=
    Nat.mul_le_mul_left _ (by unfold per; omega)
  have e : k0 z*dly z.J = (stp z.J-her z 0)/per z*dly z.J+dly z.J := by
    unfold k0; rw [Nat.succ_mul]
  have lo := m0_lo g
  have kr := kap_range z.J
  have h := pow_half z.J (by have := g.big; omega)
  have w := wide g
  have x : 4*(stp z.J-her z 0)+4*dly z.J ≤ 2^z.J+1036 := by
    have e0 : her z 0 = mk z 0+dly z.J := rfl
    have e1 : stp z.J = 2^z.J+kap z.J+2^(z.J-1) := rfl
    omega
  rw [e]
  generalize (stp z.J-her z 0)/per z*dly z.J = A at *
  generalize (stp z.J-her z 0)/per z*per z = B at *
  omega

theorem gens : 32*(p2 z+1) ≤ 9*rr z.J := by
  have r := p_range z
  have a := k0_dly g
  have w := wide g
  have le : (p2 z+1)*dly z.J ≤ k0 z*dly z.J+7*dly z.J := by
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have big := dly_big _ g.big
  have s := pow_split _ g.big
  have h : dly z.J*(32*(p2 z+1)) ≤ dly z.J*(9*rr z.J) := by
    rw [show dly z.J*(32*(p2 z+1)) = 32*((p2 z+1)*dly z.J) by
      rw [Nat.mul_left_comm,Nat.mul_comm (dly z.J)],
      show dly z.J*(9*rr z.J) = 9*(dly z.J*rr z.J) by rw [Nat.mul_left_comm]]
    omega
  exact Nat.le_of_mul_le_mul_left h (dly_pos _)

theorem mk_big (k : Nat) : 2^25 ≤ mk z k := by
  have := m0_lo g; have := mk_mono z (Nat.zero_le k)
  have := wide g; have := dly_big _ g.big
  omega

/-- The marker of the first generation lies in the marker class of the zone. -/
theorem marker_mod : (z.t2+yy z.J) % 384 = 9+3*(z.J%3) := by
  have res := g.res
  by_cases q : z.J % 2 = 1
  · have r1 : ech z.J = 256 := by unfold ech; rw [if_pos q]
    have y1 : yy z.J = 1667+3*(z.J%3)+0 := by unfold yy; rw [if_pos q]
    rw [y1]; rw [r1] at res; omega
  · have r1 : ech z.J = 128 := by unfold ech; rw [if_neg q]
    have y1 : yy z.J = 1667+3*(z.J%3)+128 := by unfold yy; rw [if_neg q]
    rw [y1]; rw [r1] at res; omega

theorem good_next : Good (next z) := by
  have hJ := g.big
  have r := p_range z
  have ks := k0_spec g
  have big := dly_big _ g.big
  have w := wide g
  have half := pow_half z.J (by have := g.big; omega)
  have kr := kap_range z.J
  have dn := dly_next _ g.big
  have m1 := mk_big g (p1 z)
  have m2 := mk_big g (p2 z)
  refine ⟨by unfold next; have := g.big; simp only; omega,?_,?_,?_,?_,?_⟩
  · -- the spacing of the two park pulses fixes the next delay
    change pul z (p1 z)+2^z.J+xlag (z.J+1)+dly (z.J+1)+lag = pul z (p2 z)+2^z.J+yy (z.J+1)
    have ep1 : pul z (p1 z) = mk z (p1 z)-3-3*(z.J%3) := rfl
    have ep2 : pul z (p2 z) = mk z (p2 z)-3-3*(z.J%3) := rfl
    have e2 : per z = dly z.J+1600 := rfl
    by_cases q : (z.J+1) % 4 = 1
    · have hp : p2 z = p1 z+4 := by unfold p2; rw [if_pos q]
      have e : mk z (p2 z) = mk z (p1 z)+4*per z := by rw [hp,mk_add]
      have hx : xlag (z.J+1) = yy (z.J+1)+4800 := by unfold xlag; rw [if_pos q]
      rw [dn,if_pos q,hx]
      unfold lag; omega
    · have hp : p2 z = p1 z+1 := by unfold p2; rw [if_neg q]
      have e : mk z (p2 z) = mk z (p1 z)+1*per z := by rw [hp,mk_add]
      have hx : xlag (z.J+1) = yy (z.J+1) := by unfold xlag; rw [if_neg q,Nat.add_zero]
      rw [dn,if_neg q,hx]
      unfold lag; omega
  · -- residue of the second park echo
    change (pul z (p2 z)+2^z.J) % 384 = 6+ech (z.J+1)
    have pm := pow_mod z.J (by have := g.big; omega)
    have mm := mul_per_mod z (p2 z)
    rw [if_pos r.2.2.2.1] at mm
    have er : ech (z.J+1) = 128 ∨ ech (z.J+1) = 256 := by unfold ech; split <;> simp
    have ym := marker_mod g
    have e : mk z (p2 z) = z.t2+yy z.J+p2 z*per z := rfl
    have ep : pul z (p2 z) = mk z (p2 z)-3-3*(z.J%3) := rfl
    omega
  · change 5*2^(z.J+1) < 4*(pul z (p1 z)+2^z.J)
    have a := mk_lt z (show k0 z < p1 z by omega)
    have e0 : her z (k0 z) = mk z (k0 z)+dly z.J := rfl
    have e1 : stp z.J = 2^z.J+kap z.J+2^(z.J-1) := rfl
    have e2 : per z = dly z.J+1600 := rfl
    have ep : pul z (p1 z) = mk z (p1 z)-3-3*(z.J%3) := rfl
    rw [Nat.pow_succ]
    omega
  · change 4*(pul z (p2 z)+2^z.J) ≤ 5*2^(z.J+1)+28*dly (z.J+1)
    have a := mk_mono z (show p2 z ≤ k0 z+6 by omega)
    have b : mk z (k0 z+6) = mk z (k0 z-1)+7*per z := by
      have : k0 z+6 = (k0 z-1)+7 := by omega
      rw [this,mk_add]
    have dd : dly z.J ≤ dly (z.J+1) := by rw [dn]; split <;> omega
    have e0 : her z (k0 z-1) = mk z (k0 z-1)+dly z.J := rfl
    have e1 : stp z.J = 2^z.J+kap z.J+2^(z.J-1) := rfl
    have e2 : per z = dly z.J+1600 := rfl
    have ep : pul z (p2 z) = mk z (p2 z)-3-3*(z.J%3) := rfl
    rw [Nat.pow_succ]
    omega
  · change (z.N+p2 z+1)*2^22 ≤ 9*(4*dly (z.J+1)+131072*rr (z.J+1))
    have gn := gens g
    have nb := g.nb
    have dr := dly_rr _ g.big
    have rn := rr_next _ g.big
    rw [dn]
    rw [show (z.N+p2 z+1)*2^22 = z.N*2^22+(p2 z+1)*2^22 by rw [←Nat.add_mul]; rfl]
    split at rn
    · rename_i q
      rw [if_pos q]
      have dr' : dly z.J*8 = 131072*rr z.J := by
        rw [show (z.J-1) % 4 = 3 by omega] at dr
        exact dr
      omega
    · rename_i q
      rw [if_neg q]
      omega

end

/-! ### Where a zone writes -/

/-- Inside the zone of `J`. -/
def InZone (J h : Nat) : Prop := 5*2^J < 4*h ∧ 16*h < 25*2^J

theorem tim_mod (J : Nat) (h : 7 ≤ J) : tim J % 384 = 3 := by
  have pm := pow_mod J h
  unfold tim
  unfold ech at pm; unfold kap
  split at pm <;> split <;> omega

theorem stp_mod (J : Nat) (h : 8 ≤ J) : stp J % 384 = 3+ech J := by
  have a := tim_mod J (by omega)
  have b := pow_mod (J-1) (by omega)
  rw [show J-1+1 = J by omega] at b
  have er : ech J = 128 ∨ ech J = 256 := by unfold ech; split <;> simp
  unfold stp; omega

section
variable {z : Z} (g : Good z)
include g

theorem mk_mod (k : Nat) :
    mk z k % 384 = if k % 2 = 0 then 9+3*(z.J%3) else 201+3*(z.J%3) := by
  have a := marker_mod g
  have b := mul_per_mod z k
  have e : mk z k = z.t2+yy z.J+k*per z := rfl
  split at b <;> rename_i q
  · rw [if_pos q]; omega
  · rw [if_neg q]; omega

theorem dummy_eq : z.t1+xlag z.J+per z = mk z 0 := by
  have := g.sp
  unfold per mk; omega

theorem dummy_mod : (z.t1+xlag z.J) % 384 = 201+3*(z.J%3) := by
  have a := dummy_eq g
  have b := mk_mod g 0
  have c := per_mod z
  rw [if_pos (by rfl)] at b
  omega

/-- Markers up to one beyond the last, with room for a word and its echo. -/
theorem span (k e : Nat) (hk : k ≤ p2 z+1) (he : e ≤ 2*dly z.J) :
    5*2^z.J < 4*mk z k ∧ 16*(mk z k+e) < 25*2^z.J := by
  have r := p_range z
  have ks := k0_spec g
  have lo := m0_lo g
  have w := wide g
  have big := dly_big _ g.big
  have half := pow_half z.J (by have := g.big; omega)
  have kr := kap_range z.J
  have a := mk_mono z (Nat.zero_le k)
  have b := mk_mono z (show k ≤ k0 z+7 by omega)
  have c : mk z (k0 z+7) = mk z (k0 z-1)+8*per z := by
    have : k0 z+7 = (k0 z-1)+8 := by omega
    rw [this,mk_add]
  have e0 : her z (k0 z-1) = mk z (k0 z-1)+dly z.J := rfl
  have e1 : stp z.J = 2^z.J+kap z.J+2^(z.J-1) := rfl
  have e2 : per z = dly z.J+1600 := rfl
  omega

theorem rr_le : 131072*rr z.J ≤ 8*dly z.J := by
  have dr := dly_rr _ g.big
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show (z.J-1)%4 ≤ 3 by omega)
  have := Nat.mul_le_mul_left (dly z.J) le
  omega

/-- Every word written in the zone has extent at most a quarter of the delay. -/
theorem fits (len : Nat) (hl : 8192*(len+2) ≤ dly z.J) :
    4608*(len+2*(z.N+p2 z+1)+2) ≤ dly z.J := by
  have gn := gens g
  have nb := g.nb
  have rl := rr_le g
  omega

theorem mk_zone (k e : Nat) (hk : k ≤ p2 z+1) (he : e ≤ 2*dly z.J) : InZone z.J (mk z k+e) := by
  have := span g k e hk he
  unfold InZone; omega

theorem dummy_zone : InZone z.J (z.t1+xlag z.J) := by
  have a := dummy_eq g
  have b := span g 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have lo := g.lo
  unfold InZone; omega

theorem pul_zone (k : Nat) (h1 : 1 ≤ k) (hk : k ≤ p2 z+1) : InZone z.J (pul z k) := by
  have b := span g k 0 hk (Nat.zero_le _)
  have c := span g 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have d := mk_lt z (show 0 < k by omega)
  have big := dly_big _ g.big
  have e2 : per z = dly z.J+1600 := rfl
  have ep : pul z k = mk z k-3-3*(z.J%3) := rfl
  unfold InZone; omega

end

#print axioms dly_rr
#print axioms good_next
#print axioms mk_zone
end CA.Echo.Zone
