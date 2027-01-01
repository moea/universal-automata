import ZoneEcho

/-! # Heralds

A generation starts when the echo at twice the delay of the previous marker
is followed, one lag later, by the echo at the delay of the current marker.
This file proves that inside a zone this coincidence happens at the heralds
and nowhere else. -/
namespace CA.Echo.Zone
open CA.Echo.Port CA.Echo.Reuse CA.Diagonal.Pair CA.Diagonal.Pair.Echo Stream15

/-! ### Arithmetic -/

theorem no_offset_pow (e X : Nat) (μ r : Int) (hμ : 1 ≤ μ) (r0 : 0 < r) (small : r < 2^e)
    (h : (2:Int)^X = μ*2^e + r) : False := by
  have pe := two_pow_pos e
  have ge : 1*(2:Int)^e ≤ μ*2^e := Int.mul_le_mul_of_nonneg_right hμ (by omega)
  rcases Nat.lt_or_ge X e with lt | le
  · have := two_pow_le X (e-X)
    rw [show X+(e-X) = e by omega] at this
    omega
  · have sp := two_pow_split e X le
    have pd := two_pow_pos (X-e)
    have eq : (2:Int)^e*((2:Int)^(X-e)-μ) = r := by
      rw [Int.mul_sub,←sp,Int.mul_comm]; omega
    have up := pos_of_mul _ _ pe (by rw [eq]; exact r0)
    have : (2:Int)^e*1 ≤ (2:Int)^e*((2:Int)^(X-e)-μ) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- The two echoes of a herald identify the generation and the delay. -/
theorem pair_far (e a a' : Nat) (P κ κ' n : Int) (hP : P = 2^e+1600)
    (lo : -1 ≤ κ) (lo' : -1 ≤ κ') (hi : κ ≤ n) (hi' : κ' ≤ n) (small : 3200*(n+3) < 2^e)
    (h : κ*P+2^a = κ'*P+2^a'+1600) : κ = κ'+1 ∧ a = e ∧ a' = e+1 := by
  have sm : (κ-κ')*P = κ*P-κ'*P := Int.sub_mul ..
  have := herald e a' a 1600 (κ-κ') (by omega) lag_ok ⟨by omega,by omega⟩
    (by rw [←hP]; omega)
  omega

/-- The echo of a marker at delay 64 is never followed by a herald echo. -/
theorem pair_near (e a : Nat) (P κ κ' n : Int) (hP : P = 2^e+1600) (big : 11 ≤ e)
    (lo : -1 ≤ κ) (lo' : -1 ≤ κ') (hi : κ ≤ n) (hi' : κ' ≤ n) (small : 3200*(n+3) < 2^e)
    (h : κ*P+2^a = κ'*P+64+1600) : False := by
  have pe := two_pow_pos e
  have pa := two_pow_pos a
  have b11 := two_pow_le 11 (e-11)
  rw [show 11+(e-11) = e by omega] at b11
  have p11 : (2:Int)^11 = 2048 := by decide
  have sm : (κ-κ')*P = κ*P-κ'*P := Int.sub_mul ..
  rcases Int.lt_trichotomy (κ-κ') 0 with neg | zero | pos
  · have sm2 : (κ'-κ)*P = κ'*P-κ*P := Int.sub_mul ..
    have sm3 : (κ'-κ)*P = (κ'-κ)*2^e+(κ'-κ)*1600 := by rw [hP,Int.mul_add]
    exact no_offset_pow e a (κ'-κ) ((κ'-κ)*1600+1664) (by omega) (by omega) (by omega) (by omega)
  · have e0 : κ = κ' := by omega
    subst e0
    have p10 : (2:Int)^10 = 1024 := by decide
    rcases Nat.lt_or_ge a 11 with s | l
    · have := two_pow_le a (10-a)
      rw [show a+(10-a) = 10 by omega] at this
      omega
    · have := two_pow_le 11 (a-11)
      rw [show 11+(a-11) = a by omega] at this
      omega
  · have : 1*P ≤ (κ-κ')*P := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

/-- At a herald the echo at the delay comes from the current marker only. -/
theorem same_mark (e a : Nat) (P κ k n : Int) (hP : P = 2^e+1600)
    (lo : -1 ≤ κ) (lo' : -1 ≤ k) (hi' : k ≤ n) (small : 3200*(n+3) < 2^e)
    (h : κ*P+2^a = k*P+2^e) : κ = k ∧ a = e := by
  have pe := two_pow_pos e
  have pa := two_pow_pos a
  have sm : (κ-k)*P = κ*P-k*P := Int.sub_mul ..
  rcases Int.lt_trichotomy (κ-k) 0 with neg | zero | pos
  · exfalso
    have sm2 : (k-κ)*P = k*P-κ*P := Int.sub_mul ..
    have sm3 : (k-κ)*P = (k-κ)*2^e+(k-κ)*1600 := by rw [hP,Int.mul_add]
    exact no_offset_difference e a e (k-κ) ((k-κ)*1600) (by omega) (by omega) (by omega)
      (by omega)
  · have e0 : κ = k := by omega
    subst e0
    exact ⟨rfl,two_pow_inj _ _ (by omega)⟩
  · exfalso
    have : 1*P ≤ (κ-k)*P := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

/-- One lag before a herald the echo at twice the delay comes from the
previous marker only. -/
theorem prev_mark (e a' : Nat) (P κ' k n : Int) (hP : P = 2^e+1600)
    (lo : -1 ≤ κ') (hi' : k ≤ n) (small : 3200*(n+3) < 2^e)
    (par : (κ'-k) % 2 = 1) (h : κ'*P+2^a' = k*P+2^e-1600) : κ' = k-1 ∧ a' = e+1 := by
  have pe := two_pow_pos e
  have pa := two_pow_pos a'
  have sm : (κ'-(k-1))*P = κ'*P-k*P+P := by rw [Int.sub_mul,Int.sub_mul]; omega
  rcases Int.lt_trichotomy (κ'-(k-1)) 0 with neg | zero | pos
  · exfalso
    have sm2 : ((k-1)-κ')*P = k*P-P-κ'*P := by rw [Int.sub_mul,Int.sub_mul]; omega
    have sm3 : ((k-1)-κ')*P = ((k-1)-κ')*2^e+((k-1)-κ')*1600 := by rw [hP,Int.mul_add]
    have s1 : (2:Int)^(e+1) = 2*2^e := by rw [Int.pow_succ]; omega
    exact no_offset_difference e a' (e+1) ((k-1)-κ') (((k-1)-κ')*1600) (by omega) (by omega)
      (by omega) (by omega)
  · have e0 : κ' = k-1 := by omega
    refine ⟨e0,two_pow_inj _ _ ?_⟩
    have s1 : (2:Int)^(e+1) = 2*2^e := by rw [Int.pow_succ]; omega
    have s2 : κ'*P = k*P-P := by rw [e0,Int.sub_mul]; omega
    omega
  · exfalso
    have : 2*P ≤ (κ'-(k-1))*P := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

theorem prev_near (e : Nat) (P κ' k : Int) (hP : P = 2^e+1600) (big : 11 ≤ e)
    (h : κ'*P+64 = k*P+2^e-1600) : False := by
  have b11 := two_pow_le 11 (e-11)
  rw [show 11+(e-11) = e by omega] at b11
  have p11 : (2:Int)^11 = 2048 := by decide
  have sm : (κ'-k)*P = κ'*P-k*P := Int.sub_mul ..
  rcases Int.lt_trichotomy (κ'-k) 0 with neg | zero | pos
  · have : (κ'-k)*P ≤ (-1)*P := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · have e0 : κ' = k := by omega
    subst e0
    omega
  · have : 1*P ≤ (κ'-k)*P := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

/-! ### Sources in the marker classes -/

theorem mk_int (z : Z) (k : Nat) :
    ((mk z k : Nat) : Int) = (mk z 0 : Nat)+(k : Int)*(per z : Nat) := by
  unfold mk
  rw [Nat.zero_mul,Nat.add_zero]
  simp only [Int.natCast_add,Int.natCast_mul]

theorem per_int (z : Z) : ((per z : Nat) : Int) = 2^(dexp z.J)+1600 := by
  have := dly_int z.J
  unfold per lag
  omega

section
variable (x : Frame) (a0 : Nat) (h8 : 8 ≤ a0) (fit : 8192*(x.row.length+2) ≤ dly (J0 a0))
include h8 fit

set_option maxHeartbeats 4000000 in
/-- In the class where a marker returns at an odd power, every echo comes
from a marker of that channel in the same zone. -/
theorem mark_src (i c q m a : Nat) (hc : c ≤ 1) (zq : InZone (J0 a0+i) q)
    (hq : q % 384 = 137+3*((J0 a0+i)%3)+192*c) (w : WP x a0 m) (e : q = m+2^a) :
    a % 2 = 1 ∧ 7 ≤ a ∧ ∃ κ : Int, -1 ≤ κ ∧ κ ≤ (p2 (zn a0 i) : Nat) ∧ κ % 2 = c ∧
      (m : Int) = (mk (zn a0 i) 0 : Nat)+κ*(per (zn a0 i) : Nat) := by
  have pr := pow_res a
  have hJ : 33 ≤ J0 a0 := by unfold J0; omega
  have gl : (J0 a0+i)%3 < 3 := Nat.mod_lt _ (by decide)
  rcases contrib x a0 h8 fit i a m q w zq e with ⟨i',_,rfl⟩ | o | ⟨ea,src⟩ | ⟨ea,src⟩
  · exfalso
    have tm := tim_mod (J0 a0+i') (by omega)
    generalize (J0 a0+i)%3 = g at hq gl
    omega
  · have om := own_mod x a0 h8 i m o
    generalize (J0 a0+i)%3 = g at hq gl om
    rcases om with ⟨r,d⟩ | ⟨r,k,ke,kl,rfl⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩
    · have f : a % 2 = 1 ∧ 7 ≤ a ∧ c = 1 := by clear d; omega
      refine ⟨f.1,f.2.1,?_⟩
      rcases d with rfl | ⟨k,ko,kl,rfl⟩
      · refine ⟨-1,by omega,by omega,by omega,?_⟩
        have de := dummy_eq (good_zn a0 h8 i)
        omega
      · exact ⟨k,by omega,by omega,by omega,mk_int _ k⟩
    · have f : a % 2 = 1 ∧ 7 ≤ a ∧ c = 0 := by omega
      exact ⟨f.1,f.2.1,k,by omega,by omega,by omega,mk_int _ k⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso
    rcases src with ⟨_,l,_⟩ | ⟨i',ei,o⟩
    · have sm := start_mod x a0 h8 m l
      have gl' : (J0 a0+2)%3 < 3 := Nat.mod_lt _ (by decide)
      generalize (J0 a0+2)%3 = g' at sm gl'
      generalize (J0 a0+i)%3 = g at hq gl
      rcases sm with z | ⟨r,_⟩ | ⟨r,_⟩ <;> omega
    · have om := own_mod x a0 h8 i' m o
      have gn : (J0 a0+i')%3 ≠ (J0 a0+i)%3 := by omega
      have gl' : (J0 a0+i')%3 < 3 := Nat.mod_lt _ (by decide)
      generalize (J0 a0+i')%3 = g' at om gn gl'
      generalize (J0 a0+i)%3 = g at hq gl gn
      rcases om with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ <;> omega
  · exfalso
    rcases src with ⟨_,l,_⟩ | ⟨i',ei,o⟩
    · have sm := start_mod x a0 h8 m l
      have gl' : (J0 a0+2)%3 < 3 := Nat.mod_lt _ (by decide)
      generalize (J0 a0+2)%3 = g' at sm gl'
      generalize (J0 a0+i)%3 = g at hq gl
      rcases sm with z | ⟨r,_⟩ | ⟨r,_⟩ <;> omega
    · have om := own_mod x a0 h8 i' m o
      have gn : (J0 a0+i')%3 ≠ (J0 a0+i)%3 := by omega
      have gl' : (J0 a0+i')%3 < 3 := Nat.mod_lt _ (by decide)
      generalize (J0 a0+i')%3 = g' at om gn gl'
      generalize (J0 a0+i)%3 = g at hq gl gn
      rcases om with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ <;> omega

set_option maxHeartbeats 4000000 in
/-- In the class watched one lag before a herald, an echo comes from a
marker of the other channel at an even power, or from a marker of the same
channel 64 slots earlier. -/
theorem watch_src (i c q m a : Nat) (hc : c ≤ 1) (zq : InZone (J0 a0+i) q)
    (hq : q % 384 = 73+3*((J0 a0+i)%3)+192*c) (w : WP x a0 m) (e : q = m+2^a) :
    ∃ κ : Int, -1 ≤ κ ∧ κ ≤ (p2 (zn a0 i) : Nat) ∧
      (m : Int) = (mk (zn a0 i) 0 : Nat)+κ*(per (zn a0 i) : Nat) ∧
      ((κ % 2 = 1-c ∧ a % 2 = 0 ∧ 8 ≤ a) ∨ (κ % 2 = c ∧ 2^a = 64)) := by
  have pr := pow_res a
  have hJ : 33 ≤ J0 a0 := by unfold J0; omega
  have gl : (J0 a0+i)%3 < 3 := Nat.mod_lt _ (by decide)
  rcases contrib x a0 h8 fit i a m q w zq e with ⟨i',_,rfl⟩ | o | ⟨ea,src⟩ | ⟨ea,src⟩
  · exfalso
    have tm := tim_mod (J0 a0+i') (by omega)
    generalize (J0 a0+i)%3 = g at hq gl
    omega
  · have om := own_mod x a0 h8 i m o
    generalize (J0 a0+i)%3 = g at hq gl om
    rcases om with ⟨r,d⟩ | ⟨r,k,ke,kl,rfl⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩
    · have f : (c = 0 ∧ a % 2 = 0 ∧ 8 ≤ a) ∨ (c = 1 ∧ 2^a = 64) := by clear d; omega
      rcases d with rfl | ⟨k,ko,kl,rfl⟩
      · refine ⟨-1,by omega,by omega,?_,by omega⟩
        have de := dummy_eq (good_zn a0 h8 i)
        omega
      · exact ⟨k,by omega,by omega,mk_int _ k,by omega⟩
    · have f : (c = 1 ∧ a % 2 = 0 ∧ 8 ≤ a) ∨ (c = 0 ∧ 2^a = 64) := by omega
      exact ⟨k,by omega,by omega,mk_int _ k,by omega⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso
    rcases src with ⟨_,l,_⟩ | ⟨i',ei,o⟩
    · have sm := start_mod x a0 h8 m l
      have gl' : (J0 a0+2)%3 < 3 := Nat.mod_lt _ (by decide)
      generalize (J0 a0+2)%3 = g' at sm gl'
      generalize (J0 a0+i)%3 = g at hq gl
      rcases sm with z | ⟨r,_⟩ | ⟨r,_⟩ <;> omega
    · have om := own_mod x a0 h8 i' m o
      have gn : (J0 a0+i')%3 ≠ (J0 a0+i)%3 := by omega
      have gl' : (J0 a0+i')%3 < 3 := Nat.mod_lt _ (by decide)
      generalize (J0 a0+i')%3 = g' at om gn gl'
      generalize (J0 a0+i)%3 = g at hq gl gn
      rcases om with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ <;> omega
  · exfalso
    rcases src with ⟨_,l,_⟩ | ⟨i',ei,o⟩
    · have sm := start_mod x a0 h8 m l
      have gl' : (J0 a0+2)%3 < 3 := Nat.mod_lt _ (by decide)
      generalize (J0 a0+2)%3 = g' at sm gl'
      generalize (J0 a0+i)%3 = g at hq gl
      rcases sm with z | ⟨r,_⟩ | ⟨r,_⟩ <;> omega
    · have om := own_mod x a0 h8 i' m o
      have gn : (J0 a0+i')%3 ≠ (J0 a0+i)%3 := by omega
      have gl' : (J0 a0+i')%3 < 3 := Nat.mod_lt _ (by decide)
      generalize (J0 a0+i')%3 = g' at om gn gl'
      generalize (J0 a0+i)%3 = g at hq gl gn
      rcases om with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ <;> omega

omit fit in
/-- The slots from a marker to its herald lie in the zone, and the number of
generations is small against the delay. -/
theorem herald_frame (i k : Nat) (kl : k ≤ p2 (zn a0 i)) :
    (∀ q, mk (zn a0 i) k ≤ q → q ≤ her (zn a0 i) k → InZone (J0 a0+i) q) ∧
    3200*(((p2 (zn a0 i) : Nat) : Int)+3) < 2^(dexp (zn a0 i).J) ∧ 11 ≤ dexp (zn a0 i).J := by
  have g := good_zn a0 h8 i
  have sp := span g k (dly (zn a0 i).J) (by omega) (by omega)
  have gn := gens g
  have rl := rr_le g
  have big := dly_big _ g.big
  have di := dly_int (zn a0 i).J
  have gb := g.big
  refine ⟨fun q lo hi => ?_,by omega,by unfold dexp; omega⟩
  have eh : her (zn a0 i) k = mk (zn a0 i) k+dly (zn a0 i).J := rfl
  rw [zn_J] at sp eh
  unfold InZone
  omega

set_option maxHeartbeats 1000000 in
/-- Between a marker and its herald the two echoes never coincide. -/
theorem no_false_herald (i k q : Nat) (kl : k ≤ p2 (zn a0 i))
    (lo : mk (zn a0 i) k+1600 < q) (hi : q < her (zn a0 i) k)
    (hq : q % 384 = 137+3*((J0 a0+i)%3)+192*(k%2))
    (h1 : hear x a0 q = true) (h2 : hear x a0 (q-1600) = true) : False := by
  obtain ⟨zone,small,e11⟩ := herald_frame a0 h8 i k kl
  have hP := per_int (zn a0 i)
  have hm := mk_int (zn a0 i) k
  have di := dly_int (zn a0 i).J
  have eh : her (zn a0 i) k = mk (zn a0 i) k+dly (zn a0 i).J := rfl
  obtain ⟨m,a,w,e⟩ := hear_true x a0 q h1
  obtain ⟨m',a',w',e'⟩ := hear_true x a0 (q-1600) h2
  obtain ⟨_,_,κ,l1,u1,_,s1⟩ := mark_src x a0 h8 fit i (k%2) q m a (by omega)
    (zone q (by omega) (by omega)) hq w e
  obtain ⟨κ',l2,u2,s2,alt⟩ := watch_src x a0 h8 fit i (k%2) (q-1600) m' a' (by omega)
    (zone (q-1600) (by omega) (by omega)) (by omega) w' e'
  have ca := cast_pow a
  have ca' := cast_pow a'
  have pp : (0:Int) ≤ (per (zn a0 i) : Nat) := by omega
  rcases alt with ⟨_,_,_⟩ | ⟨_,p64⟩
  · obtain ⟨ek,ea,_⟩ := pair_far (dexp (zn a0 i).J) a a' _ κ κ' _ hP l1 l2 u1 u2 small (by omega)
    subst ea
    by_cases lt : κ < k
    · have : κ*(per (zn a0 i) : Nat) ≤ ((k:Int)-1)*(per (zn a0 i) : Nat) :=
        Int.mul_le_mul_of_nonneg_right (by omega) pp
      rw [Int.sub_mul] at this
      omega
    · have : (k:Int)*(per (zn a0 i) : Nat) ≤ κ*(per (zn a0 i) : Nat) :=
        Int.mul_le_mul_of_nonneg_right (by omega) pp
      omega
  · exact pair_near (dexp (zn a0 i).J) a _ κ κ' _ hP e11 l1 l2 u1 u2 small (by omega)

set_option maxHeartbeats 1000000 in
/-- Both echoes are present at a herald. -/
theorem hear_herald (i k : Nat) (kl : k ≤ p2 (zn a0 i))
    (al : alive x ((zn a0 i).N+k+1) = true) :
    hear x a0 (her (zn a0 i) k) = true ∧ hear x a0 (her (zn a0 i) k-1600) = true := by
  obtain ⟨zone,small,e11⟩ := herald_frame a0 h8 i k kl
  have g := good_zn a0 h8 i
  have hP := per_int (zn a0 i)
  have hm := mk_int (zn a0 i) k
  have di := dly_int (zn a0 i).J
  have big := dly_big _ g.big
  have eh : her (zn a0 i) k = mk (zn a0 i) k+dly (zn a0 i).J := rfl
  have ed : dly (zn a0 i).J = 2^(dexp (zn a0 i).J) := rfl
  have ep : per (zn a0 i) = dly (zn a0 i).J+1600 := rfl
  have mm := mk_mod g k
  have dm := dly_mod (zn a0 i).J
  rw [zn_J] at mm
  have r1 : her (zn a0 i) k % 384 = 137+3*((J0 a0+i)%3)+192*(k%2) := by
    split at mm <;> omega
  constructor
  · apply hear_one x a0 _ (mk (zn a0 i) k) (dexp (zn a0 i).J)
      (.inr ⟨i,.inr (.inr ⟨k,kl,al,.inl rfl⟩)⟩) (by rw [eh,ed])
    intro m a w e
    obtain ⟨_,_,κ,l1,u1,_,s1⟩ := mark_src x a0 h8 fit i (k%2) _ m a (by omega)
      (zone _ (by omega) (by omega)) r1 w e
    have ca := cast_pow a
    obtain ⟨ek,_⟩ := same_mark (dexp (zn a0 i).J) a _ κ k _ hP l1 (by omega) (by omega) small
      (by omega)
    subst ek
    omega
  · have src : ∃ m0, WP x a0 m0 ∧ her (zn a0 i) k-1600 = m0+2^(dexp (zn a0 i).J+1) ∧
        (m0 : Int) = (mk (zn a0 i) 0 : Nat)+((k:Int)-1)*(per (zn a0 i) : Nat) := by
      have s1 : 2^(dexp (zn a0 i).J+1) = 2*dly (zn a0 i).J := by rw [Nat.pow_succ,←ed]; omega
      cases k with
      | zero =>
        have de := dummy_eq g
        refine ⟨(zn a0 i).t1+xlag (zn a0 i).J,
          .inr ⟨i,.inr (.inl ⟨alive_down x (by omega) al,rfl⟩)⟩,by omega,by omega⟩
      | succ k' =>
        have ms := mk_succ (zn a0 i) k'
        have mi := mk_int (zn a0 i) k'
        refine ⟨mk (zn a0 i) k',
          .inr ⟨i,.inr (.inr ⟨k',by omega,alive_down x (by omega) al,.inl rfl⟩)⟩,by omega,?_⟩
        rw [mi]
        have : ((k'+1 : Nat) : Int)-1 = k' := by omega
        rw [this]
    obtain ⟨m0,w0,e0,i0⟩ := src
    apply hear_one x a0 _ m0 _ w0 e0
    intro m a w e
    obtain ⟨κ',l2,u2,s2,alt⟩ := watch_src x a0 h8 fit i (k%2) _ m a (by omega)
      (zone _ (by omega) (by omega)) (by omega) w e
    have ca := cast_pow a
    have sm : ((k:Int)-1)*(per (zn a0 i) : Nat) = (k:Int)*(per (zn a0 i) : Nat)-(per (zn a0 i) : Nat) := by
      rw [Int.sub_mul]; omega
    rcases alt with ⟨par,_,_⟩ | ⟨_,p64⟩
    · obtain ⟨ek,_⟩ := prev_mark (dexp (zn a0 i).J) a _ κ' k _ hP l2 (by omega) small
        (by omega) (by omega)
      subst ek
      omega
    · exact absurd (by omega) (prev_near (dexp (zn a0 i).J) _ κ' k hP e11)

#print axioms mark_src
#print axioms watch_src
#print axioms no_false_herald
#print axioms hear_herald
end

#print axioms pair_far
#print axioms pair_near
#print axioms same_mark
#print axioms prev_mark
#print axioms prev_near
end CA.Echo.Zone
