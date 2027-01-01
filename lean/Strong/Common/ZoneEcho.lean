import ZoneStream

/-! # What the controller hears

For the prescribed stream of `ZoneStream`, the echo at every kind of slot
that the controller examines: the clock class, the park classes before a
zone starts, the stop class, the two marker classes and the data classes. -/
namespace CA.Echo.Zone
open CA.Echo.Port CA.Echo.Reuse CA.Diagonal.Pair CA.Diagonal.Pair.Echo Stream15

theorem pow_lt (a b : Nat) (h : 2^a < 2^b) : a < b := by
  apply Classical.byContradiction
  intro n
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show b ≤ a by omega)
  omega

theorem ech_cases (J : Nat) : (J % 2 = 1 ∧ ech J = 256) ∨ (J % 2 = 0 ∧ ech J = 128) := by
  unfold ech
  split <;> omega

theorem alive_down (x : Frame) {m n : Nat} (h : m ≤ n) (on : alive x n = true) :
    alive x m = true := by
  unfold alive at *
  induction n with
  | zero =>
    have e : m = 0 := by omega
    subst e; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge m (n+1) with lt | ge
    · rw [Board.running,Bool.and_eq_true] at on
      exact ih (by omega) on.1
    · have e : m = n+1 := by omega
      subst e; exact on

section
variable (x : Frame) (a0 : Nat)

open Classical in
/-- The prescribed write stream. -/
noncomputable def wr : Stream := fun q => decide (WP x a0 q)

theorem wr_iff (q : Nat) : wr x a0 q = true ↔ WP x a0 q := by
  unfold wr; simp

/-- The echo of the prescribed stream. -/
noncomputable def hear (q : Nat) : Bool := echo (history (wr x a0) q) q

theorem hear_none (q : Nat) (h : ∀ m a, WP x a0 m → q = m+2^a → False) :
    hear x a0 q = false :=
  echo_none _ _ fun m a w e => h m a ((wr_iff x a0 m).mp w) e

theorem hear_one (q m0 b : Nat) (w : WP x a0 m0) (e : q = m0+2^b)
    (uniq : ∀ m a, WP x a0 m → q = m+2^a → m = m0) : hear x a0 q = true :=
  echo_one _ q m0 b ((wr_iff x a0 m0).mpr w) e
    fun m a wm em => uniq m a ((wr_iff x a0 m).mp wm) em

theorem hear_true (q : Nat) (h : hear x a0 q = true) : ∃ m a, WP x a0 m ∧ q = m+2^a := by
  apply Classical.byContradiction
  intro n
  rw [hear_none x a0 q (fun m a w e => n ⟨m,a,w,e⟩)] at h
  contradiction

variable (h8 : 8 ≤ a0)
include h8

/-- Every write is in a slot divisible by three. -/
theorem write_mod3 (q : Nat) (w : WP x a0 q) : q % 3 = 0 := by
  rcases w with l | ⟨i,⟨_,rfl⟩ | o⟩
  · rcases start_mod x a0 h8 q l with rfl | ⟨m,_⟩ | ⟨m,_⟩ <;> omega
  · have := tim_mod (zn a0 i).J (by have := (good_zn a0 h8 i).big; omega)
    omega
  · rcases own_mod x a0 h8 i q o with ⟨m,_⟩ | ⟨m,_⟩ | ⟨m,_⟩ | ⟨m,_⟩ | ⟨m,_⟩ | ⟨m,_⟩ <;> omega

/-- In the clock class only the clock pulse is heard. -/
theorem clock_src (q m a : Nat) (hq : q % 384 = 128 ∨ q % 384 = 256) (w : WP x a0 m)
    (e : q = m+2^a) : m = 0 := by
  have pr := pow_res a
  rcases w with l | ⟨i,⟨_,rfl⟩ | o⟩
  · rcases start_mod x a0 h8 m l with z | ⟨r,_⟩ | ⟨r,_⟩
    · exact z
    · exfalso; omega
    · exfalso; omega
  · exfalso
    have := tim_mod (zn a0 i).J (by have := (good_zn a0 h8 i).big; omega)
    omega
  · exfalso
    rcases own_mod x a0 h8 i m o with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ <;> omega

theorem hear_clock (q : Nat) (hq : q % 384 = 128 ∨ q % 384 = 256) :
    hear x a0 q = true ↔ ∃ a, q = 2^a := by
  constructor
  · intro h
    obtain ⟨m,a,w,e⟩ := hear_true x a0 q h
    have := clock_src x a0 h8 q m a hq w e
    subst this
    exact ⟨a,by omega⟩
  · rintro ⟨a,e⟩
    exact hear_one x a0 q 0 a (.inl (.inl rfl)) (by omega)
      (fun m b w eb => clock_src x a0 h8 q m b hq w eb)

/-! ### The park classes before a zone starts -/

/-- The two park pulses that feed zone `i`. -/
def prev1 : Nat → Nat
  | 0 => u1 a0
  | i+1 => pul (zn a0 i) (p1 (zn a0 i))
def prev2 : Nat → Nat
  | 0 => u2 a0
  | i+1 => pul (zn a0 i) (p2 (zn a0 i))

theorem t1_eq (i : Nat) : (zn a0 i).t1 = prev1 a0 i+2^(J0 a0+i-1) := by
  cases i with
  | zero =>
    have : 2^(J0 a0-1) = 2*2^(J0 a0-2) := by
      rw [show J0 a0-1 = (J0 a0-2)+1 by unfold J0; omega,Nat.pow_succ]; omega
    change 5*2^(J0 a0-2)+6 = u1 a0+2^(J0 a0-1)
    unfold u1; omega
  | succ i =>
    change pul (zn a0 i) (p1 (zn a0 i))+2^(zn a0 i).J = _
    rw [zn_J]; rfl

theorem t2_eq (i : Nat) : (zn a0 i).t2 = prev2 a0 i+2^(J0 a0+i-1) := by
  cases i with
  | zero =>
    have : 2^(J0 a0-1) = 2*2^(J0 a0-2) := by
      rw [show J0 a0-1 = (J0 a0-2)+1 by unfold J0; omega,Nat.pow_succ]; omega
    change 5*2^(J0 a0-2)+6+dly (J0 a0)+6400 = u2 a0+2^(J0 a0-1)
    unfold u2 u1; omega
  | succ i =>
    change pul (zn a0 i) (p2 (zn a0 i))+2^(zn a0 i).J = _
    rw [zn_J]; rfl

omit h8 in
theorem prev2_wp (i : Nat) (al : alive x (zn a0 i).N = true) : WP x a0 (prev2 a0 i) := by
  cases i with
  | zero => exact .inl (.inr (.inr (.inl rfl)))
  | succ i =>
    exact .inr ⟨i,.inr (.inr ⟨p2 (zn a0 i),Nat.le_refl _,al,.inr (.inl ⟨.inr rfl,rfl⟩)⟩)⟩

omit h8 in
theorem prev1_wp (i : Nat) (al : alive x (zn a0 i).N = true) : WP x a0 (prev1 a0 i) := by
  cases i with
  | zero => exact .inl (.inr (.inl rfl))
  | succ i =>
    have r := p_range (zn a0 i)
    have al' : alive x ((zn a0 i).N+p1 (zn a0 i)+1) = true :=
      alive_down x (show (zn a0 i).N+p1 (zn a0 i)+1 ≤ (zn a0 i).N+p2 (zn a0 i)+1 by omega) al
    exact .inr ⟨i,.inr (.inr ⟨p1 (zn a0 i),by omega,al',.inr (.inl ⟨.inl rfl,rfl⟩)⟩)⟩

set_option maxHeartbeats 2000000 in
/-- Before the zone starts, a park class of the right parity hears only the
two park pulses of the previous zone, at delay `2^(J-1)`. -/
theorem park_src (i q m a : Nat) (lo : 2^(J0 a0+i) ≤ q) (hi : q ≤ (zn a0 i).t2)
    (fit : 8192*(x.row.length+2) ≤ dly (J0 a0))
    (hq : q % 384 = (6+ech (J0 a0+i)) % 384 ∨ q % 384 = (198+ech (J0 a0+i)) % 384)
    (w : WP x a0 m) (e : q = m+2^a) :
    a+1 = J0 a0+i ∧ (m = prev1 a0 i ∨ m = prev2 a0 i) := by
  have g := good_zn a0 h8 i
  have hJ : 33 ≤ J0 a0 := by unfold J0; omega
  have pr := pow_res a
  have ec := ech_cases (J0 a0+i)
  have wd := wide g
  have ghi := g.hi
  rw [zn_J] at wd ghi
  have big := dly_big _ g.big
  rw [zn_J] at big
  have pa := Nat.two_pow_pos a
  have s1 : 2^(J0 a0+i) = 2*2^(J0 a0+i-1) := pow_half _ (by omega)
  have s3 : 2^(J0 a0+i-1) = 4*2^(J0 a0+i-3) := by
    rw [show J0 a0+i-1 = (J0 a0+i-3)+2 by omega,Nat.pow_add]; omega
  -- a source in the zone before: the delay is 2^(J-1)
  have near : ∀ K, K+1 = J0 a0+i → InZone K m → 7 ≤ a → (a+J0 a0+i) % 2 = 1 → a+1 = J0 a0+i := by
    intro K hK iz a7 par
    unfold InZone at iz
    rw [show K = J0 a0+i-1 by omega] at iz
    have lt : a < J0 a0+i := pow_lt _ _ (by omega)
    have gt : J0 a0+i-3 < a := pow_lt _ _ (by omega)
    omega
  -- a source two or more zones before is not heard before the zone starts
  have far : ∀ K, K+2 ≤ J0 a0+i → InZone K m → (a+J0 a0+i) % 2 = 1 → False := by
    intro K hK iz par
    unfold InZone at iz
    have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show K ≤ J0 a0+i-2 by omega)
    have s2 : 2^(J0 a0+i-1) = 2*2^(J0 a0+i-2) := by
      rw [show J0 a0+i-1 = (J0 a0+i-2)+1 by omega,Nat.pow_succ]; omega
    have gt : J0 a0+i-1 < a := pow_lt _ _ (by omega)
    have le2 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show J0 a0+i+1 ≤ a by omega)
    rw [Nat.pow_succ] at le2
    omega
  rcases w with l | ⟨i',⟨_,rfl⟩ | o⟩
  · rcases start_mod x a0 h8 m l with z | ⟨r,sh⟩ | ⟨r,_⟩
    · exfalso; subst z; omega
    · have nz : m ≠ 0 := by
        have p1 : 6 ≤ u1 a0 := by unfold u1; omega
        have p2 : u1 a0 ≤ u2 a0 := by unfold u2; omega
        rcases sh with e1 | e1 <;> omega
      have sz := start_zone x a0 h8 fit m l nz
      have a7 : 7 ≤ a := by
        apply Classical.byContradiction
        intro small
        unfold InZone at sz
        have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show J0 a0-1 ≤ J0 a0+i-1 by omega)
        omega
      have par : (a+J0 a0+i) % 2 = 1 := by omega
      rcases Nat.eq_zero_or_pos i with z | pos
      · subst z
        refine ⟨near (J0 a0-1) (by omega) sz a7 par,?_⟩
        rcases sh with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
      · exact absurd par (fun p => far (J0 a0-1) (by omega) sz p)
    · exfalso; omega
  · exfalso
    have := tim_mod (zn a0 i').J (by have := (good_zn a0 h8 i').big; omega)
    omega
  · have oz := own_zone x a0 h8 fit i' m o
    have g' := good_zn a0 h8 i'
    have r' := p_range (zn a0 i')
    -- only park pulses have the right residue
    have pulse : ∃ k, (k = p1 (zn a0 i') ∨ k = p2 (zn a0 i')) ∧ m = pul (zn a0 i') k ∧
        (m % 384 = 6 ∨ m % 384 = 198) := by
      rcases own_mod x a0 h8 i' m o with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,k,_,pk,e'⟩ | ⟨r,k,_,pk,e'⟩ |
        ⟨r,_⟩ | ⟨r,_⟩
      · exfalso; omega
      · exfalso; omega
      · exact ⟨k,pk,e',.inl r⟩
      · exact ⟨k,.inl pk,e',.inr r⟩
      · exfalso; omega
      · exfalso; omega
    obtain ⟨k,pk,em,mres⟩ := pulse
    rcases Nat.lt_or_ge i' i with before | after
    · have a7 : 7 ≤ a := by
        apply Classical.byContradiction
        intro small
        unfold InZone at oz
        have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show J0 a0+i' ≤ J0 a0+i-1 by omega)
        omega
      have par : (a+J0 a0+i) % 2 = 1 := by omega
      rcases Nat.lt_or_ge (i'+1) i with two | one
      · exact absurd par (fun p => far (J0 a0+i') (by omega) oz p)
      · have ei : i = i'+1 := by omega
        subst ei
        refine ⟨near (J0 a0+i') (by omega) oz a7 par,?_⟩
        rcases pk with e1 | e1
        · exact .inl (by rw [em,e1]; rfl)
        · exact .inr (by rw [em,e1]; rfl)
    · -- a pulse of this zone or a later one is written after the zone has started
      exfalso
      have ks := (k0_spec g').1
      have k1 : 1 ≤ k := by rcases pk with e1 | e1 <;> omega
      have k2 : k ≤ p2 (zn a0 i')+1 := by rcases pk with e1 | e1 <;> omega
      have he : 0 ≤ 2*dly (zn a0 i').J := Nat.zero_le _
      have lower := (span g' k 0 k2 he).1
      have step := mk_lt (zn a0 i') (show 0 < k by omega)
      have e2 : per (zn a0 i') = dly (zn a0 i').J+1600 := rfl
      have e0 : mk (zn a0 i') 0 = (zn a0 i').t2+yy (zn a0 i').J := by unfold mk; omega
      have ep : m = mk (zn a0 i') k-3-3*((zn a0 i').J%3) := em
      have b' := dly_big _ g'.big
      rcases Nat.lt_or_ge i i' with later | same
      · have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show J0 a0+i+1 ≤ J0 a0+i' by omega)
        rw [Nat.pow_succ] at le
        rw [zn_J] at lower
        omega
      · have ei : i' = i := by omega
        subst ei
        omega

theorem t_order (i : Nat) : (zn a0 i).t1 < (zn a0 i).t2 := by
  have g := good_zn a0 h8 i
  have sp := g.sp
  have big := dly_big _ g.big
  have y := yy_range (zn a0 i).J
  have e : xlag (zn a0 i).J = yy (zn a0 i).J+(if (zn a0 i).J % 4 = 1 then 4800 else 0) := rfl
  have l : lag = 1600 := rfl
  split at e <;> omega

/-- Before the zone starts the park classes carry exactly the two echoes
that start it. -/
theorem hear_park (i q : Nat) (al : alive x (zn a0 i).N = true)
    (lo : 2^(J0 a0+i) ≤ q) (hi : q ≤ (zn a0 i).t2)
    (fit : 8192*(x.row.length+2) ≤ dly (J0 a0))
    (hq : q % 384 = (6+ech (J0 a0+i)) % 384 ∨ q % 384 = (198+ech (J0 a0+i)) % 384) :
    hear x a0 q = true ↔ q = (zn a0 i).t1 ∨ q = (zn a0 i).t2 := by
  have e1 := t1_eq a0 h8 i
  have e2 := t2_eq a0 h8 i
  have lt := t_order a0 h8 i
  constructor
  · intro h
    obtain ⟨m,a,w,e⟩ := hear_true x a0 q h
    obtain ⟨ea,em⟩ := park_src x a0 h8 i q m a lo hi fit hq w e
    have : a = J0 a0+i-1 := by omega
    subst this
    rcases em with em | em
    · exact .inl (by omega)
    · exact .inr (by omega)
  · intro h
    have src : ∀ m a, WP x a0 m → q = m+2^a → q = m+2^(J0 a0+i-1) ∧
        (m = prev1 a0 i ∨ m = prev2 a0 i) := by
      intro m a w e
      obtain ⟨ea,em⟩ := park_src x a0 h8 i q m a lo hi fit hq w e
      have : a = J0 a0+i-1 := by omega
      subst this
      exact ⟨e,em⟩
    rcases h with h | h
    · exact hear_one x a0 q (prev1 a0 i) (J0 a0+i-1) (prev1_wp x a0 i al) (by omega)
        (fun m a w e => by
          obtain ⟨eq,em⟩ := src m a w e
          rcases em with em | em <;> omega)
    · exact hear_one x a0 q (prev2 a0 i) (J0 a0+i-1) (prev2_wp x a0 i al) (by omega)
        (fun m a w e => by
          obtain ⟨eq,em⟩ := src m a w e
          rcases em with em | em <;> omega)

/-! ### The stop class -/

omit h8 in
/-- A pulse written at a clock echo is heard in a later zone, in the class
of the right parity, only from its own zone at half the clock period. -/
theorem stop_only (J J' a q : Nat) (hJ : 33 ≤ J') (zq : InZone J q)
    (e : q = tim J'+2^a) (par : a % 2 = (J+1) % 2) : J' = J ∧ a+1 = J := by
  unfold InZone at zq
  unfold tim at e
  have kr := kap_range J'
  have pa := Nat.two_pow_pos a
  have big : 2^33 ≤ 2^J' := Nat.pow_le_pow_right (by decide) hJ
  rcases Nat.lt_trichotomy J' J with lt | eq | gt
  · exfalso
    have s1 : 2^J = 2*2^(J-1) := pow_half _ (by omega)
    have le1 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show J' ≤ J-1 by omega)
    have aJ : a < J+1 := pow_lt _ _ (by rw [Nat.pow_succ]; omega)
    rcases Nat.lt_or_ge a (J-1) with small | large
    · have s3 : 2^(J-1) = 4*2^(J-3) := by
        rw [show J-1 = (J-3)+2 by omega,Nat.pow_add]; omega
      have le3 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show a ≤ J-3 by omega)
      omega
    · have : a = J-1 := by omega
      subst this
      omega
  · subst eq
    refine ⟨rfl,?_⟩
    have s1 : 2^J' = 2*2^(J'-1) := pow_half _ (by omega)
    have s3 : 2^(J'-1) = 4*2^(J'-3) := by
      rw [show J'-1 = (J'-3)+2 by omega,Nat.pow_add]; omega
    have b3 : 2^30 ≤ 2^(J'-3) := Nat.pow_le_pow_right (by decide) (by omega)
    have up : a < J' := pow_lt _ _ (by omega)
    have dn : J'-3 < a := pow_lt _ _ (by omega)
    omega
  · exfalso
    have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show J+1 ≤ J' by omega)
    rw [Nat.pow_succ] at le
    omega

theorem stop_src (i q m a : Nat) (zq : InZone (J0 a0+i) q)
    (hq : q % 384 = (3+ech (J0 a0+i)) % 384) (w : WP x a0 m) (e : q = m+2^a) :
    m = tim (J0 a0+i) ∧ a+1 = J0 a0+i := by
  have pr := pow_res a
  have ec := ech_cases (J0 a0+i)
  rcases w with l | ⟨i',⟨_,rfl⟩ | o⟩
  · exfalso
    rcases start_mod x a0 h8 m l with z | ⟨r,_⟩ | ⟨r,_⟩
    · subst z
      exact zone_not_pow _ a q zq (by omega)
    · omega
    · omega
  · have tm := tim_mod (zn a0 i').J (by have := (good_zn a0 h8 i').big; omega)
    rw [zn_J] at tm e ⊢
    have par : a % 2 = (J0 a0+i+1) % 2 := by omega
    obtain ⟨eJ,ea⟩ := stop_only (J0 a0+i) (J0 a0+i') a q (by unfold J0; omega) zq e par
    rw [eJ]
    exact ⟨rfl,ea⟩
  · exfalso
    rcases own_mod x a0 h8 i' m o with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ <;> omega

omit h8 in
theorem stp_zone (J : Nat) (h : 33 ≤ J) : InZone J (stp J) := by
  unfold InZone stp tim
  have kr := kap_range J
  have s1 : 2^J = 2*2^(J-1) := pow_half _ (by omega)
  have b : 2^32 ≤ 2^(J-1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Inside the zone the stop class carries exactly one echo. -/
theorem hear_stop (i q : Nat) (al : alive x (zn a0 i).N = true) (zq : InZone (J0 a0+i) q)
    (hq : q % 384 = (3+ech (J0 a0+i)) % 384) : hear x a0 q = true ↔ q = stp (J0 a0+i) := by
  constructor
  · intro h
    obtain ⟨m,a,w,e⟩ := hear_true x a0 q h
    obtain ⟨em,ea⟩ := stop_src x a0 h8 i q m a zq hq w e
    have : a = J0 a0+i-1 := by omega
    subst this
    rw [e,em]; rfl
  · intro h
    have wp : WP x a0 (tim (J0 a0+i)) := .inr ⟨i,.inl ⟨al,by rw [zn_J]⟩⟩
    exact hear_one x a0 q (tim (J0 a0+i)) (J0 a0+i-1) wp (by rw [h]; rfl)
      (fun m a w e => (stop_src x a0 h8 i q m a zq hq w e).1)

#print axioms hear_clock
#print axioms write_mod3
#print axioms park_src
#print axioms hear_park
#print axioms hear_stop
end
end CA.Echo.Zone
