import ZoneHerald

/-! # Clean reads

Every sample that the interpreter takes is the echo of one bit of the word
it has to read, and of nothing else: inside a zone at the delay of the zone,
and at the start of a zone at half the clock period. -/
namespace CA.Echo.Zone
open CA.Echo.Port CA.Echo.Reuse CA.Diagonal.Pair CA.Diagonal.Pair.Echo Stream15

section
variable (x : Frame) (a0 : Nat) (h8 : 8 ≤ a0) (fit : 8192*(x.row.length+2) ≤ dly (J0 a0))
include h8 fit

set_option maxHeartbeats 4000000 in
/-- In the class where a word returns at the delay of the zone, every echo
comes from a bit of a word of that channel in the same zone. -/
theorem data_src (i c q m a : Nat) (hc : c ≤ 1) (zq : InZone (J0 a0+i) q)
    (hq : q % 384 = 146+3*((J0 a0+i)%3)+192*c) (w : WP x a0 m) (e : q = m+2^a) :
    a % 2 = 1 ∧ 7 ≤ a ∧ ∃ k j, k ≤ p2 (zn a0 i) ∧ k % 2 = c ∧
      alive x ((zn a0 i).N+k+1) = true ∧
      wbit x ((zn a0 i).N+k+1) j = true ∧ m = mk (zn a0 i) k+9+384*j := by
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
    rcases om with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,k,j,ke,kl,al,wb,rfl⟩ | ⟨r,k,j,ko,kl,al,wb,rfl⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · have f : a % 2 = 1 ∧ 7 ≤ a ∧ c = 0 := by omega
      exact ⟨f.1,f.2.1,k,j,kl,by omega,al,wb,rfl⟩
    · have f : a % 2 = 1 ∧ 7 ≤ a ∧ c = 1 := by omega
      exact ⟨f.1,f.2.1,k,j,kl,by omega,al,wb,rfl⟩
  · exfalso
    rcases src with ⟨i0,l,_⟩ | ⟨i',ei,o⟩
    · have sm := start_mod x a0 h8 m l
      have gn : (J0 a0+2)%3 ≠ (J0 a0+i)%3 := by omega
      have gl' : (J0 a0+2)%3 < 3 := Nat.mod_lt _ (by decide)
      generalize (J0 a0+2)%3 = g' at sm gl' gn
      generalize (J0 a0+i)%3 = g at hq gl gn
      rcases sm with z | ⟨r,_⟩ | ⟨r,_⟩ <;> omega
    · have om := own_mod x a0 h8 i' m o
      have gn : (J0 a0+i')%3 ≠ (J0 a0+i)%3 := by omega
      have gl' : (J0 a0+i')%3 < 3 := Nat.mod_lt _ (by decide)
      generalize (J0 a0+i')%3 = g' at om gn gl'
      generalize (J0 a0+i)%3 = g at hq gl gn
      rcases om with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ <;> omega
  · exfalso
    rcases src with ⟨i0,l,_⟩ | ⟨i',ei,o⟩
    · have sm := start_mod x a0 h8 m l
      have gn : (J0 a0+2)%3 ≠ (J0 a0+i)%3 := by omega
      have gl' : (J0 a0+2)%3 < 3 := Nat.mod_lt _ (by decide)
      generalize (J0 a0+2)%3 = g' at sm gl' gn
      generalize (J0 a0+i)%3 = g at hq gl gn
      rcases sm with z | ⟨r,_⟩ | ⟨r,_⟩ <;> omega
    · have om := own_mod x a0 h8 i' m o
      have gn : (J0 a0+i')%3 ≠ (J0 a0+i)%3 := by omega
      have gl' : (J0 a0+i')%3 < 3 := Nat.mod_lt _ (by decide)
      generalize (J0 a0+i')%3 = g' at om gn gl'
      generalize (J0 a0+i)%3 = g at hq gl gn
      rcases om with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ <;> omega

omit fit in
/-- A bit of a word of the zone lies within a quarter of the delay. -/
theorem bit_near (i k j : Nat) (kl : k ≤ p2 (zn a0 i))
    (fit : 8192*(x.row.length+2) ≤ dly (J0 a0))
    (wb : wbit x ((zn a0 i).N+k+1) j = true) : 1536*j < dly (zn a0 i).J := by
  have g := good_zn a0 h8 i
  have f := fits g x.row.length (Nat.le_trans fit (dly_mono a0 h8 i))
  have lt := wbit_lt x _ _ wb
  omega

set_option maxHeartbeats 2000000 in
/-- The sample taken at the delay of the zone is the bit written one
generation earlier. -/
theorem hear_data (i k j : Nat) (kl : k ≤ p2 (zn a0 i)) (jl : 1536*j ≤ dly (zn a0 i).J) :
    hear x a0 (her (zn a0 i) k+9+384*j) =
      (alive x ((zn a0 i).N+k+1) && wbit x ((zn a0 i).N+k+1) j) := by
  obtain ⟨_,small,e11⟩ := herald_frame a0 h8 i k kl
  have g := good_zn a0 h8 i
  have hP := per_int (zn a0 i)
  have hm := mk_int (zn a0 i) k
  have di := dly_int (zn a0 i).J
  have big := dly_big _ g.big
  have eh : her (zn a0 i) k = mk (zn a0 i) k+dly (zn a0 i).J := rfl
  have ed : dly (zn a0 i).J = 2^(dexp (zn a0 i).J) := rfl
  have mm := mk_mod g k
  have dm := dly_mod (zn a0 i).J
  have sp := span g k (2*dly (zn a0 i).J) (by omega) (by omega)
  have zq : InZone (J0 a0+i) (her (zn a0 i) k+9+384*j) := by
    rw [←zn_J]; unfold InZone; omega
  rw [zn_J] at mm
  have r1 : (her (zn a0 i) k+9+384*j) % 384 = 146+3*((J0 a0+i)%3)+192*(k%2) := by
    split at mm <;> omega
  have half : (2:Int)^(dexp (zn a0 i).J) = 2*2^(dexp (zn a0 i).J-1) := by
    rw [show dexp (zn a0 i).J = (dexp (zn a0 i).J-1)+1 by omega,Int.pow_succ]
    simp only [Nat.add_sub_cancel]; omega
  -- every source is the bit itself
  have only : ∀ m a, WP x a0 m → her (zn a0 i) k+9+384*j = m+2^a →
      m = mk (zn a0 i) k+9+384*j ∧ alive x ((zn a0 i).N+k+1) = true ∧
        wbit x ((zn a0 i).N+k+1) j = true := by
    intro m a w e
    obtain ⟨_,_,k',j',kl',kp,al,wb,rfl⟩ := data_src x a0 h8 fit i (k%2) _ m a (by omega) zq r1 w e
    have near := bit_near x a0 h8 i k' j' kl' fit wb
    have hm' := mk_int (zn a0 i) k'
    have ca := cast_pow a
    have late : k' ≤ k+1 := by
      apply Classical.byContradiction
      intro n
      have := mk_lt (zn a0 i) (show k+1 < k' by omega)
      have := mk_succ (zn a0 i) k
      have ep : per (zn a0 i) = dly (zn a0 i).J+1600 := rfl
      have := Nat.two_pow_pos a
      omega
    have sm : ((k:Int)-k')*(per (zn a0 i) : Nat) =
        (k:Int)*(per (zn a0 i) : Nat)-(k':Int)*(per (zn a0 i) : Nat) := Int.sub_mul ..
    have key := alternate_read (dexp (zn a0 i).J) a 1600 (2^(dexp (zn a0 i).J-1))
      ((k:Int)-k') (384*((j:Int)-j')) (by decide) (by decide) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by rw [←hP]; omega)
    have ek : k' = k := by omega
    subst ek
    have ej : j' = j := by omega
    subst ej
    exact ⟨rfl,al,wb⟩
  cases hb : (alive x ((zn a0 i).N+k+1) && wbit x ((zn a0 i).N+k+1) j) with
  | false =>
    apply hear_none
    intro m a w e
    obtain ⟨_,al,wb⟩ := only m a w e
    rw [al,wb] at hb
    contradiction
  | true =>
    rw [Bool.and_eq_true] at hb
    exact hear_one x a0 _ (mk (zn a0 i) k+9+384*j) (dexp (zn a0 i).J)
      (.inr ⟨i,.inr (.inr ⟨k,kl,hb.1,.inr (.inr ⟨j,hb.2,rfl⟩)⟩)⟩) (by omega)
      (fun m a w e => (only m a w e).1)

/-! ### The parked word at the start of a zone -/

set_option maxHeartbeats 4000000 in
/-- In the class where the parked word returns, every echo comes from a word
of the previous zone, or from the start, at half the clock period. -/
theorem parked_src (i q m a : Nat) (zq : InZone (J0 a0+i) q)
    (hq : q % 384 = (18+3*((J0 a0+i+2)%3)+ech (J0 a0+i)) % 384) (w : WP x a0 m)
    (e : q = m+2^a) :
    a+1 = J0 a0+i ∧
    ((i = 0 ∧ ∃ j, wbit x 0 j = true ∧ m = u2 a0+12+3*((J0 a0+2)%3)+384*j) ∨
     (∃ i', i'+1 = i ∧ ∃ k j, k % 2 = 0 ∧ k ≤ p2 (zn a0 i') ∧
        alive x ((zn a0 i').N+k+1) = true ∧
        wbit x ((zn a0 i').N+k+1) j = true ∧ m = mk (zn a0 i') k+9+384*j)) := by
  have pr := pow_res a
  have hJ : 33 ≤ J0 a0 := by unfold J0; omega
  have gl : (J0 a0+i+2)%3 < 3 := Nat.mod_lt _ (by decide)
  have ec := ech_cases (J0 a0+i)
  rcases contrib x a0 h8 fit i a m q w zq e with ⟨i',_,rfl⟩ | o | ⟨ea,src⟩ | ⟨ea,src⟩
  · exfalso
    have tm := tim_mod (J0 a0+i') (by omega)
    generalize (J0 a0+i+2)%3 = g at hq gl
    omega
  · exfalso
    have om := own_mod x a0 h8 i m o
    have gn : (J0 a0+i)%3 ≠ (J0 a0+i+2)%3 := by omega
    have gl' : (J0 a0+i)%3 < 3 := Nat.mod_lt _ (by decide)
    generalize (J0 a0+i)%3 = g' at om gn gl'
    generalize (J0 a0+i+2)%3 = g at hq gl gn
    rcases om with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ <;> omega
  · refine ⟨ea,?_⟩
    have pa : 2^a % 384 = ech (J0 a0+i) := by
      have := pow_mod a (by omega)
      rwa [ea] at this
    rcases src with ⟨i0,l,_⟩ | ⟨i',ei,o⟩
    · left
      refine ⟨i0,?_⟩
      have sm := start_mod x a0 h8 m l
      have ge : (J0 a0+i+2)%3 = (J0 a0+2)%3 := by rw [i0]
      rw [ge] at hq gl
      generalize (J0 a0+2)%3 = g at hq gl sm
      rcases sm with z | ⟨r,_⟩ | ⟨r,h⟩
      · exfalso; omega
      · exfalso; omega
      · exact h
    · right
      refine ⟨i',ei,?_⟩
      have om := own_mod x a0 h8 i' m o
      have ge : (J0 a0+i+2)%3 = (J0 a0+i')%3 := by omega
      rw [ge] at hq gl
      generalize (J0 a0+i')%3 = g at hq gl om
      rcases om with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,h⟩ | ⟨r,_⟩
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exact h
      · exfalso; omega
  · exfalso
    have pa : 2^a % 384 = ech (J0 a0+i+1) := by
      rw [pow_mod a (by omega),ea]
    have ec' := ech_cases (J0 a0+i+1)
    rcases src with ⟨i0,l,_⟩ | ⟨i',ei,o⟩
    · have sm := start_mod x a0 h8 m l
      have gl' : (J0 a0+2)%3 < 3 := Nat.mod_lt _ (by decide)
      generalize (J0 a0+2)%3 = g' at sm gl'
      generalize (J0 a0+i+2)%3 = g at hq gl
      rcases sm with z | ⟨r,_⟩ | ⟨r,_⟩ <;> omega
    · have om := own_mod x a0 h8 i' m o
      have gl' : (J0 a0+i')%3 < 3 := Nat.mod_lt _ (by decide)
      generalize (J0 a0+i')%3 = g' at om gl'
      generalize (J0 a0+i+2)%3 = g at hq gl
      rcases om with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ <;> omega

omit h8 fit in
theorem zn_N (i : Nat) : (zn a0 (i+1)).N = (zn a0 i).N+p2 (zn a0 i)+1 := rfl

set_option maxHeartbeats 2000000 in
/-- The first sample of a zone is the bit of the parked word. -/
theorem hear_parked (i j : Nat) (jl : 1536*j ≤ dly (zn a0 i).J) :
    hear x a0 ((zn a0 i).t2+12+3*((J0 a0+i+2)%3)+384*j) =
      (alive x (zn a0 i).N && wbit x (zn a0 i).N j) := by
  have g := good_zn a0 h8 i
  have big := dly_big _ g.big
  have to := t_order a0 h8 i
  have glo := g.lo
  have gres := g.res
  have sp := span g 0 (dly (zn a0 i).J) (by omega) (by omega)
  have e0 : mk (zn a0 i) 0 = (zn a0 i).t2+yy (zn a0 i).J := by unfold mk; omega
  have yr := yy_range (zn a0 i).J
  have t2e := t2_eq a0 h8 i
  have gl : (J0 a0+i+2)%3 < 3 := Nat.mod_lt _ (by decide)
  have zq : InZone (J0 a0+i) ((zn a0 i).t2+12+3*((J0 a0+i+2)%3)+384*j) := by
    rw [←zn_J]; unfold InZone; omega
  rw [zn_J] at gres
  have ec := ech_cases (J0 a0+i)
  have r1 : ((zn a0 i).t2+12+3*((J0 a0+i+2)%3)+384*j) % 384 =
      (18+3*((J0 a0+i+2)%3)+ech (J0 a0+i)) % 384 := by omega
  have only : ∀ m a, WP x a0 m → (zn a0 i).t2+12+3*((J0 a0+i+2)%3)+384*j = m+2^a →
      m+2^(J0 a0+i-1) = (zn a0 i).t2+12+3*((J0 a0+i+2)%3)+384*j ∧
      alive x (zn a0 i).N = true ∧ wbit x (zn a0 i).N j = true := by
    intro m a w e
    obtain ⟨ea,src⟩ := parked_src x a0 h8 fit i _ m a zq r1 w e
    have : a = J0 a0+i-1 := by omega
    subst this
    refine ⟨e.symm,?_⟩
    rcases src with ⟨i0,j',wb,em⟩ | ⟨i',ei,k,j',ke,kl,al,wb,em⟩
    · subst i0
      have : j' = j := by
        change (zn a0 0).t2 = u2 a0+2^(J0 a0+0-1) at t2e
        omega
      subst this
      exact ⟨rfl,wb⟩
    · subst ei
      have g' := good_zn a0 h8 i'
      have near := bit_near x a0 h8 i' k j' kl fit wb
      have pr := p_range (zn a0 i')
      have b2 := mk_big g' (p2 (zn a0 i'))
      have ep : per (zn a0 i') = dly (zn a0 i').J+1600 := rfl
      have epu : pul (zn a0 i') (p2 (zn a0 i')) =
          mk (zn a0 i') (p2 (zn a0 i'))-3-3*((zn a0 i').J%3) := rfl
      change (zn a0 (i'+1)).t2 = pul (zn a0 i') (p2 (zn a0 i'))+2^(J0 a0+(i'+1)-1) at t2e
      have dn := dly_next _ g'.big
      have dJ : (zn a0 (i'+1)).J = (zn a0 i').J+1 := rfl
      rw [dJ] at jl big
      have d4 : dly ((zn a0 i').J+1) ≤ 4*dly (zn a0 i').J := by rw [dn]; split <;> omega
      rw [zn_J] at epu
      have gg : (J0 a0+(i'+1)+2)%3 = (J0 a0+i')%3 := by omega
      rw [gg] at e
      have gvl : (J0 a0+i')%3 < 3 := Nat.mod_lt _ (by decide)
      clear r1 zq gl ec gres gg
      generalize (J0 a0+i')%3 = gv at e epu gvl
      have ek : k = p2 (zn a0 i') := by
        rcases Nat.lt_or_ge k (p2 (zn a0 i')) with lt | ge
        · exfalso
          have := mk_lt (zn a0 i') (show k+1 < p2 (zn a0 i')+1 by omega)
          have := mk_succ (zn a0 i') k
          have := mk_mono (zn a0 i') (show k+1 ≤ p2 (zn a0 i') by omega)
          omega
        · omega
      subst ek
      have : j' = j := by omega
      subst this
      exact ⟨al,wb⟩
  cases hb : (alive x (zn a0 i).N && wbit x (zn a0 i).N j) with
  | false =>
    apply hear_none
    intro m a w e
    obtain ⟨_,al,wb⟩ := only m a w e
    simp [al,wb] at hb
  | true =>
    rw [Bool.and_eq_true] at hb
    have src : ∃ m0, WP x a0 m0 ∧
        (zn a0 i).t2+12+3*((J0 a0+i+2)%3)+384*j = m0+2^(J0 a0+i-1) := by
      cases i with
      | zero =>
        change (zn a0 0).t2 = u2 a0+2^(J0 a0+0-1) at t2e
        exact ⟨u2 a0+12+3*((J0 a0+2)%3)+384*j,.inl (.inr (.inr (.inr ⟨j,hb.2,rfl⟩))),by omega⟩
      | succ i' =>
        have g' := good_zn a0 h8 i'
        have b2 := mk_big g' (p2 (zn a0 i'))
        have epu : pul (zn a0 i') (p2 (zn a0 i')) =
            mk (zn a0 i') (p2 (zn a0 i'))-3-3*((zn a0 i').J%3) := rfl
        change (zn a0 (i'+1)).t2 = pul (zn a0 i') (p2 (zn a0 i'))+2^(J0 a0+(i'+1)-1) at t2e
        rw [zn_J] at epu
        have gg : (J0 a0+(i'+1)+2)%3 = (J0 a0+i')%3 := by omega
        rw [gg]
        refine ⟨mk (zn a0 i') (p2 (zn a0 i'))+9+384*j,
          .inr ⟨i',.inr (.inr ⟨p2 (zn a0 i'),Nat.le_refl _,hb.1,.inr (.inr ⟨j,hb.2,rfl⟩)⟩)⟩,?_⟩
        have gvl : (J0 a0+i')%3 < 3 := Nat.mod_lt _ (by decide)
        generalize (J0 a0+i')%3 = gv at epu gvl ⊢
        omega
    obtain ⟨m0,w0,e0'⟩ := src
    exact hear_one x a0 _ m0 _ w0 e0' (fun m a w e => by
      have := (only m a w e).1
      omega)

#print axioms data_src
#print axioms hear_data
#print axioms parked_src
#print axioms hear_parked
end
end CA.Echo.Zone
