import ZoneClosed

/-! # The zone controller: the slot-level theorem

Generations are numbered by the frame they read. The run of the controller
is followed frame by frame; the results are the fixed point, the closed
loop, admissibility, and the slot of the alarm with its bound. -/
namespace CA.Echo.Zone
open CA.Echo.Port Stream15
open Rule54Lean SourceMachine

section
variable (x : Frame) (a0 : Nat)

/-- Zone and generation in which frame `n` is read. -/
def loc : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    if (loc n).2 < p2 (zn a0 (loc n).1) then ((loc n).1,(loc n).2+1) else ((loc n).1+1,0)

/-- The slot in which frame `n` is taken up. -/
def hsn (n : Nat) : Nat := hs a0 (loc a0 n).1 (loc a0 n).2

omit x in
theorem loc_succ (n : Nat) : loc a0 (n+1) =
    if (loc a0 n).2 < p2 (zn a0 (loc a0 n).1) then ((loc a0 n).1,(loc a0 n).2+1)
    else ((loc a0 n).1+1,0) := rfl

omit x in
theorem loc_ok (n : Nat) : (loc a0 n).2 ≤ p2 (zn a0 (loc a0 n).1) ∧
    (zn a0 (loc a0 n).1).N+(loc a0 n).2 = n := by
  induction n with
  | zero => exact ⟨Nat.zero_le _,rfl⟩
  | succ n ih =>
    rw [loc_succ]
    split
    · exact ⟨by simp only; omega,by simp only; omega⟩
    · refine ⟨Nat.zero_le _,?_⟩
      show (zn a0 ((loc a0 n).1+1)).N+0 = n+1
      have := zn_N a0 (loc a0 n).1
      omega

omit x in
/-- Every generation of every zone is the place of one frame. -/
theorem loc_at (i : Nat) : ∀ k, k ≤ p2 (zn a0 i) → loc a0 ((zn a0 i).N+k) = (i,k) := by
  induction i with
  | zero =>
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro kl
      have e := ih (by omega)
      rw [show (zn a0 0).N+(k+1) = ((zn a0 0).N+k)+1 by omega,loc_succ,e,if_pos (by simp only; omega)]
  | succ i ihi =>
    intro k
    induction k with
    | zero =>
      intro _
      have e := ihi (p2 (zn a0 i)) (Nat.le_refl _)
      rw [Nat.add_zero,zn_N,loc_succ,e,if_neg (by simp only; omega)]
    | succ k ih =>
      intro kl
      have e := ih (by omega)
      rw [show (zn a0 (i+1)).N+(k+1) = ((zn a0 (i+1)).N+k)+1 by omega,loc_succ,e,
        if_pos (by simp only; omega)]

omit x in
theorem hsn_succ (n : Nat) : hsn a0 (n+1) = nx a0 (loc a0 n).1 (loc a0 n).2 := by
  unfold hsn nx
  rw [loc_succ]
  split <;> rfl

variable (h8 : 8 ≤ a0)
include h8

omit x in
theorem hs_lt_nx (i k : Nat) (kl : k ≤ p2 (zn a0 i)) :
    hs a0 i k < her (zn a0 i) k ∧ her (zn a0 i) k ≤ nx a0 i k ∧
    (k = p2 (zn a0 i) → nx a0 i k = (zn a0 (i+1)).t2 ∧
      her (zn a0 i) k < 2^(J0 a0+(i+1)) ∧ 2^(J0 a0+(i+1)) < tim (J0 a0+(i+1)) ∧
      tim (J0 a0+(i+1)) < (zn a0 (i+1)).t1 ∧
      (zn a0 (i+1)).t1+xlag (J0 a0+(i+1)) < (zn a0 (i+1)).t2) := by
  have ho := hs_order a0 h8 i k kl
  have g := good_zn a0 h8 i
  have g' := good_zn a0 h8 (i+1)
  have eh : her (zn a0 i) k = mk (zn a0 i) k+dly (zn a0 i).J := rfl
  have sp2 := span g k (dly (zn a0 i).J) (by omega) (by omega)
  have s2 : 2^(J0 a0+(i+1)) = 2*2^(J0 a0+i) := by
    rw [show J0 a0+(i+1) = (J0 a0+i)+1 by omega,Nat.pow_succ]; omega
  have e2 : 2^(zn a0 i).J = 2^(J0 a0+i) := by rw [zn_J]
  have glo' := g'.lo
  have to' := t_order a0 h8 (i+1)
  have sp' := g'.sp
  have big' : 2^25 ≤ dly (J0 a0+(i+1)) := by
    have := dly_big _ g'.big
    rwa [zn_J] at this
  have yr' := yy_range (J0 a0+(i+1))
  have l : lag = 1600 := rfl
  have kr := kap_range (J0 a0+(i+1))
  have et : tim (J0 a0+(i+1)) = 2^(J0 a0+(i+1))+kap (J0 a0+(i+1)) := rfl
  have p33 : 2^33 ≤ 2^(J0 a0+i) := Nat.pow_le_pow_right (by decide) (by unfold J0; omega)
  rw [zn_J] at glo' sp'
  have far : her (zn a0 i) k ≤ (zn a0 (i+1)).t2 := by omega
  refine ⟨by omega,?_,fun e => ⟨?_,by omega,by omega,by omega,by omega⟩⟩
  · unfold nx; split
    · exact Nat.le_refl _
    · exact far
  · unfold nx; rw [if_neg (by omega)]

omit x in
theorem hsn_lt (n : Nat) : hsn a0 n < hsn a0 (n+1) := by
  rw [hsn_succ]
  have := hs_lt_nx a0 h8 _ _ (loc_ok a0 n).1
  unfold hsn; omega

omit x in
theorem hsn_mono {m n : Nat} (h : m ≤ n) : hsn a0 m ≤ hsn a0 n := by
  induction n with
  | zero => rw [show m = 0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : m = n+1
    · rw [e]; exact Nat.le_refl _
    · have := ih (by omega); have := hsn_lt a0 h8 n; omega

omit x in
theorem hsn_ge (n : Nat) : n ≤ hsn a0 n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have := hsn_lt a0 h8 n; omega

omit x in
/-- Every slot from the first generation on lies in the window of one frame. -/
theorem locate (q : Nat) (h : hsn a0 0 ≤ q) : ∃ n, hsn a0 n ≤ q ∧ q < hsn a0 (n+1) := by
  have key : ∀ k, q < hsn a0 k → ∃ n, hsn a0 n ≤ q ∧ q < hsn a0 (n+1) := by
    intro k
    induction k with
    | zero => intro l; omega
    | succ k ih =>
      intro l
      by_cases e : q < hsn a0 k
      · exact ih e
      · exact ⟨k,by omega,l⟩
  exact key (q+1) (by have := hsn_ge a0 h8 (q+1); omega)

#print axioms loc_at
#print axioms locate
end

/-! ### The writes of the controller, frame by frame -/

section
variable (x : Frame) (a0 : Nat)

/-- The writes of the controller: the pulse and the dummy marker of the
first zone, and the writes of every generation whose frame has a move. -/
def CW (q : Nat) : Prop :=
  (q = tim (J0 a0) ∨ q = (zn a0 0).t1+xlag (J0 a0)) ∨
  ∃ n, Board.running x (n+1) = true ∧ Seg x a0 (loc a0 n).1 (loc a0 n).2 q

/-- The prescribed stream is the start together with the writes of the
controller. -/
theorem wp_split (q : Nat) : WP x a0 q ↔ LW x a0 q ∨ CW x a0 q := by
  constructor
  · rintro (l | ⟨i,zw⟩)
    · exact .inl l
    · right
      rcases zw with ⟨al,e⟩ | ⟨al,e⟩ | ⟨k,kl,al,h⟩
      · cases i with
        | zero => exact .inl (.inl e)
        | succ i =>
          refine .inr ⟨(zn a0 i).N+p2 (zn a0 i),by rw [←zn_N]; exact al,?_⟩
          rw [loc_at a0 i _ (Nat.le_refl _)]
          rw [zn_J] at e
          exact .inr (.inr (.inr ⟨rfl,.inl e⟩))
      · cases i with
        | zero => exact .inl (.inr e)
        | succ i =>
          refine .inr ⟨(zn a0 i).N+p2 (zn a0 i),by rw [←zn_N]; exact al,?_⟩
          rw [loc_at a0 i _ (Nat.le_refl _)]
          rw [zn_J] at e
          exact .inr (.inr (.inr ⟨rfl,.inr e⟩))
      · refine .inr ⟨(zn a0 i).N+k,al,?_⟩
        rw [loc_at a0 i k kl]
        rcases h with e | ⟨p,e⟩ | ⟨j,b,e⟩
        · exact .inl e
        · exact .inr (.inl ⟨p,e⟩)
        · exact .inr (.inr (.inl ⟨j,b,e⟩))
  · rintro (l | st | ⟨n,run,sg⟩)
    · exact .inl l
    · rcases st with e | e
      · exact .inr ⟨0,.inl ⟨rfl,e⟩⟩
      · exact .inr ⟨0,.inr (.inl ⟨rfl,e⟩)⟩
    · obtain ⟨kl,en⟩ := loc_ok a0 n
      have al : alive x ((zn a0 (loc a0 n).1).N+(loc a0 n).2+1) = true := by rw [en]; exact run
      rcases sg with e | ⟨p,e⟩ | ⟨j,b,e⟩ | ⟨ek,t⟩
      · exact .inr ⟨_,.inr (.inr ⟨_,kl,al,.inl e⟩)⟩
      · exact .inr ⟨_,.inr (.inr ⟨_,kl,al,.inr (.inl ⟨p,e⟩)⟩)⟩
      · exact .inr ⟨_,.inr (.inr ⟨_,kl,al,.inr (.inr ⟨j,b,e⟩)⟩)⟩
      · have al' : alive x (zn a0 ((loc a0 n).1+1)).N = true := by
          rw [zn_N,←ek]; exact al
        rcases t with e | e
        · exact .inr ⟨(loc a0 n).1+1,.inl ⟨al',by rw [zn_J]; exact e⟩⟩
        · exact .inr ⟨(loc a0 n).1+1,.inr (.inl ⟨al',by rw [zn_J]; exact e⟩)⟩

theorem first_stop (n : Nat) (h : Board.running x (n+1) = false) :
    ∃ m, m ≤ n ∧ Board.running x m = true ∧ (advance (frame x m)).isSome = false := by
  induction n with
  | zero =>
    refine ⟨0,Nat.le_refl _,rfl,?_⟩
    rw [Board.running] at h
    exact h
  | succ n ih =>
    cases r : Board.running x (n+1) with
    | true =>
      rw [Board.running,r] at h
      exact ⟨n+1,Nat.le_refl _,r,h⟩
    | false =>
      obtain ⟨m,le,a,b⟩ := ih r
      exact ⟨m,by omega,a,b⟩

variable (h8 : 8 ≤ a0) (fit : 8192*(x.row.length+2) ≤ dly (J0 a0))
include h8 fit

/-- Every write of a generation lies strictly inside its window. -/
theorem seg_window (i k q : Nat) (kl : k ≤ p2 (zn a0 i)) (sg : Seg x a0 i k q) :
    hs a0 i k < q ∧ q < nx a0 i k := by
  obtain ⟨h1,h2,h3⟩ := hs_lt_nx a0 h8 i k kl
  have ho := hs_order a0 h8 i k kl
  have g := good_zn a0 h8 i
  have mb := mk_big g k
  have ep : pul (zn a0 i) k = mk (zn a0 i) k-3-3*((zn a0 i).J%3) := rfl
  have eh : her (zn a0 i) k = mk (zn a0 i) k+dly (zn a0 i).J := rfl
  have big := dly_big _ g.big
  rcases sg with e | ⟨_,e⟩ | ⟨j,b,e⟩ | ⟨e,t⟩
  · omega
  · omega
  · have := bit_near x a0 h8 i k j kl fit b; omega
  · obtain ⟨n1,n2,n3,n4,n5⟩ := h3 e
    rcases t with t | t <;> omega

/-- The device up to the frame `n`, when all earlier frames had a move. The
write of a slot is decided in the slot before, so the writes of frame `m`
are those of the slots after `hsn m` up to `hsn (m+1)`. -/
theorem reach (pos : 0 < x.row.length) (n : Nat) (run : Board.running x n = true) :
    AtR x a0 (loc a0 n).1 (loc a0 n).2 ∧
    ∀ m, m < n → ∀ q, hsn a0 m ≤ q → q < hsn a0 (m+1) →
      (wout (s0 x a0) (E0 a0-1) (rd x a0) (q+1) = true ↔
        Seg x a0 (loc a0 m).1 (loc a0 m).2 (q+1)) ∧
      aout (s0 x a0) (E0 a0-1) (rd x a0) q = false := by
  induction n with
  | zero => exact ⟨(start_run x a0 h8 fit).1,fun m h => by omega⟩
  | succ n ih =>
    have r := run
    rw [Board.running,Bool.and_eq_true] at r
    obtain ⟨ar,outs⟩ := ih r.1
    obtain ⟨kl,en⟩ := loc_ok a0 n
    have adv : (advance (frame x ((zn a0 (loc a0 n).1).N+(loc a0 n).2))).isSome = true := by
      rw [en]; exact r.2
    by_cases c : (loc a0 n).2 < p2 (zn a0 (loc a0 n).1)
    · obtain ⟨ar',o'⟩ := gen_mid x a0 h8 fit _ _ ar c pos adv
      have ls : loc a0 (n+1) = ((loc a0 n).1,(loc a0 n).2+1) := by rw [loc_succ,if_pos c]
      have hn : hsn a0 (n+1) = her (zn a0 (loc a0 n).1) (loc a0 n).2 := by
        rw [hsn_succ]; unfold nx; rw [if_pos c]
      refine ⟨by rw [ls]; exact ar',fun m h q l u => ?_⟩
      by_cases e : m = n
      · subst e; rw [hn] at u; exact o' q l u
      · exact outs m (by omega) q l u
    · have ek : (loc a0 n).2 = p2 (zn a0 (loc a0 n).1) := by omega
      have ls : loc a0 (n+1) = ((loc a0 n).1+1,0) := by rw [loc_succ,if_neg c]
      have hn : hsn a0 (n+1) = (zn a0 ((loc a0 n).1+1)).t2 := by
        rw [hsn_succ]; unfold nx; rw [if_neg c]
      rw [ek] at ar adv
      obtain ⟨ar',o'⟩ := gen_last x a0 h8 fit _ ar pos adv
      refine ⟨by rw [ls]; exact ar',fun m h q l u => ?_⟩
      by_cases e : m = n
      · subst e
        rw [hn] at u
        have l' : hs a0 (loc a0 m).1 (p2 (zn a0 (loc a0 m).1)) ≤ q := by rw [←ek]; exact l
        have := o' q l' u
        rw [←ek] at this
        exact this
      · exact outs m (by omega) q l u

omit fit in
theorem start_window (q : Nat) (st : q = tim (J0 a0) ∨ q = (zn a0 0).t1+xlag (J0 a0)) :
    E0 a0 ≤ q ∧ q < hsn a0 0 := by
  have h0 : hsn a0 0 = (zn a0 0).t2 := rfl
  have g := good_zn a0 h8 0
  have glo := g.lo
  have sp := g.sp
  have big := dly_big _ g.big
  have yr := yy_range (zn a0 0).J
  have zj : (zn a0 0).J = J0 a0 := rfl
  rw [zj] at glo sp big yr
  have l : lag = 1600 := rfl
  have kr := kap_range (J0 a0)
  have et : tim (J0 a0) = 2^(J0 a0)+kap (J0 a0) := rfl
  have p33 : 2^33 ≤ 2^(J0 a0) := Nat.pow_le_pow_right (by decide) (by unfold J0; omega)
  unfold E0
  rcases st with e | e <;> omega

/-- The fixed point, write by write: fed with the replies of the port to
the prescribed stream, the device writes in slot `q` exactly when the
schedule says so. -/
theorem wout_iff (pos : 0 < x.row.length) (q : Nat) :
    wout (s0 x a0) (E0 a0-1) (rd x a0) q = true ↔ CW x a0 q := by
  have genw : ∀ n s, Seg x a0 (loc a0 n).1 (loc a0 n).2 s →
      hsn a0 n < s ∧ s < hsn a0 (n+1) := by
    intro n s sg
    have := seg_window x a0 h8 fit _ _ s (loc_ok a0 n).1 sg
    rw [hsn_succ]; exact this
  have e0 := start_window a0 h8
  have h0 : hsn a0 0 = (zn a0 0).t2 := rfl
  cases q with
  | zero =>
    constructor
    · intro h; exact absurd h Bool.false_ne_true
    · intro h
      exfalso
      rcases h with st | ⟨n,_,sg⟩
      · have := e0 0 st
        have : 2^1 ≤ 2^(J0 a0) := Nat.pow_le_pow_right (by decide) (by unfold J0; omega)
        unfold E0 at *; omega
      · have := genw n 0 sg; omega
  | succ s =>
    rcases Nat.lt_or_ge s (hsn a0 0) with pre | post
    · rw [((start_run x a0 h8 fit).2 s pre).1]
      constructor
      · exact fun h => .inl h
      · rintro (st | ⟨n,_,sg⟩)
        · exact st
        · exfalso
          have := genw n _ sg
          have := hsn_mono a0 h8 (Nat.zero_le n)
          omega
    · obtain ⟨n,l,u⟩ := locate a0 h8 s post
      cases rn : Board.running x (n+1) with
      | true =>
        rw [((reach x a0 h8 fit pos (n+1) rn).2 n (Nat.lt_succ_self n) s l u).1]
        constructor
        · exact fun sg => .inr ⟨n,rn,sg⟩
        · rintro (st | ⟨n',_,sg⟩)
          · exfalso; have := e0 _ st; omega
          · have w := genw n' _ sg
            have : n' = n := by
              rcases Nat.lt_trichotomy n' n with a | a | a
              · exfalso; have := hsn_mono a0 h8 (show n'+1 ≤ n by omega); omega
              · exact a
              · exfalso; have := hsn_mono a0 h8 (show n+1 ≤ n' by omega); omega
            subst this; exact sg
      | false =>
        obtain ⟨m,le,rm,dead⟩ := first_stop x n rn
        obtain ⟨ar,_⟩ := reach x a0 h8 fit pos m rm
        have eN := (loc_ok a0 m).2
        have halt := gen_halt x a0 h8 fit _ _ ar (by rw [eN]; exact dead)
        have hm : hsn a0 m ≤ s := by have := hsn_mono a0 h8 le; omega
        rw [halt.2.2 s hm]
        refine ⟨fun h => absurd h Bool.false_ne_true,fun h => ?_⟩
        exfalso
        rcases h with st | ⟨n',rn',sg⟩
        · have := e0 _ st; omega
        · have w := genw n' _ sg
          have : n'+1 ≤ m := by
            apply Classical.byContradiction
            intro c
            have on : Board.running x (m+1) = true :=
              alive_down x (show m+1 ≤ n'+1 by omega) rn'
            rw [Board.running,rm,dead] at on
            contradiction
          have := hsn_mono a0 h8 this
          omega

/-- The controller and the start together write the prescribed stream. -/
theorem feedback (pos : 0 < x.row.length) (q : Nat) :
    (LW x a0 q ∨ wout (s0 x a0) (E0 a0-1) (rd x a0) q = true) ↔ wr x a0 q = true := by
  rw [wr_iff,wp_split,wout_iff x a0 h8 fit pos]

omit h8 fit in
theorem history_congr (W W' : Stream) (q : Nat) (h : ∀ m, m < q → W m = W' m) :
    history W q = history W' q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [history,history,h q (Nat.lt_succ_self q),ih (fun m l => h m (by omega))]

omit h8 fit in
theorem run_congr (s : Dev) (e : Nat) (r r' : Nat → Bool) (q : Nat)
    (h : ∀ m, m < q → r m = r' m) : runDev s e r q = runDev s e r' q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [runDev,runDev,ih (fun m l => h m (by omega)),h q (Nat.lt_succ_self q)]

/-- The closed loop. If a write stream consists of the start and of what
the device writes when it receives the replies of the port to that same
stream, then it is the prescribed stream. -/
theorem closed_loop (pos : 0 < x.row.length) (W : Stream)
    (loop : ∀ q, W q = true ↔
      (LW x a0 q ∨ wout (s0 x a0) (E0 a0-1) (Port.reply W qry) q = true)) :
    ∀ q, W q = wr x a0 q := by
  have key : ∀ q, ∀ m, m < q → W m = wr x a0 m := by
    intro q
    induction q with
    | zero => intro m h; omega
    | succ q ih =>
      intro m h
      by_cases e : m = q
      · subst e
        have rep : ∀ j, j < m → Port.reply W qry j = rd x a0 j := by
          intro j lt
          unfold rd Port.reply
          rw [history_congr W (wr x a0) j (fun i l => ih i (by omega))]
        have wo : wout (s0 x a0) (E0 a0-1) (Port.reply W qry) m =
            wout (s0 x a0) (E0 a0-1) (rd x a0) m := by
          unfold wout
          rw [run_congr _ _ _ (rd x a0) m rep]
        apply Bool.eq_iff_iff.mpr
        rw [loop m,wo,feedback x a0 h8 fit pos m]
      · exact ih m (by omega)
  exact fun q => key (q+1) q (Nat.lt_succ_self q)

omit fit in
/-- Every write is admissible: no write slot is queried, and all writes are
in slots divisible by three. -/
theorem admissible : Allowed (wr x a0) qry := by
  refine ⟨rfl,fun h hh => ?_⟩
  have m3 := write_mod3 x a0 h8 h ((wr_iff x a0 h).mp hh)
  refine ⟨by unfold qry; exact decide_eq_false (by omega),fun m _ hm => ?_⟩
  have := write_mod3 x a0 h8 m ((wr_iff x a0 m).mp hm)
  omega

omit fit in
/-- On the memory diagonal of rules 453 and 461 the sampled replies are the
replies of the echo law. -/
theorem physical (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k) (size : 32 ≤ 2^k)
    (s : Int) (hs4 : s % 4 = 0) (xl : 1-(↑(2^k : Nat) : Int) < s-16)
    (xr : s+16 < (↑(2^k : Nat) : Int)) (q : Nat) (hq : 0 < q) :
    result r k s (wr x a0) qry q = rd x a0 q :=
  sampledGap r hr k hk size _ _ (admissible x a0 h8).gap s hs4 xl xr q hq

/-- The alarm is raised once, in the slot where the frame without a move is
taken up. -/
theorem alarm_iff (pos : 0 < x.row.length) (q : Nat) :
    aout (s0 x a0) (E0 a0-1) (rd x a0) q = true ↔
      ∃ m, Board.running x m = true ∧ advance (frame x m) = none ∧ q = hsn a0 m := by
  constructor
  · intro on
    rcases Nat.lt_or_ge q (hsn a0 0) with pre | post
    · rw [((start_run x a0 h8 fit).2 q pre).2] at on; contradiction
    · obtain ⟨n,l,u⟩ := locate a0 h8 q post
      cases rn : Board.running x (n+1) with
      | true =>
        rw [((reach x a0 h8 fit pos (n+1) rn).2 n (Nat.lt_succ_self n) q l u).2] at on
        contradiction
      | false =>
        obtain ⟨m,le,rm,dead⟩ := first_stop x n rn
        obtain ⟨ar,_⟩ := reach x a0 h8 fit pos m rm
        have eN := (loc_ok a0 m).2
        have halt := gen_halt x a0 h8 fit _ _ ar (by rw [eN]; exact dead)
        have hm : hsn a0 m ≤ q := by have := hsn_mono a0 h8 le; omega
        rcases Nat.eq_or_lt_of_le hm with e | lt
        · refine ⟨m,rm,?_,e.symm⟩
          cases ad : advance (frame x m) with
          | none => rfl
          | some y => rw [ad] at dead; contradiction
        · rw [halt.2.1 q lt] at on; contradiction
  · rintro ⟨m,rm,dead,rfl⟩
    obtain ⟨ar,_⟩ := reach x a0 h8 fit pos m rm
    have eN := (loc_ok a0 m).2
    exact (gen_halt x a0 h8 fit _ _ ar (by rw [eN,dead]; rfl)).1

/-- The alarm is raised if and only if the interpreter halts. -/
theorem detects (pos : 0 < x.row.length) :
    (∃ k, Tag.StopsIn advance k x) ↔ ∃ q, aout (s0 x a0) (E0 a0-1) (rd x a0) q = true := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨rm,dead⟩ := (Board.stops_iff x m).mp h
    exact ⟨_,(alarm_iff x a0 h8 fit pos _).mpr ⟨m,rm,dead,rfl⟩⟩
  · rintro ⟨q,h⟩
    obtain ⟨m,rm,dead,_⟩ := (alarm_iff x a0 h8 fit pos q).mp h
    exact ⟨m,(Board.stops_iff x m).mpr ⟨rm,dead⟩⟩

/-! ### The slot of the alarm is quadratic in the number of moves -/

omit x fit in
/-- A zone performs at least a sixteenth of `rr` generations. -/
theorem grow (i : Nat) : rr (zn a0 i).J ≤ 16*(zn a0 (i+1)).N := by
  have g := good_zn a0 h8 i
  have ks := k0_spec g
  have pr := p_range (zn a0 i)
  have hs0 := her0_stp g
  have ghi := g.hi
  have gb := g.big
  have big := dly_big _ g.big
  have ps := pow_split (zn a0 i).J g.big
  have half := pow_half (zn a0 i).J (by omega)
  have yr := yy_range (zn a0 i).J
  have ek : k0 (zn a0 i) = (stp (zn a0 i).J-her (zn a0 i) 0)/per (zn a0 i)+1 := rfl
  have ep : per (zn a0 i) = dly (zn a0 i).J+1600 := rfl
  have es : stp (zn a0 i).J = 2^(zn a0 i).J+kap (zn a0 i).J+2^((zn a0 i).J-1) := rfl
  have eh : her (zn a0 i) 0 = mk (zn a0 i) 0+dly (zn a0 i).J := rfl
  have e0 : mk (zn a0 i) 0 = (zn a0 i).t2+yy (zn a0 i).J := by unfold mk; omega
  have db := div_bracket (stp (zn a0 i).J-her (zn a0 i) 0) (per (zn a0 i)) (by omega)
  -- the first late generation times the period exceeds the time to the stop echo
  have up : stp (zn a0 i).J-her (zn a0 i) 0 < k0 (zn a0 i)*per (zn a0 i) := by
    rw [ek,Nat.succ_mul]; exact db.2
  have kp : k0 (zn a0 i)*per (zn a0 i) ≤ 2*(k0 (zn a0 i)*dly (zn a0 i).J) := by
    rw [ep,Nat.mul_add]
    have := Nat.mul_le_mul_left (k0 (zn a0 i)) (show 1600 ≤ dly (zn a0 i).J by omega)
    omega
  have e1 : dly (zn a0 i).J*(8*k0 (zn a0 i)+33) =
      8*(k0 (zn a0 i)*dly (zn a0 i).J)+33*dly (zn a0 i).J := by
    rw [Nat.mul_add,Nat.mul_comm (dly (zn a0 i).J) (8*k0 (zn a0 i)),Nat.mul_assoc,
      Nat.mul_comm (dly (zn a0 i).J) 33]
  have lt : dly (zn a0 i).J*rr (zn a0 i).J < dly (zn a0 i).J*(8*k0 (zn a0 i)+33) := by
    rw [e1]; omega
  have := Nat.lt_of_mul_lt_mul_left lt
  have := zn_N a0 i
  omega

omit x fit in
/-- Every start slot of zone `i` is below the next clock echo, and from the
second zone on the clock period is at most `2^25` times the square of the
number of frames read before the zone. -/
theorem zone_size (i : Nat) :
    (∀ k, k ≤ p2 (zn a0 i) → hs a0 i k < 2^(J0 a0+i+1)) ∧
    2^(J0 a0+(i+1)) ≤ 2^26*((zn a0 (i+1)).N*(zn a0 (i+1)).N) := by
  have g := good_zn a0 h8 i
  constructor
  · intro k kl
    have h := hs_lt_nx a0 h8 i k kl
    have sp := span g k (dly (zn a0 i).J) (by omega) (by omega)
    have eh : her (zn a0 i) k = mk (zn a0 i) k+dly (zn a0 i).J := rfl
    have e2 : 2^(zn a0 i).J = 2^(J0 a0+i) := by rw [zn_J]
    rw [Nat.pow_succ]; omega
  · have gr := grow a0 h8 i
    have ps := pow_split (zn a0 i).J g.big
    have dr := dly_rr (zn a0 i).J g.big
    have p1 : 1 ≤ 2^(((zn a0 i).J-1)%4) := Nat.two_pow_pos _
    have dle : dly (zn a0 i).J ≤ 131072*rr (zn a0 i).J := by
      have := Nat.mul_le_mul_left (dly (zn a0 i).J) p1
      omega
    have a1 : dly (zn a0 i).J*rr (zn a0 i).J ≤ 131072*rr (zn a0 i).J*rr (zn a0 i).J :=
      Nat.mul_le_mul_right _ dle
    have a2 : rr (zn a0 i).J*rr (zn a0 i).J ≤
        16*(zn a0 (i+1)).N*(16*(zn a0 (i+1)).N) := Nat.mul_le_mul gr gr
    have a3 : 16*(zn a0 (i+1)).N*(16*(zn a0 (i+1)).N) =
        256*((zn a0 (i+1)).N*(zn a0 (i+1)).N) := by
      rw [Nat.mul_assoc,Nat.mul_left_comm (zn a0 (i+1)).N 16,←Nat.mul_assoc]
    have a4 : 131072*rr (zn a0 i).J*rr (zn a0 i).J =
        131072*(rr (zn a0 i).J*rr (zn a0 i).J) := Nat.mul_assoc ..
    have e2 : 2^(zn a0 i).J = 2^(J0 a0+i) := by rw [zn_J]
    rw [show J0 a0+(i+1) = (J0 a0+i)+1 by omega,Nat.pow_succ]
    omega

omit x fit in
/-- The frame `m` is taken up before slot `2^(J0+1) + 2^27 m^2`. -/
theorem halt_bound (m : Nat) : hsn a0 m < 2^(J0 a0+1)+2^27*(m*m) := by
  obtain ⟨kl,en⟩ := loc_ok a0 m
  have zs := (zone_size a0 h8 (loc a0 m).1).1 _ kl
  have pj := Nat.two_pow_pos (J0 a0)
  unfold hsn
  cases hi : (loc a0 m).1 with
  | zero =>
    rw [hi] at zs
    have : 0 ≤ 2^27*(m*m) := Nat.zero_le _
    rw [Nat.add_zero] at zs
    omega
  | succ i =>
    rw [hi] at zs en
    have z2 := (zone_size a0 h8 i).2
    have nm : (zn a0 (i+1)).N ≤ m := by omega
    have sq : (zn a0 (i+1)).N*(zn a0 (i+1)).N ≤ m*m := Nat.mul_le_mul nm nm
    rw [show J0 a0+(i+1)+1 = (J0 a0+(i+1))+1 by omega,Nat.pow_succ] at zs
    omega

#print axioms wp_split
#print axioms seg_window
#print axioms reach
#print axioms feedback
#print axioms closed_loop
#print axioms admissible
#print axioms physical
#print axioms alarm_iff
#print axioms detects
#print axioms halt_bound
end

/-! ### The first zone for a given input, and the theorem in one statement -/

theorem lt_two_pow (n : Nat) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem dly_J0 (a0 : Nat) : dly (J0 a0) = 2^(2*a0+9) := by
  unfold dly dexp J0
  rw [show (4*a0+1-1)/4 = a0 by omega]

/-- A first zone exists whose clock period is quadratic in the length of
the input word. -/
theorem choose_a0 (len : Nat) : ∃ a0, 8 ≤ a0 ∧ 8192*(len+2) ≤ dly (J0 a0) ∧
    2^(J0 a0) ≤ 2^33+8192*((len+2)*(len+2)) := by
  have least : ∀ d a, a = 8+d → 8192*(len+2) ≤ 2^(2*a+9) →
      ∃ a0, 8 ≤ a0 ∧ 8192*(len+2) ≤ 2^(2*a0+9) ∧
        (a0 = 8 ∨ ¬(8192*(len+2) ≤ 2^(2*(a0-1)+9))) := by
    intro d
    induction d with
    | zero => intro a e f; exact ⟨a,by omega,f,.inl (by omega)⟩
    | succ d ih =>
      intro a e f
      by_cases g : 8192*(len+2) ≤ 2^(2*(a-1)+9)
      · exact ih (a-1) (by omega) g
      · exact ⟨a,by omega,f,.inr g⟩
  have top : 8192*(len+2) ≤ 2^(2*(8+len)+9) := by
    have := lt_two_pow (2*len+12)
    rw [show 2*(8+len)+9 = 13+(2*len+12) by omega,Nat.pow_add]
    omega
  obtain ⟨a0,l,f,alt⟩ := least len (8+len) rfl top
  refine ⟨a0,l,by rw [dly_J0]; exact f,?_⟩
  rcases alt with e | small
  · subst e
    have : 0 ≤ 8192*((len+2)*(len+2)) := Nat.zero_le _
    show 2^33 ≤ _
    omega
  · have e7 : 2^(2*(a0-1)+9) = 128*2^(2*a0) := by
      by_cases a8 : a0 = 0
      · omega
      · rw [show 2*(a0-1)+9 = 2*a0+7 by omega,Nat.pow_add]; omega
    have e4 : 2^(J0 a0) = 2*(2^(2*a0)*2^(2*a0)) := by
      unfold J0
      rw [show 4*a0+1 = 2*a0+2*a0+1 by omega,Nat.pow_succ,Nat.pow_add]; omega
    have lt : 2^(2*a0) ≤ 64*(len+2) := by omega
    have sq := Nat.mul_le_mul lt lt
    have e64 : 64*(len+2)*(64*(len+2)) = 4096*((len+2)*(len+2)) := by
      rw [Nat.mul_assoc,Nat.mul_left_comm (len+2) 64,←Nat.mul_assoc]
    omega

/-- **The zone controller at the level of slots.** For every input frame
with a non-empty row and every admissible first zone: all writes of the
prescribed stream are admissible for the port; the controller, fed with the
replies of the port, writes the prescribed stream; the prescribed stream is
the only stream consistent with the controller in closed loop; the alarm is
raised exactly in the slot where the halting frame is taken up; and that
slot is quadratic in the number of moves. -/
theorem zone_controller (x : Frame) (pos : 0 < x.row.length) (a0 : Nat) (h8 : 8 ≤ a0)
    (fit : 8192*(x.row.length+2) ≤ dly (J0 a0)) :
    Allowed (wr x a0) qry ∧
    (∀ q, (LW x a0 q ∨ wout (s0 x a0) (E0 a0-1) (rd x a0) q = true) ↔ wr x a0 q = true) ∧
    (∀ W : Stream, (∀ q, W q = true ↔
        (LW x a0 q ∨ wout (s0 x a0) (E0 a0-1) (Port.reply W qry) q = true)) →
      ∀ q, W q = wr x a0 q) ∧
    (∀ q, aout (s0 x a0) (E0 a0-1) (rd x a0) q = true ↔
      ∃ m, Tag.StopsIn advance m x ∧ q = hsn a0 m) ∧
    (∀ m, hsn a0 m < 2^(J0 a0+1)+2^27*(m*m)) := by
  refine ⟨admissible x a0 h8,feedback x a0 h8 fit pos,closed_loop x a0 h8 fit pos,
    fun q => ?_,halt_bound a0 h8⟩
  rw [alarm_iff x a0 h8 fit pos]
  constructor
  · rintro ⟨m,rm,dead,e⟩
    exact ⟨m,(Board.stops_iff x m).mpr ⟨rm,dead⟩,e⟩
  · rintro ⟨m,st,e⟩
    obtain ⟨rm,dead⟩ := (Board.stops_iff x m).mp st
    exact ⟨m,rm,dead,e⟩

/-- With the first zone chosen for the input, the slot of the alarm after
`m` moves on an input row of length `len` is below
`2^34 + 16384 (len+2)^2 + 2^27 m^2`. -/
theorem zone_controller_bound (x : Frame) :
    ∃ a0, 8 ≤ a0 ∧ 8192*(x.row.length+2) ≤ dly (J0 a0) ∧
      ∀ m, hsn a0 m < 2^34+16384*((x.row.length+2)*(x.row.length+2))+2^27*(m*m) := by
  obtain ⟨a0,h8,fit,small⟩ := choose_a0 x.row.length
  refine ⟨a0,h8,fit,fun m => ?_⟩
  have := halt_bound a0 h8 m
  rw [Nat.pow_succ] at this
  omega

/-- Every sample the interpreter takes is the bit it has to read. -/
theorem clean_samples (x : Frame) (a0 : Nat) (h8 : 8 ≤ a0)
    (fit : 8192*(x.row.length+2) ≤ dly (J0 a0)) (i k j : Nat) (kl : k ≤ p2 (zn a0 i))
    (jl : 1536*j ≤ dly (zn a0 i).J) :
    heard x a0 (hs a0 i k+roff a0 i k+384*j) =
      (alive x ((zn a0 i).N+k) && wbit x ((zn a0 i).N+k) j) :=
  (gen_geom x a0 h8 fit i k kl).2.2.2.2.2.2 j jl

#print axioms choose_a0
#print axioms zone_controller
#print axioms zone_controller_bound
#print axioms clean_samples
end CA.Echo.Zone
