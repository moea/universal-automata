import ZoneChain

/-! # The device in closed loop

The generations are joined into the whole run. The device, fed with the
replies of the port, writes exactly the prescribed stream, and raises its
alarm in the slot where the frame without a move is reached. -/
namespace CA.Echo.Zone
open CA.Echo.Port Stream15
open Rule54Lean Tag SourceMachine
open CA.SerialLine.Logic (Rep)

section
variable (x : Frame) (a0 : Nat)

/-- The writes of the device in generation `k` of zone `i`: the marker, a
park pulse if due, the next word, and after the last generation the pulse
and the dummy marker of the next zone. -/
def Seg (i k q : Nat) : Prop :=
  q = mk (zn a0 i) k ∨ ((k = p1 (zn a0 i) ∨ k = p2 (zn a0 i)) ∧ q = pul (zn a0 i) k) ∨
  (∃ j, wbit x ((zn a0 i).N+k+1) j = true ∧ q = mk (zn a0 i) k+9+384*j) ∨
  (k = p2 (zn a0 i) ∧
    (q = tim (J0 a0+(i+1)) ∨ q = (zn a0 (i+1)).t1+xlag (J0 a0+(i+1))))

/-- The end of a generation: the next herald, or for the last generation
of a zone the second park echo of the next zone. -/
def nx (i k : Nat) : Nat :=
  if k < p2 (zn a0 i) then her (zn a0 i) k else (zn a0 (i+1)).t2

/-- A finished interpreter stays finished while it is not restarted. -/
theorem done_hold (lo hi : Nat) (st : State) (b : Bool)
    (base : Rep (S x a0 lo).d (.done st b) ∧ (S x a0 lo).hold = false ∧
      (S x a0 lo).l2 = false)
    (quiet : ∀ q, lo ≤ q → q < hi → (co x a0 q).2.rst = false) :
    ∀ q, lo ≤ q → q ≤ hi → Rep (S x a0 q).d (.done st b) ∧ (S x a0 q).hold = false ∧
      (S x a0 q).l2 = false := by
  intro q
  induction q with
  | zero => intro l _; rw [show lo = 0 by omega] at base; exact base
  | succ q ih =>
    intro l u
    by_cases e : q+1 = lo
    · rw [e]; exact base
    · obtain ⟨r,h1,h2⟩ := ih (by omega) (by omega)
      obtain ⟨d1,d2,d3⟩ := S_data x a0 q (quiet q (by omega) (by omega))
      have ds := done_step (S x a0 q).d st b (heard x a0 q) r
      rw [d1,d2,d3]
      split
      · exact ⟨ds.1,ds.2,h1⟩
      · exact ⟨r,h1,h2⟩

variable (h8 : 8 ≤ a0) (fit : 8192*(x.row.length+2) ≤ dly (J0 a0))
include h8 fit

set_option maxHeartbeats 1000000 in
/-- A generation that is not the last of its zone. -/
theorem gen_mid (i k : Nat) (ar : AtR x a0 i k) (kl : k < p2 (zn a0 i))
    (pos : 0 < x.row.length)
    (adv : (advance (frame x ((zn a0 i).N+k))).isSome = true) :
    AtR x a0 i (k+1) ∧
    ∀ q, hs a0 i k ≤ q → q < her (zn a0 i) k →
      (wout (s0 x a0) (E0 a0-1) (rd x a0) (q+1) = true ↔ Seg x a0 i k (q+1)) ∧
      aout (s0 x a0) (E0 a0-1) (rd x a0) q = false := by
  obtain ⟨sp,dstart,h1,l1,al0,d0⟩ := fire_live x a0 h8 fit i k ar adv
  have run1 : Board.running x ((zn a0 i).N+k+1) = true := by
    rw [Board.running,ar.run,adv]; rfl
  obtain ⟨outs,act,ph⟩ := ctl_mid x a0 h8 fit i k kl sp run1
  obtain ⟨dw,dc,dl1,dl2⟩ := data_gen x a0 h8 fit i k (by omega) run1 pos ⟨dstart,h1,l1⟩
    (fun q l u => by rw [(outs q l u).1]; rfl) ph
  have ho := hs_order a0 h8 i k (by omega)
  have g := good_zn a0 h8 i
  have mb := mk_big g k
  have ep : pul (zn a0 i) k = mk (zn a0 i) k-3-3*((zn a0 i).J%3) := rfl
  refine ⟨⟨by omega,run1,dc,dl1,dl2,act⟩,fun q l u => ?_⟩
  rw [wout_succ,aout_eq]
  rcases Nat.eq_or_lt_of_le l with e | lt
  · subst e
    rw [d0,ar.l2,al0,Bool.and_false,Bool.or_false]
    refine ⟨⟨fun h => by contradiction,fun h => ?_⟩,rfl⟩
    exfalso
    rcases h with e | ⟨_,e⟩ | ⟨j,_,e⟩ | ⟨e,_⟩ <;> omega
  · obtain ⟨o1,o2⟩ := outs q lt u
    rw [o1,o2]
    refine ⟨?_,rfl⟩
    rw [Bool.or_eq_true,decide_eq_true_eq,dw q lt (by omega)]
    constructor
    · rintro (h | ⟨j,e,b⟩)
      · rcases h with e | ⟨p,e⟩
        · exact .inl e
        · exact .inr (.inl ⟨p,e⟩)
      · exact .inr (.inr (.inl ⟨j,b,e⟩))
    · rintro (e | ⟨p,e⟩ | ⟨j,b,e⟩ | ⟨e,_⟩)
      · exact .inl (.inl e)
      · exact .inl (.inr ⟨p,e⟩)
      · exact .inr ⟨j,e,b⟩
      · omega

set_option maxHeartbeats 2000000 in
/-- The last generation of a zone, up to the start of the next zone. -/
theorem gen_last (i : Nat) (ar : AtR x a0 i (p2 (zn a0 i))) (pos : 0 < x.row.length)
    (adv : (advance (frame x ((zn a0 i).N+p2 (zn a0 i)))).isSome = true) :
    AtR x a0 (i+1) 0 ∧
    ∀ q, hs a0 i (p2 (zn a0 i)) ≤ q → q < (zn a0 (i+1)).t2 →
      (wout (s0 x a0) (E0 a0-1) (rd x a0) (q+1) = true ↔
        Seg x a0 i (p2 (zn a0 i)) (q+1)) ∧
      aout (s0 x a0) (E0 a0-1) (rd x a0) q = false := by
  obtain ⟨sp,dstart,h1,l1,al0,d0⟩ := fire_live x a0 h8 fit i _ ar adv
  have run1 : Board.running x ((zn a0 i).N+p2 (zn a0 i)+1) = true := by
    rw [Board.running,ar.run,adv]; rfl
  obtain ⟨outs,fs,ph⟩ := ctl_last x a0 h8 fit i sp run1
  have ho := hs_order a0 h8 i (p2 (zn a0 i)) (Nat.le_refl _)
  have g := good_zn a0 h8 i
  have g' := good_zn a0 h8 (i+1)
  have mb := mk_big g (p2 (zn a0 i))
  have ep : pul (zn a0 i) (p2 (zn a0 i)) =
      mk (zn a0 i) (p2 (zn a0 i))-3-3*((zn a0 i).J%3) := rfl
  have eh : her (zn a0 i) (p2 (zn a0 i)) = mk (zn a0 i) (p2 (zn a0 i))+dly (zn a0 i).J := rfl
  have sp2 := span g (p2 (zn a0 i)) (dly (zn a0 i).J) (by omega) (by omega)
  have s2 : 2^(J0 a0+(i+1)) = 2*2^(J0 a0+i) := by
    rw [show J0 a0+(i+1) = (J0 a0+i)+1 by omega,Nat.pow_succ]; omega
  have glo' := g'.lo
  have to' := t_order a0 h8 (i+1)
  rw [zn_J] at glo'
  have e2 : 2^(zn a0 i).J = 2^(J0 a0+i) := by rw [zn_J]
  have far : her (zn a0 i) (p2 (zn a0 i)) < (zn a0 (i+1)).t2 := by omega
  have big := dly_big _ g.big
  obtain ⟨dw,dc,dl1,dl2⟩ := data_gen x a0 h8 fit i _ (Nat.le_refl _) run1 pos ⟨dstart,h1,l1⟩
    (fun q l u => by rw [(outs q l (by omega)).1]; rfl) ph
  have dn := done_hold x a0 (her (zn a0 i) (p2 (zn a0 i))) (zn a0 (i+1)).t2 _ _ ⟨dc,dl1,dl2⟩
    (fun q l u => by rw [(outs q (by omega) u).1]; rfl)
  obtain ⟨ec,el1,el2⟩ := dn (zn a0 (i+1)).t2 (by omega) (Nat.le_refl _)
  refine ⟨⟨Nat.zero_le _,?_,?_,el1,el2,fs⟩,fun q l u => ?_⟩
  · show Board.running x ((zn a0 (i+1)).N+0) = true
    rw [zn_N]; exact run1
  · show Rep (S x a0 (zn a0 (i+1)).t2).d (.done (frame x ((zn a0 (i+1)).N+0)).state
      (frame x ((zn a0 (i+1)).N+0)).bit)
    rw [zn_N]; exact ec
  rw [wout_succ,aout_eq]
  have kr := kap_range (J0 a0+(i+1))
  have et : tim (J0 a0+(i+1)) = 2^(J0 a0+(i+1))+kap (J0 a0+(i+1)) := rfl
  rcases Nat.eq_or_lt_of_le l with e | lt
  · subst e
    rw [d0,ar.l2,al0,Bool.and_false,Bool.or_false]
    refine ⟨⟨fun h => by contradiction,fun h => ?_⟩,rfl⟩
    exfalso
    rcases h with e | ⟨_,e⟩ | ⟨j,_,e⟩ | ⟨_,e | e⟩ <;> omega
  · obtain ⟨o1,o2⟩ := outs q lt u
    rw [o1,o2]
    refine ⟨?_,rfl⟩
    rw [Bool.or_eq_true,decide_eq_true_eq]
    -- the decisions of the interpreter, in and after the part with the word
    have dd : ((decide (q % 384 = wpre (S x a0 q).c.g.val (S x a0 q).c.cur) &&
        (S x a0 q).l2) = true) ↔
        ∃ j, q+1 = mk (zn a0 i) (p2 (zn a0 i))+9+384*j ∧
          wbit x ((zn a0 i).N+p2 (zn a0 i)+1) j = true := by
      rcases Nat.lt_or_ge (her (zn a0 i) (p2 (zn a0 i))) q with late | early
      · rw [(dn q (by omega) (by omega)).2.2,Bool.and_false]
        constructor
        · intro h; contradiction
        · rintro ⟨j,e,b⟩
          have := bit_near x a0 h8 i _ j (Nat.le_refl _) fit b
          omega
      · exact dw q lt early
    rw [dd]
    constructor
    · rintro (h | ⟨j,e,b⟩)
      · rcases h with e | e | e | e
        · exact .inl e
        · exact .inr (.inl ⟨.inr rfl,e⟩)
        · exact .inr (.inr (.inr ⟨rfl,.inl e⟩))
        · exact .inr (.inr (.inr ⟨rfl,.inr e⟩))
      · exact .inr (.inr (.inl ⟨j,b,e⟩))
    · rintro (e | ⟨p,e⟩ | ⟨j,b,e⟩ | ⟨_,e | e⟩)
      · exact .inl (.inl e)
      · exact .inl (.inr (.inl e))
      · exact .inr ⟨j,e,b⟩
      · exact .inl (.inr (.inr (.inl e)))
      · exact .inl (.inr (.inr (.inr e)))

set_option maxHeartbeats 1000000 in
/-- The frame has no move: the alarm is raised in the slot where the
generation would start, and the device is silent from then on. -/
theorem gen_halt (i k : Nat) (ar : AtR x a0 i k)
    (adv : (advance (frame x ((zn a0 i).N+k))).isSome = false) :
    aout (s0 x a0) (E0 a0-1) (rd x a0) (hs a0 i k) = true ∧
    (∀ q, hs a0 i k < q → aout (s0 x a0) (E0 a0-1) (rd x a0) q = false) ∧
    ∀ q, hs a0 i k ≤ q → wout (s0 x a0) (E0 a0-1) (rd x a0) (q+1) = false := by
  obtain ⟨kl,run,core,l1,l2,ctl⟩ := ar
  have li := live_iff (S x a0 (hs a0 i k)).d _ core
  have dead : live (S x a0 (hs a0 i k)).d = false :=
    Bool.eq_false_iff.mpr fun h => by rw [li.1.mp h] at adv; contradiction
  have ho := hs_order a0 h8 i k kl
  have g := good_zn a0 h8 i
  -- the step in the starting slot
  have fire : (co x a0 (hs a0 i k)).1.mode = .halted ∧
      (co x a0 (hs a0 i k)).2 = ⟨true,false⟩ ∧
      cdecide (S x a0 (hs a0 i k)).c (hs a0 i k % 384) = false := by
    cases k with
    | zero =>
      simp only [hs_zero] at *
      obtain ⟨_,_,_,xt⟩ := xlag_count a0 h8 i
      have w2 := wait2_seg x a0 h8 fit i (zn a0 i).t2 _ ctl run (t_order a0 h8 i) true
        (decide ((zn a0 i).t2 = E0 a0-1))
      have f := (w2.2.1 rfl).2
      refine ⟨?_,?_,?_⟩
      · unfold co; rw [dead,f]
      · unfold co; rw [dead,f]
      · rw [w2.2.2 (Nat.le_refl _)]; exact decide_eq_false (by omega)
    | succ k =>
      simp only [hs_succ] at *
      have eh : her (zn a0 i) k = mk (zn a0 i) k+dly (zn a0 i).J := rfl
      have big := dly_big _ g.big
      have f := ((act_seg x a0 h8 fit i k (her (zn a0 i) k) _ ctl (by omega) run (by omega)
        (Nat.le_refl _) true (decide (her (zn a0 i) k = E0 a0-1))).2 rfl).2
      refine ⟨?_,?_,cdecide_quiet _ _ (.inr (.inr (.inr (.inl ctl.mode))))⟩
      · unfold co; rw [dead]; exact f.1
      · unfold co; rw [dead]; exact f.2
  -- halted and finished from the next slot on
  have inv : ∀ q, hs a0 i k < q → (S x a0 q).c.mode = .halted ∧
      (Rep (S x a0 q).d (.done (frame x ((zn a0 i).N+k)).state
        (frame x ((zn a0 i).N+k)).bit) ∧ (S x a0 q).hold = false ∧ (S x a0 q).l2 = false) := by
    intro q
    induction q with
    | zero => intro h; omega
    | succ q ih =>
      intro l
      by_cases e : q = hs a0 i k
      · subst e
        obtain ⟨d1,d2,d3⟩ := S_data x a0 _ (show (co x a0 (hs a0 i k)).2.rst = false by
          rw [fire.2.1])
        have ds := done_step _ _ _ (heard x a0 (hs a0 i k)) core
        refine ⟨by rw [S_c]; exact fire.1,?_⟩
        rw [d1,d2,d3]
        split
        · exact ⟨ds.1,ds.2,l1⟩
        · exact ⟨core,l1,l2⟩
      · obtain ⟨m,r,h1,h2⟩ := ih (by omega)
        have cq : co x a0 q = ((S x a0 q).c,quiet) := halted_stay _ _ _ _ _ m
        obtain ⟨d1,d2,d3⟩ := S_data x a0 q (show (co x a0 q).2.rst = false by rw [cq]; rfl)
        have ds := done_step _ _ _ (heard x a0 q) r
        refine ⟨by rw [S_c,cq]; exact m,?_⟩
        rw [d1,d2,d3]
        split
        · exact ⟨ds.1,ds.2,h1⟩
        · exact ⟨r,h1,h2⟩
  refine ⟨by rw [aout_eq,fire.2.1],fun q l => ?_,fun q l => ?_⟩
  · obtain ⟨m,_⟩ := inv q l
    have cq : co x a0 q = ((S x a0 q).c,quiet) := halted_stay _ _ _ _ _ m
    rw [aout_eq,cq]; rfl
  · rw [wout_succ]
    rcases Nat.eq_or_lt_of_le l with e | lt
    · rw [←e,fire.2.2,l2,Bool.and_false]; rfl
    · obtain ⟨m,_,_,h2⟩ := inv q lt
      rw [cdecide_quiet _ _ (.inr (.inr (.inr (.inr m)))),h2,Bool.and_false]; rfl

set_option maxHeartbeats 1000000 in
/-- From slot zero to the start of the first generation. -/
theorem start_run :
    AtR x a0 0 0 ∧ ∀ q, q < (zn a0 0).t2 →
      (wout (s0 x a0) (E0 a0-1) (rd x a0) (q+1) = true ↔
        (q+1 = tim (J0 a0) ∨ q+1 = (zn a0 0).t1+xlag (J0 a0))) ∧
      aout (s0 x a0) (E0 a0-1) (rd x a0) q = false := by
  have hJ : 33 ≤ J0 a0 := by unfold J0; omega
  have p33 : 2^33 ≤ 2^(J0 a0) := Nat.pow_le_pow_right (by decide) hJ
  have half := pow_half (J0 a0) (by omega)
  have eE : E0 a0 = 2^(J0 a0)-1 := rfl
  have kr := kap_range (J0 a0)
  have et : tim (J0 a0) = 2^(J0 a0)+kap (J0 a0) := rfl
  -- before the enable pulse the control part rests
  have off : ∀ q, q ≤ E0 a0-1 → (S x a0 q).c = (s0 x a0).c := by
    intro q
    induction q with
    | zero => intro _; rfl
    | succ q ih =>
      intro le
      rw [S_c]; unfold co
      rw [ih (by omega),off_stay _ _ _ _ _ rfl (decide_eq_false (by omega))]
  have atE : (S x a0 (E0 a0)).c = {(s0 x a0).c with mode := .idle} := by
    rw [show E0 a0 = E0 a0-1+1 by omega,S_c]; unfold co
    rw [off _ (Nat.le_refl _),off_fire _ _ _ _ _ rfl (decide_eq_true rfl)]
  have en := enter x a0 h8 fit 0 (E0 a0)
    (by rw [Nat.add_zero]; omega) (by rw [Nat.add_zero]; omega)
    (by rw [atE]) (by rw [atE]; rfl) (by rw [atE]; rfl) rfl
  rw [Nat.add_zero] at en
  have g := good_zn a0 h8 0
  have glo := g.lo
  have to := t_order a0 h8 0
  have zj : (zn a0 0).J = J0 a0 := rfl
  rw [zj] at glo
  obtain ⟨_,xr,_,xt⟩ := xlag_count a0 h8 0
  rw [Nat.add_zero] at xr xt
  -- nothing restarts the interpreter before the first generation
  have nors : ∀ q, q < (zn a0 0).t2 → (co x a0 q).2 = quiet := by
    intro q lt
    rcases Nat.lt_or_ge q (E0 a0) with early | late
    · unfold co
      rw [off q (by omega)]
      cases hp : decide (q = E0 a0-1) with
      | true => rw [off_fire _ _ _ _ _ rfl rfl]
      | false => rw [off_stay _ _ _ _ _ rfl rfl]
    · exact (en.1 q late lt).1
  have dn := done_hold x a0 0 (zn a0 0).t2 x.state x.bit ⟨⟨rfl,trivial⟩,rfl,rfl⟩
    (fun q _ u => by rw [nors q u]; rfl)
  obtain ⟨dc,dl1,dl2⟩ := dn (zn a0 0).t2 (Nat.zero_le _) (Nat.le_refl _)
  refine ⟨⟨Nat.zero_le _,rfl,dc,dl1,dl2,en.2.1⟩,fun q u => ?_⟩
  rw [wout_succ,aout_eq,nors q u,(dn q (Nat.zero_le _) (by omega)).2.2,Bool.and_false,
    Bool.or_false]
  refine ⟨?_,rfl⟩
  rcases Nat.lt_or_ge q (E0 a0) with early | late
  · rw [cdecide_quiet _ _ (.inl (by rw [off q (by omega)]; rfl))]
    constructor
    · intro h; exact absurd h Bool.false_ne_true
    · intro h; omega
  · rw [(en.1 q late u).2,decide_eq_true_eq]

#print axioms gen_mid
#print axioms gen_last
#print axioms gen_halt
#print axioms start_run
end
end CA.Echo.Zone
