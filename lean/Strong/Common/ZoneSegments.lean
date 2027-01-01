import ZoneRun

/-! # The control part, segment by segment

The device is run on the replies of the port to the prescribed stream. Each
lemma follows the control registers through one stretch of slots: waiting
for the clock, for the two park echoes, for a marker, for a herald. -/
namespace CA.Echo.Zone
open CA.Echo.Port Stream15
open Rule54Lean Tag SourceMachine

/-- Every slot not divisible by three is queried. -/
def qry : Stream := fun q => decide (q % 3 ≠ 0)

/-! ### Phases as functions of the zone -/

theorem pA_eq (J : Nat) : pA (J % 4) = 6+ech J := by
  unfold pA ech; split <;> split <;> omega
theorem pB_eq (J : Nat) : pB (J % 4) = (198+ech J) % 384 := by
  unfold pB ech; split <;> split <;> omega
theorem scl_eq (J : Nat) : scl (J % 4) = 3+ech J := by
  unfold scl ech; split <;> split <;> omega
theorem chan_eq (k : Nat) : chan (decide (k % 2 = 1)) = 192*(k%2) := by
  unfold chan
  by_cases h : k % 2 = 1
  · rw [if_pos (by simp [h])]; omega
  · rw [if_neg (by simp [h])]; omega
theorem tph_eq (g k : Nat) : tph g (decide (k % 2 = 1)) = 8+3*g+192*(k%2) := by
  unfold tph; rw [chan_eq]
theorem ppk_eq (k : Nat) : ppk (decide (k % 2 = 1)) = 5+192*(k%2) := by
  unfold ppk; rw [chan_eq]
theorem wph_eq (g k : Nat) : wph g (decide (k % 2 = 1)) = 73+3*g+192*(k%2) := by
  unfold wph; rw [chan_eq]
theorem hph_eq (g k : Nat) : hph g (decide (k % 2 = 1)) = 137+3*g+192*(k%2) := by
  unfold hph; rw [chan_eq]
theorem wpre_eq (g k : Nat) : wpre g (decide (k % 2 = 1)) = 17+3*g+192*(k%2) := by
  unfold wpre; rw [chan_eq]
theorem rph_first (J : Nat) (cur : Bool) :
    rph (J % 3) (J % 4) true cur = (18+3*((J+2)%3)+ech J) % 384 := by
  unfold rph ech
  rw [if_pos rfl,show (J % 3+2) % 3 = (J+2) % 3 by omega]
  have : (J+2) % 3 < 3 := Nat.mod_lt _ (by decide)
  split <;> split <;> omega
theorem rph_later (g j k : Nat) :
    rph g j false (decide (k % 2 = 1)) = 146+3*g+192*((k+1)%2) := by
  unfold rph
  have : (!decide (k % 2 = 1)) = decide ((k+1) % 2 = 1) := by
    by_cases h : k % 2 = 1
    · simp [h]; omega
    · simp [h]; omega
  rw [if_neg (by decide),this,chan_eq]

section
variable (x : Frame) (a0 : Nat)

/-- The raw replies of the port to the prescribed stream. -/
noncomputable def rd : Nat → Bool := Port.reply (wr x a0) qry
/-- The echo as the device sees it. -/
noncomputable def heard (q : Nat) : Bool := !(rd x a0 q)

theorem heard_eq (q : Nat) (h : q % 3 ≠ 0) : heard x a0 q = hear x a0 q := by
  unfold heard rd Port.reply qry hear
  rw [decide_eq_true h]
  simp

/-- The device is enabled so that it runs from slot `E0`. Its registers are
empty except for the header of the input and the zone index before the
first zone. When `a0` is divisible by three that index is zero as well. -/
def E0 : Nat := 2^(J0 a0)-1
def s0 : Dev :=
  {c := {g := ⟨(J0 a0+2) % 3,Nat.mod_lt _ (by decide)⟩, j4 := ⟨(J0 a0+3) % 4,Nat.mod_lt _ (by decide)⟩},
   d := {q := x.state, scan := x.bit}}

noncomputable def S (q : Nat) : Dev := runDev (s0 x a0) (E0 a0-1) (rd x a0) q
/-- The control step taken in slot `q`. -/
noncomputable def co (q : Nat) : Ctl × Out :=
  cstep (S x a0 q).c (q % 384) (heard x a0 q) (live (S x a0 q).d) (decide (q = E0 a0-1))

theorem S_ph (q : Nat) : (S x a0 q).ph.val = q % 384 := by
  have := run_phase (s0 x a0) (E0 a0-1) (rd x a0) q
  rw [show (s0 x a0).ph.val = 0 from rfl,Nat.zero_add] at this
  exact this

theorem S_succ (q : Nat) :
    S x a0 (q+1) = (S x a0 q).next (decide (q = E0 a0-1)) (rd x a0 q) := rfl

theorem S_ctl (q : Nat) : (S x a0 q).ctl (decide (q = E0 a0-1)) (rd x a0 q) = co x a0 q := by
  unfold Dev.ctl co heard; rw [S_ph]

theorem S_c (q : Nat) : (S x a0 (q+1)).c = (co x a0 q).1 := by
  rw [S_succ]; show ((S x a0 q).ctl _ _).1 = _; rw [S_ctl]

theorem S_sampling (q : Nat) : (S x a0 q).sampling =
    decide (q % 384 = rph (S x a0 q).c.g.val (S x a0 q).c.j4.val (S x a0 q).c.g0
      (S x a0 q).c.cur) := by
  unfold Dev.sampling; rw [S_ph]

/-- The interpreter in the next slot when it is not restarted. -/
theorem S_data (q : Nat) (h : (co x a0 q).2.rst = false) :
    (S x a0 (q+1)).d = (if (S x a0 q).sampling = true then (S x a0 q).d.sample (heard x a0 q)
      else (S x a0 q).d) ∧
    (S x a0 (q+1)).hold = (if (S x a0 q).sampling = true then (S x a0 q).d.sent (heard x a0 q)
      else (S x a0 q).hold) ∧
    (S x a0 (q+1)).l2 = (if (S x a0 q).sampling = true then (S x a0 q).hold
      else (S x a0 q).l2) := by
  rw [S_succ]
  refine ⟨?_,?_,?_⟩
  · show (if ((S x a0 q).ctl _ _).2.rst = true then _ else _) = _
    rw [S_ctl,h]; rfl
  · show (if ((S x a0 q).ctl _ _).2.rst = true then _ else _) = _
    rw [S_ctl,h]; rfl
  · show (if ((S x a0 q).ctl _ _).2.rst = true then _ else _) = _
    rw [S_ctl,h]; rfl

/-- The interpreter in the next slot when it is restarted. -/
theorem S_reset (q : Nat) (h : (co x a0 q).2.rst = true) :
    (S x a0 (q+1)).d = relaunch (S x a0 q).d ∧ (S x a0 (q+1)).hold = false ∧
    (S x a0 (q+1)).l2 = false := by
  rw [S_succ]
  refine ⟨?_,?_,?_⟩
  · show (if ((S x a0 q).ctl _ _).2.rst = true then _ else _) = _
    rw [S_ctl,h]; rfl
  · show (if ((S x a0 q).ctl _ _).2.rst = true then _ else _) = _
    rw [S_ctl,h]; rfl
  · show (if ((S x a0 q).ctl _ _).2.rst = true then _ else _) = _
    rw [S_ctl,h]; rfl

/-- The write in a slot is the decision of the slot before. -/
theorem wout_succ (q : Nat) :
    wout (s0 x a0) (E0 a0-1) (rd x a0) (q+1) =
      (cdecide (S x a0 q).c (q % 384) ||
        (decide (q % 384 = wpre (S x a0 q).c.g.val (S x a0 q).c.cur) && (S x a0 q).l2)) := by
  show (S x a0 (q+1)).wr = _
  rw [S_succ]
  show (S x a0 q).decision = _
  unfold Dev.decision; rw [S_ph]

theorem aout_eq (q : Nat) : aout (s0 x a0) (E0 a0-1) (rd x a0) q = (co x a0 q).2.alarm := by
  show ((S x a0 q).ctl _ _).2.alarm = _
  rw [S_ctl]

/-- Induction along a stretch of slots on which the control part keeps an
invariant. -/
theorem climb (P : Nat → Ctl → Prop) (lo hi : Nat)
    (base : P (lo+1) (S x a0 (lo+1)).c)
    (stepP : ∀ q c, lo < q → q < hi → P q c →
      ∀ live pulse, P (q+1) (cstep c (q % 384) (heard x a0 q) live pulse).1) :
    ∀ q, lo < q → q ≤ hi → P q (S x a0 q).c := by
  intro q
  induction q with
  | zero => intro h; omega
  | succ q ih =>
    intro l u
    by_cases e : q = lo
    · subst e; exact base
    · rw [S_c x a0 q]
      exact stepP q _ (by omega) (by omega) (ih (by omega) (by omega)) _ _

#print axioms climb
#print axioms wout_succ
end

/-! ### Decisions in the modes that write nothing -/

theorem cdecide_quiet (c : Ctl) (ph : Nat)
    (h : c.mode = .off ∨ c.mode = .idle ∨ c.mode = .wait1 ∨ c.mode = .act ∨ c.mode = .halted) :
    cdecide c ph = false := by
  unfold cdecide
  rcases h with h | h | h | h | h <;> rw [h]

/-! ### Before the first generation of a zone -/

section
variable (x : Frame) (a0 : Nat) (h8 : 8 ≤ a0) (fit : 8192*(x.row.length+2) ≤ dly (J0 a0))
include h8

/-- Idle: the device waits for the clock echo. -/
theorem idle_seg (i q : Nat) (c : Ctl) (hm : c.mode = .idle)
    (hg : c.g.val = (J0 a0+i+2) % 3) (hj : c.j4.val = (J0 a0+i+3) % 4)
    (lo : 2^(J0 a0+i-1) < q) (live pulse : Bool) :
    (q < 2^(J0 a0+i) → cstep c (q % 384) (heard x a0 q) live pulse = (c,quiet)) ∧
    (q = 2^(J0 a0+i) → (cstep c (q % 384) (heard x a0 q) live pulse).1.mode = .armed ∧
      (cstep c (q % 384) (heard x a0 q) live pulse).1.g.val = (J0 a0+i) % 3 ∧
      (cstep c (q % 384) (heard x a0 q) live pulse).1.j4.val = (J0 a0+i) % 4 ∧
      (cstep c (q % 384) (heard x a0 q) live pulse).2 = quiet) := by
  have hJ : 33 ≤ J0 a0 := by unfold J0; omega
  constructor
  · intro lt
    apply idle_stay _ _ _ _ _ hm
    rintro ⟨hp,he⟩
    rw [heard_eq x a0 q (by omega)] at he
    obtain ⟨a,ea⟩ := (hear_clock x a0 h8 q hp).mp he
    rw [ea] at lo lt
    have := pow_lt _ _ lo
    have := pow_lt _ _ lt
    omega
  · intro eq
    have pm := pow_mod (J0 a0+i) (by omega)
    have ec := ech_cases (J0 a0+i+1)
    have hp : q % 384 = 128 ∨ q % 384 = 256 := by rw [eq]; omega
    have he : heard x a0 q = true := by
      rw [heard_eq x a0 q (by omega)]
      exact (hear_clock x a0 h8 q hp).mpr ⟨_,eq⟩
    rw [idle_fire c _ _ live pulse hm hp he]
    have e3 : ((1 : Fin 3)).val = 1 := rfl
    have e4 : ((1 : Fin 4)).val = 1 := rfl
    refine ⟨rfl,?_,?_,rfl⟩
    · show (c.g+1).val = _
      rw [Fin.val_add,e3,hg]; omega
    · show (c.j4+1).val = _
      rw [Fin.val_add,e4,hj]; omega

omit h8 in
/-- Armed: the pulse is decided one slot before its class. -/
theorem armed_seg (J q : Nat) (c : Ctl) (hJ : 7 ≤ J) (hm : c.mode = .armed) (lo : 2^J < q)
    (hi : q < tim J) (e live pulse : Bool) :
    (q+1 < tim J → cstep c (q % 384) e live pulse = (c,quiet)) ∧
    (q+1 = tim J → cstep c (q % 384) e live pulse = ({c with mode := .wait1},quiet)) ∧
    cdecide c (q % 384) = decide (q+1 = tim J) := by
  have tm := tim_mod J hJ
  have kr := kap_range J
  have et : tim J = 2^J+kap J := rfl
  refine ⟨fun lt => armed_stay _ _ _ _ _ hm (by omega),
    fun eq => armed_fire _ _ _ _ _ hm (by omega),?_⟩
  unfold cdecide; rw [hm]
  exact decide_eq_decide.mpr (by omega)

theorem t1_mod (i : Nat) : (zn a0 i).t1 % 384 =
    if (J0 a0+i) % 4 = 1 then 6+ech (J0 a0+i) else (198+ech (J0 a0+i)) % 384 := by
  have g := good_zn a0 h8 i
  have sp := g.sp
  have res := g.res
  have dm := dly_mod (zn a0 i).J
  have ex : xlag (zn a0 i).J = yy (zn a0 i).J+(if (zn a0 i).J % 4 = 1 then 4800 else 0) := rfl
  have l : lag = 1600 := rfl
  rw [zn_J] at sp res dm ex
  have ec := ech_cases (J0 a0+i)
  split at ex <;> rename_i q4
  · rw [if_pos q4]; omega
  · rw [if_neg q4]; omega

include fit

/-- The first park echo. -/
theorem wait1_seg (i q : Nat) (c : Ctl) (hm : c.mode = .wait1)
    (hj : c.j4.val = (J0 a0+i) % 4)
    (al : alive x (zn a0 i).N = true) (lo : tim (J0 a0+i) ≤ q) (live pulse : Bool) :
    (q < (zn a0 i).t1 → cstep c (q % 384) (heard x a0 q) live pulse = (c,quiet)) ∧
    (q = (zn a0 i).t1 → cstep c (q % 384) (heard x a0 q) live pulse =
      ({c with mode := .wait2, cnt := if c.j4.val = 1 then 17 else 5},quiet)) := by
  have hJ : 33 ≤ J0 a0 := by unfold J0; omega
  have to := t_order a0 h8 i
  have ec := ech_cases (J0 a0+i)
  have tl : 2^(J0 a0+i) ≤ tim (J0 a0+i) := Nat.le_add_right _ _
  have cl : (if c.j4.val = 1 then pA c.j4.val else pB c.j4.val) =
      if (J0 a0+i) % 4 = 1 then 6+ech (J0 a0+i) else (198+ech (J0 a0+i)) % 384 := by
    rw [hj,pA_eq,pB_eq]
  constructor
  · intro lt
    apply wait1_stay _ _ _ _ _ hm
    rintro ⟨hp,he⟩
    rw [cl] at hp
    have hq : q % 384 = (6+ech (J0 a0+i)) % 384 ∨ q % 384 = (198+ech (J0 a0+i)) % 384 := by
      split at hp <;> omega
    rw [heard_eq x a0 q (by omega)] at he
    have := (hear_park x a0 h8 i q al (by omega) (by omega) fit hq).mp he
    omega
  · intro eq
    have tmod := t1_mod a0 h8 i
    have hp : q % 384 = (if c.j4.val = 1 then pA c.j4.val else pB c.j4.val) := by
      rw [cl,eq]; exact tmod
    have hq : q % 384 = (6+ech (J0 a0+i)) % 384 ∨ q % 384 = (198+ech (J0 a0+i)) % 384 := by
      rw [eq,tmod]; split <;> omega
    have glo := (good_zn a0 h8 i).lo
    rw [zn_J] at glo
    have he : heard x a0 q = true := by
      rw [heard_eq x a0 q (by omega)]
      exact (hear_park x a0 h8 i q al (by omega) (by omega) fit hq).mpr (.inl eq)
    exact wait1_fire c _ _ live pulse hm hp he

omit x fit h8 in
/-- Occurrences of the phase before the dummy marker that are still to
come in slot `q`. -/
def cntM (a0 i q : Nat) : Nat :=
  if q+1 ≤ (zn a0 i).t1+xlag (J0 a0+i) then ((zn a0 i).t1+xlag (J0 a0+i)-1-q)/384+1 else 0

/-- The device between the two park echoes. -/
structure Wait2Spec (a0 i q : Nat) (c : Ctl) : Prop where
  mode : c.mode = .wait2
  g : c.g.val = (J0 a0+i) % 3
  j4 : c.j4.val = (J0 a0+i) % 4
  cnt : c.cnt.val = cntM a0 i q

omit x fit in
theorem xlag_count (i : Nat) :
    (if (J0 a0+i) % 4 = 1 then 17 else 5) = cntM a0 i ((zn a0 i).t1+1) ∧
    1667 ≤ xlag (J0 a0+i) ∧ ((zn a0 i).t1+xlag (J0 a0+i)) % 384 = 201+3*((J0 a0+i)%3) ∧
    (zn a0 i).t1+xlag (J0 a0+i) < (zn a0 i).t2 := by
  have g := good_zn a0 h8 i
  have yr := yy_range (J0 a0+i)
  have ey : yy (J0 a0+i) = 1667+3*((J0 a0+i)%3)+(if (J0 a0+i) % 2 = 1 then 0 else 128) := rfl
  have ex : xlag (J0 a0+i) = yy (J0 a0+i)+(if (J0 a0+i) % 4 = 1 then 4800 else 0) := rfl
  have sp := g.sp
  have big := dly_big _ g.big
  have l : lag = 1600 := rfl
  rw [zn_J] at sp big
  have xr : 1667 ≤ xlag (J0 a0+i) := by split at ex <;> omega
  have xt : (zn a0 i).t1+xlag (J0 a0+i) < (zn a0 i).t2 := by omega
  have dm := dummy_mod g
  rw [zn_J] at dm
  refine ⟨?_,xr,dm,xt⟩
  clear dm
  unfold cntM
  by_cases q4 : (J0 a0+i) % 4 = 1
  · rw [if_pos q4] at ex ⊢
    rw [if_pos (by omega)] at ey
    rw [if_pos (by omega)]
    omega
  · rw [if_neg q4] at ex ⊢
    rw [if_pos (by omega)]
    omega

set_option maxHeartbeats 1000000 in
/-- The second park echo; on the way the dummy marker is decided. -/
theorem wait2_seg (i q : Nat) (c : Ctl) (sp : Wait2Spec a0 i q c)
    (al : alive x (zn a0 i).N = true) (lo : (zn a0 i).t1 < q) (live pulse : Bool) :
    (q < (zn a0 i).t2 →
      Wait2Spec a0 i (q+1) (cstep c (q % 384) (heard x a0 q) live pulse).1 ∧
      (cstep c (q % 384) (heard x a0 q) live pulse).2 = quiet) ∧
    (q = (zn a0 i).t2 → cstep c (q % 384) (heard x a0 q) true pulse =
        ({c with mode := .pend, cnt := 5, cur := false, stop := false, g0 := true, pc := 0},⟨false,true⟩) ∧
      cstep c (q % 384) (heard x a0 q) false pulse = ({c with mode := .halted},⟨true,false⟩)) ∧
    (q ≤ (zn a0 i).t2 →
      cdecide c (q % 384) = decide (q+1 = (zn a0 i).t1+xlag (J0 a0+i))) := by
  obtain ⟨hm,hg,hj,ht⟩ := sp
  have hJ : 33 ≤ J0 a0 := by unfold J0; omega
  have ec := ech_cases (J0 a0+i)
  have glo := (good_zn a0 h8 i).lo
  have res := (good_zn a0 h8 i).res
  rw [zn_J] at glo res
  obtain ⟨_,xr,xm,xt⟩ := xlag_count a0 h8 i
  have gl : (J0 a0+i) % 3 < 3 := Nat.mod_lt _ (by decide)
  have pa : pA c.j4.val = 6+ech (J0 a0+i) := by rw [hj,pA_eq]
  have tp : tph c.g.val true = 200+3*((J0 a0+i)%3) := by
    rw [hg]; unfold tph chan; rw [if_pos rfl]; omega
  have ec' : cntM a0 i q = if q+1 ≤ (zn a0 i).t1+xlag (J0 a0+i)
      then ((zn a0 i).t1+xlag (J0 a0+i)-1-q)/384+1 else 0 := rfl
  have ec'' : cntM a0 i (q+1) = if q+1+1 ≤ (zn a0 i).t1+xlag (J0 a0+i)
      then ((zn a0 i).t1+xlag (J0 a0+i)-1-(q+1))/384+1 else 0 := rfl
  refine ⟨fun lt => ?_,fun eq => ?_,fun le => ?_⟩
  · have no : ¬(q % 384 = pA c.j4.val ∧ heard x a0 q = true) := by
      rintro ⟨hp,he⟩
      rw [pa] at hp
      rw [heard_eq x a0 q (by omega)] at he
      have := (hear_park x a0 h8 i q al (by omega) (by omega) fit (.inl (by omega))).mp he
      omega
    by_cases tk : q % 384 = tph c.g.val true
    · rw [wait2_tick c _ _ live pulse hm no tk]
      refine ⟨⟨hm,hg,hj,?_⟩,rfl⟩
      show c.cnt.val-1 = _
      rw [ht,ec',ec'']
      rw [tp] at tk
      split <;> split <;> omega
    · rw [wait2_stay c _ _ live pulse hm no tk]
      refine ⟨⟨hm,hg,hj,?_⟩,rfl⟩
      rw [ht,ec',ec'']
      rw [tp] at tk
      split <;> split <;> omega
  · have hp : q % 384 = pA c.j4.val := by rw [pa,eq]; exact res
    have he : heard x a0 q = true := by
      rw [heard_eq x a0 q (by omega)]
      exact (hear_park x a0 h8 i q al (by omega) (by omega) fit (.inl (by omega))).mpr (.inr eq)
    exact ⟨wait2_live c _ _ true pulse hm hp he rfl,wait2_dead c _ _ false pulse hm hp he rfl⟩
  · unfold cdecide; rw [hm]
    apply decide_eq_decide.mpr
    rw [ht,ec',tp]
    split <;> omega

#print axioms idle_seg
#print axioms wait1_seg
#print axioms wait2_seg
end

/-! ### Inside a zone -/

/-- The park counter in generation `k`: five at the first park pulse, one
at the last, and counting down between them. -/
def pcv (z : Z) (k : Nat) : Nat := if k < p1 z then 0 else if k = p1 z then 5 else p2 z-k+1

/-- Registers that are fixed through generation `k` of a zone. -/
structure GenReg (z : Z) (k q : Nat) (c : Ctl) : Prop where
  g : c.g.val = z.J % 3
  j4 : c.j4.val = z.J % 4
  cur : c.cur = decide (k % 2 = 1)
  stop : c.stop = decide (stp z.J < q)
  g0 : c.g0 = decide (k = 0)
  pc : c.pc.val = pcv z k

/-- Marker `k` is pending. The counter holds the occurrences still to come
of the phase before the marker. -/
structure PendSpec (z : Z) (k q : Nat) (c : Ctl) : Prop where
  mode : c.mode = .pend
  reg : GenReg z k q c
  cnt : c.cnt.val = (mk z k-1-q)/384+1

section
variable (x : Frame) (a0 : Nat)

/-- The shift register holds the echoes of the last five watched slots
after marker `k`. -/
def RegOK (z : Z) (k q : Nat) (c : Ctl) : Prop :=
  ∀ s, s % 384 = 73+3*(z.J%3)+192*(k%2) → s < q →
    (q ≤ s+384 → c.r0 = (decide (mk z k < s) && hear x a0 s)) ∧
    (s+384 < q → q ≤ s+768 → c.r1 = (decide (mk z k < s) && hear x a0 s)) ∧
    (s+768 < q → q ≤ s+1152 → c.r2 = (decide (mk z k < s) && hear x a0 s)) ∧
    (s+1152 < q → q ≤ s+1536 → c.r3 = (decide (mk z k < s) && hear x a0 s)) ∧
    (s+1536 < q → q ≤ s+1920 → c.r4 = (decide (mk z k < s) && hear x a0 s))

/-- Marker `k` is written and its herald is awaited. -/
structure ActSpec (z : Z) (k q : Nat) (c : Ctl) : Prop where
  mode : c.mode = .act
  reg : GenReg z k q c
  sh : RegOK x a0 z k q c

variable (h8 : 8 ≤ a0) (fit : 8192*(x.row.length+2) ≤ dly (J0 a0))
include h8

/-- The stop flag is set by the one echo of the stop class. -/
theorem stop_track (i q : Nat) (al : alive x (zn a0 i).N = true) (zq : InZone (J0 a0+i) q) :
    (decide (stp (J0 a0+i) < q) || (decide (q % 384 = scl ((J0 a0+i) % 4)) && heard x a0 q)) =
      decide (stp (J0 a0+i) < q+1) := by
  have hJ : 33 ≤ J0 a0 := by unfold J0; omega
  have sm := stp_mod (J0 a0+i) (by omega)
  have ec := ech_cases (J0 a0+i)
  rw [scl_eq]
  by_cases e : q = stp (J0 a0+i)
  · have hp : q % 384 = 3+ech (J0 a0+i) := by rw [e]; exact sm
    have hh : heard x a0 q = true := by
      rw [heard_eq x a0 q (by omega)]
      exact (hear_stop x a0 h8 i q al zq (by omega)).mpr e
    rw [hh,decide_eq_true hp,Bool.and_self,Bool.or_true]
    exact (decide_eq_true (by omega)).symm
  · have off : (decide (q % 384 = 3+ech (J0 a0+i)) && heard x a0 q) = false := by
      by_cases hp : q % 384 = 3+ech (J0 a0+i)
      · have : heard x a0 q = false := by
          rw [heard_eq x a0 q (by omega)]
          exact Bool.eq_false_iff.mpr fun h =>
            e ((hear_stop x a0 h8 i q al zq (by omega)).mp h)
        rw [this]; exact Bool.and_false _
      · rw [decide_eq_false hp]; rfl
    rw [off,Bool.or_false]
    exact decide_eq_decide.mpr (by omega)

set_option maxHeartbeats 2000000 in
/-- While a marker is pending: the count, the park pulse, the marker. -/
theorem pend_seg (i k q : Nat) (c : Ctl) (sp : PendSpec (zn a0 i) k q c)
    (kl : k ≤ p2 (zn a0 i)) (al : alive x (zn a0 i).N = true) (zq : InZone (J0 a0+i) q)
    (live pulse : Bool) :
    (q+1 < mk (zn a0 i) k →
      PendSpec (zn a0 i) k (q+1) (cstep c (q % 384) (heard x a0 q) live pulse).1 ∧
      (cstep c (q % 384) (heard x a0 q) live pulse).2 = quiet ∧
      cdecide c (q % 384) =
        decide ((k = p1 (zn a0 i) ∨ k = p2 (zn a0 i)) ∧ q+1 = pul (zn a0 i) k)) ∧
    (q+1 = mk (zn a0 i) k →
      (cstep c (q % 384) (heard x a0 q) live pulse).2 = quiet ∧ cdecide c (q % 384) = true ∧
      (k = p2 (zn a0 i) → (cstep c (q % 384) (heard x a0 q) live pulse).1.mode = .idle ∧
        (cstep c (q % 384) (heard x a0 q) live pulse).1.g.val = (J0 a0+i) % 3 ∧
        (cstep c (q % 384) (heard x a0 q) live pulse).1.j4.val = (J0 a0+i) % 4 ∧
        (cstep c (q % 384) (heard x a0 q) live pulse).1.cur = decide (k % 2 = 1) ∧
        (cstep c (q % 384) (heard x a0 q) live pulse).1.g0 = decide (k = 0)) ∧
      (k ≠ p2 (zn a0 i) →
        ActSpec x a0 (zn a0 i) k (q+1) (cstep c (q % 384) (heard x a0 q) live pulse).1)) := by
  obtain ⟨hm,⟨hg,hj,hc,hs,hg0,hpc⟩,ht⟩ := sp
  have st := stop_track x a0 h8 i q al zq
  have g := good_zn a0 h8 i
  have mb := mk_big g k
  have mm := mk_mod g k
  have pr := p_range (zn a0 i)
  have ep : pul (zn a0 i) k = mk (zn a0 i) k-3-3*((zn a0 i).J%3) := rfl
  have gl : (zn a0 i).J % 3 < 3 := Nat.mod_lt _ (by decide)
  have k2 : k % 2 < 2 := Nat.mod_lt _ (by decide)
  have tp : tph c.g.val c.cur = 8+3*((zn a0 i).J%3)+192*(k%2) := by rw [hg,hc,tph_eq]
  have pk : ppk c.cur = 5+192*(k%2) := by rw [hc,ppk_eq]
  have m1 : (mk (zn a0 i) k-1) % 384 = 8+3*((zn a0 i).J%3)+192*(k%2) := by
    split at mm <;> omega
  have stop' : stopNext c (q % 384) (heard x a0 q) = decide (stp (zn a0 i).J < q+1) := by
    unfold stopNext; rw [hs,hj,zn_J]; exact st
  have pcm : (c.pc.val = 1 ∨ c.pc.val = 5) ↔ (k = p1 (zn a0 i) ∨ k = p2 (zn a0 i)) := by
    rw [hpc]; unfold pcv
    have e2 : p2 (zn a0 i) = p1 (zn a0 i)+(if ((zn a0 i).J+1) % 4 = 1 then 4 else 1) := rfl
    split
    · omega
    · split
      · omega
      · split at e2 <;> omega
  constructor
  · intro lt
    have dec : cdecide c (q % 384) =
        decide ((k = p1 (zn a0 i) ∨ k = p2 (zn a0 i)) ∧ q+1 = pul (zn a0 i) k) := by
      unfold cdecide; rw [hm]
      apply decide_eq_decide.mpr
      rw [pcm,ht,tp,pk]
      constructor
      · rintro ⟨c1,h | ⟨pp,h⟩⟩
        · omega
        · exact ⟨pp,by omega⟩
      · rintro ⟨pp,h⟩
        exact ⟨by omega,.inr ⟨pp,by omega⟩⟩
    by_cases tk : q % 384 = tph c.g.val c.cur
    · rw [tp] at tk
      rw [pend_tick c _ _ live pulse hm (by rw [tp]; exact tk) (by rw [ht]; omega)]
      refine ⟨⟨hm,⟨hg,hj,hc,stop',hg0,hpc⟩,?_⟩,rfl,dec⟩
      show c.cnt.val-1 = _
      rw [ht]; omega
    · rw [pend_stay c _ _ live pulse hm tk]
      rw [tp] at tk
      refine ⟨⟨hm,⟨hg,hj,hc,stop',hg0,hpc⟩,?_⟩,rfl,dec⟩
      show c.cnt.val = _
      rw [ht]; omega
  · intro eq
    have tk : q % 384 = tph c.g.val c.cur := by rw [tp]; omega
    have c1 : c.cnt.val = 1 := by rw [ht]; omega
    rw [pend_fire c _ _ live pulse hm tk c1]
    have p1e : (c.pc.val = 1) ↔ k = p2 (zn a0 i) := by
      rw [hpc]; unfold pcv
      have e2 : p2 (zn a0 i) = p1 (zn a0 i)+(if ((zn a0 i).J+1) % 4 = 1 then 4 else 1) := rfl
      split
      · omega
      · split
        · omega
        · split at e2 <;> omega
    refine ⟨rfl,?_,fun kp => ?_,fun kn => ?_⟩
    · unfold cdecide; rw [hm]
      exact decide_eq_true ⟨c1,.inl tk⟩
    · refine ⟨?_,by rw [←zn_J]; exact hg,by rw [←zn_J]; exact hj,hc,hg0⟩
      show (if c.pc.val = 1 then Mode.idle else Mode.act) = Mode.idle
      rw [if_pos (p1e.mpr kp)]
    · refine ⟨?_,⟨hg,hj,hc,stop',hg0,hpc⟩,?_⟩
      · show (if c.pc.val = 1 then Mode.idle else Mode.act) = Mode.act
        rw [if_neg (fun h => kn (p1e.mp h))]
      · intro s hsm ls
        have ng : decide (mk (zn a0 i) k < s) = false := decide_eq_false (by omega)
        refine ⟨fun _ => ?_,fun _ _ => ?_,fun _ _ => ?_,fun _ _ => ?_,fun _ _ => ?_⟩ <;>
          (rw [ng]; rfl)

omit h8 in
/-- The registers after a herald. -/
theorem launch_spec (z : Z) (g : Good z) (k : Nat) (kl : k < p2 z) (c : Ctl)
    (hg : c.g.val = z.J % 3) (hj : c.j4.val = z.J % 4) (hc : c.cur = decide (k % 2 = 1))
    (hs : c.stop = decide (stp z.J < her z k)) (hpc : c.pc.val = pcv z k) :
    PendSpec z (k+1) (her z k+1) (launch c) := by
  have ks := k0_spec g
  have pr := p_range z
  have gb := g.big
  have ep1 : p1 z = if (z.J+1) % 4 = 1 then k0 z+1+(k0 z+1)%2 else k0 z+1+(k0 z)%2 := rfl
  have ep2 : p2 z = p1 z+(if (z.J+1) % 4 = 1 then 4 else 1) := rfl
  have eh : ∀ j, her z j = mk z j+dly z.J := fun _ => rfl
  have ms := mk_succ z k
  have epr : per z = dly z.J+1600 := rfl
  have sk : c.stop = decide (k0 z ≤ k) := by
    rw [hs]
    apply decide_eq_decide.mpr
    constructor
    · intro lt
      apply Classical.byContradiction
      intro n
      have := mk_mono z (show k ≤ k0 z-1 by omega)
      have := eh k; have := eh (k0 z-1)
      omega
    · intro le
      have := mk_mono z le
      have := eh k; have := eh (k0 z)
      omega
  have ne : her z k ≠ stp z.J := by
    intro e
    have sm := stp_mod z.J (by omega)
    have mm := mk_mod g k
    have dm := dly_mod z.J
    have ec := ech_cases z.J
    rw [←e,eh] at sm
    split at mm <;> omega
  have stop' : c.stop = decide (stp z.J < her z k+1) := by
    rw [hs]; exact decide_eq_decide.mpr (by omega)
  have cur' : (!c.cur) = decide ((k+1) % 2 = 1) := by
    rw [hc]
    by_cases h : k % 2 = 1
    · rw [decide_eq_true h,decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h,decide_eq_true (by omega)]; rfl
  have q4 : (c.j4.val = 0) ↔ ((z.J+1) % 4 = 1) := by rw [hj]; omega
  have e5 : ((5 : Fin 18)).val = 5 := rfl
  have p5 : ((5 : Fin 6)).val = 5 := rfl
  have p1v : ((1 : Fin 6)).val = 1 := rfl
  have p0v : ((0 : Fin 6)).val = 0 := rfl
  have ek := eh k
  refine ⟨rfl,⟨hg,hj,cur',stop',(decide_eq_false (by omega)).symm,?_⟩,?_⟩
  · show (if c.pc.val ≠ 0 then (if c.j4.val = 0 then dec6 c.pc else 1)
      else (if c.stop = true ∧ c.cur = decide (c.j4.val = 0) then 5 else 0)).val = _
    unfold pcv at hpc ⊢
    by_cases st : p1 z ≤ k
    · rw [if_neg (show ¬(k < p1 z) by omega)] at hpc
      rw [if_neg (show ¬(k+1 < p1 z) by omega),if_neg (show ¬(k+1 = p1 z) by omega)]
      have hv : c.pc.val = if k = p1 z then 5 else p2 z-k+1 := hpc
      have nz : c.pc.val ≠ 0 := by rw [hv]; split <;> omega
      rw [if_pos nz]
      by_cases q : (z.J+1) % 4 = 1
      · rw [if_pos (q4.mpr q)]
        show c.pc.val-1 = _
        rw [if_pos q] at ep2
        rw [hv]
        split <;> omega
      · rw [if_neg (fun h => q (q4.mp h)),p1v]
        rw [if_neg q] at ep2
        omega
    · have z0 : ¬(c.pc.val ≠ 0) := by
        rw [hpc,if_pos (show k < p1 z by omega)]; omega
      rw [if_neg z0]
      have key : (c.stop = true ∧ c.cur = decide (c.j4.val = 0)) ↔ k+1 = p1 z := by
        rw [sk,hc,decide_eq_true_eq,decide_eq_decide,q4,ep1]
        split <;> omega
      by_cases cnd : c.stop = true ∧ c.cur = decide (c.j4.val = 0)
      · rw [if_pos cnd,p5]
        have := key.mp cnd
        rw [if_neg (show ¬(k+1 < p1 z) by omega),if_pos this]
      · rw [if_neg cnd,p0v]
        have : k+1 ≠ p1 z := fun h => cnd (key.mpr h)
        rw [if_pos (show k+1 < p1 z by omega)]
  · show ((5 : Fin 18)).val = _
    rw [e5]; omega

include fit

set_option maxHeartbeats 1000000 in
/-- After a marker: the shift register runs until the herald; the herald
starts the next generation or, if the frame has no move, stops the device. -/
theorem act_seg (i k q : Nat) (c : Ctl) (sp : ActSpec x a0 (zn a0 i) k q c)
    (kl : k < p2 (zn a0 i)) (al : alive x ((zn a0 i).N+k+1) = true)
    (lo : mk (zn a0 i) k ≤ q) (hi : q ≤ her (zn a0 i) k) (live pulse : Bool) :
    (q < her (zn a0 i) k →
      ActSpec x a0 (zn a0 i) k (q+1) (cstep c (q % 384) (heard x a0 q) live pulse).1 ∧
      (cstep c (q % 384) (heard x a0 q) live pulse).2 = quiet) ∧
    (q = her (zn a0 i) k →
      (PendSpec (zn a0 i) (k+1) (q+1) (cstep c (q % 384) (heard x a0 q) true pulse).1 ∧
        (cstep c (q % 384) (heard x a0 q) true pulse).2 = ⟨false,true⟩) ∧
      ((cstep c (q % 384) (heard x a0 q) false pulse).1.mode = .halted ∧
        (cstep c (q % 384) (heard x a0 q) false pulse).2 = ⟨true,false⟩)) := by
  obtain ⟨hm,⟨hg,hj,hc,hs,hg0,hpc⟩,sh⟩ := sp
  obtain ⟨zone,small,e11⟩ := herald_frame a0 h8 i k (by omega)
  have g := good_zn a0 h8 i
  have hJ : 33 ≤ J0 a0 := by unfold J0; omega
  have alN : alive x (zn a0 i).N = true := alive_down x (by omega) al
  have zq := zone q lo hi
  have st := stop_track x a0 h8 i q alN zq
  have gl : (J0 a0+i) % 3 < 3 := Nat.mod_lt _ (by decide)
  have k2 : k % 2 < 2 := Nat.mod_lt _ (by decide)
  have wp : wph c.g.val c.cur = 73+3*((J0 a0+i)%3)+192*(k%2) := by rw [hg,hc,zn_J,wph_eq]
  have hp : hph c.g.val c.cur = 137+3*((J0 a0+i)%3)+192*(k%2) := by rw [hg,hc,zn_J,hph_eq]
  have sm := stp_mod (J0 a0+i) (by omega)
  have ec := ech_cases (J0 a0+i)
  have mb := mk_big g k
  have big := dly_big _ g.big
  have eh : her (zn a0 i) k = mk (zn a0 i) k+dly (zn a0 i).J := rfl
  have mm := mk_mod g k
  have dm := dly_mod (zn a0 i).J
  rw [zn_J] at mm
  have stop' : stopNext c (q % 384) (heard x a0 q) = decide (stp (zn a0 i).J < q+1) := by
    unfold stopNext; rw [hs,hj,zn_J]; exact st
  have zj := zn_J a0 i
  constructor
  · intro lt
    by_cases hw : q % 384 = wph c.g.val c.cur
    · rw [act_shift c _ _ live pulse hm hw]
      rw [wp] at hw
      have nstp : q ≠ stp (J0 a0+i) := by intro e; rw [e] at hw; omega
      have nmk : q ≠ mk (zn a0 i) k := by intro e; rw [e] at hw; split at mm <;> omega
      refine ⟨⟨hm,⟨hg,hj,hc,?_,hg0,hpc⟩,?_⟩,rfl⟩
      · show c.stop = decide (stp (zn a0 i).J < q+1)
        rw [hs,zn_J]; exact decide_eq_decide.mpr (by omega)
      · intro s hsm ls
        have hh := heard_eq x a0 q (by omega)
        refine ⟨fun a => ?_,fun a b => ?_,fun a b => ?_,fun a b => ?_,fun a b => ?_⟩
        · have : s = q := by omega
          subst this
          show heard x a0 s = _
          rw [hh,decide_eq_true (by omega)]; rfl
        · exact (sh s hsm (by omega)).1 (by omega)
        · exact (sh s hsm (by omega)).2.1 (by omega) (by omega)
        · exact (sh s hsm (by omega)).2.2.1 (by omega) (by omega)
        · exact (sh s hsm (by omega)).2.2.2.1 (by omega) (by omega)
    · by_cases hh : q % 384 = hph c.g.val c.cur ∧ heard x a0 q = true ∧ c.r4 = true
      · exfalso
        obtain ⟨hph',he,h4⟩ := hh
        rw [hp] at hph'
        have h1 : hear x a0 q = true := by rwa [heard_eq x a0 q (by omega)] at he
        have r4 := (sh (q-1600) (by omega) (by omega)).2.2.2.2 (by omega) (by omega)
        rw [h4] at r4
        have r4' := r4.symm
        rw [Bool.and_eq_true,decide_eq_true_eq] at r4'
        exact no_false_herald x a0 h8 fit i k q (by omega) (by omega) lt hph' h1 r4'.2
      · rw [act_stay c _ _ live pulse hm hw hh]
        rw [wp] at hw
        refine ⟨⟨hm,⟨hg,hj,hc,stop',hg0,hpc⟩,?_⟩,rfl⟩
        intro s hsm ls
        obtain ⟨b0,b1,b2,b3,b4⟩ := sh s hsm (by omega)
        exact ⟨fun a => b0 (by omega),fun a b => b1 (by omega) (by omega),
          fun a b => b2 (by omega) (by omega),fun a b => b3 (by omega) (by omega),
          fun a b => b4 (by omega) (by omega)⟩
  · intro eq
    have hh := hear_herald x a0 h8 fit i k (by omega) al
    have r1 : q % 384 = 137+3*((J0 a0+i)%3)+192*(k%2) := by
      rw [eq,eh]; split at mm <;> omega
    have hw : q % 384 ≠ wph c.g.val c.cur := by rw [wp]; omega
    have hp' : q % 384 = hph c.g.val c.cur := by rw [hp]; exact r1
    have he : heard x a0 q = true := by
      rw [heard_eq x a0 q (by omega),eq]; exact hh.1
    have h4 : c.r4 = true := by
      have r4 := (sh (q-1600) (by omega) (by omega)).2.2.2.2 (by omega) (by omega)
      rw [r4,decide_eq_true (by omega),eq,hh.2]; rfl
    constructor
    · rw [act_live c _ _ true pulse hm hw hp' he h4 rfl]
      refine ⟨?_,rfl⟩
      rw [eq]
      exact launch_spec (zn a0 i) g k kl c hg hj hc (by rw [hs,eq]) hpc
    · rw [act_dead c _ _ false pulse hm hw hp' he h4 rfl]
      exact ⟨rfl,rfl⟩

#print axioms stop_track
#print axioms pend_seg
#print axioms launch_spec
#print axioms act_seg
end
end CA.Echo.Zone
