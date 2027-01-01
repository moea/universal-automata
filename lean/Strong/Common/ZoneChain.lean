import ZoneSegments

/-! # From one restart of the interpreter to the next

The segments of `ZoneSegments` are joined: from the clock echo to the first
generation of a zone, and from a generation to the next. -/
namespace CA.Echo.Zone
open CA.Echo.Port Stream15
open Rule54Lean Tag SourceMachine
open CA.SerialLine.Logic (Rep)

theorem frame_succ (x : Frame) (n : Nat) : frame x (n+1) = Stream15.after (frame x n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (Stream15.after x)

theorem frame_adv (x : Frame) (n : Nat) (h : (advance (frame x n)).isSome = true) :
    advance (frame x n) = some (frame x (n+1)) := by
  rw [frame_succ]
  unfold Stream15.after
  cases e : advance (frame x n) with
  | none => rw [e] at h; contradiction
  | some y => rfl

section
variable (x : Frame) (a0 : Nat)

/-- Induction along a stretch of slots, with the outputs and decisions. -/
theorem climb2 (P : Nat → Ctl → Prop) (O : Nat → Ctl → Out → Prop) (lo hi : Nat)
    (base : P (lo+1) (S x a0 (lo+1)).c)
    (stepP : ∀ q c, lo < q → q < hi → P q c → ∀ live pulse,
      P (q+1) (cstep c (q % 384) (heard x a0 q) live pulse).1 ∧
      O q c (cstep c (q % 384) (heard x a0 q) live pulse).2) :
    (∀ q, lo < q → q ≤ hi → P q (S x a0 q).c) ∧
    (∀ q, lo < q → q < hi → O q (S x a0 q).c (co x a0 q).2) := by
  have all := climb x a0 P lo hi base (fun q c l u p live pulse => (stepP q c l u p live pulse).1)
  exact ⟨all,fun q l u => (stepP q _ l u (all q l (by omega)) _ _).2⟩

/-- The control registers from the end of a zone to the second park echo
of the next. -/
def PreSpec (i q : Nat) (c : Ctl) : Prop :=
  (q ≤ 2^(J0 a0+i) → c.mode = .idle ∧ c.g.val = (J0 a0+i+2) % 3 ∧ c.j4.val = (J0 a0+i+3) % 4) ∧
  (2^(J0 a0+i) < q → q < tim (J0 a0+i) →
    c.mode = .armed ∧ c.g.val = (J0 a0+i) % 3 ∧ c.j4.val = (J0 a0+i) % 4) ∧
  (tim (J0 a0+i) ≤ q → q ≤ (zn a0 i).t1 →
    c.mode = .wait1 ∧ c.g.val = (J0 a0+i) % 3 ∧ c.j4.val = (J0 a0+i) % 4) ∧
  ((zn a0 i).t1 < q → Wait2Spec a0 i q c)

variable (h8 : 8 ≤ a0) (fit : 8192*(x.row.length+2) ≤ dly (J0 a0))
include h8 fit

set_option maxHeartbeats 2000000 in
/-- From idle to the second park echo: nothing is restarted, and the pulse
after the clock echo and the dummy marker are the only writes decided. -/
theorem enter (i b : Nat) (lo : 2^(J0 a0+i-1) < b) (hi : b ≤ 2^(J0 a0+i))
    (hm : (S x a0 b).c.mode = .idle) (hg : (S x a0 b).c.g.val = (J0 a0+i+2) % 3)
    (hj : (S x a0 b).c.j4.val = (J0 a0+i+3) % 4) (al : alive x (zn a0 i).N = true) :
    (∀ q, b ≤ q → q < (zn a0 i).t2 → (co x a0 q).2 = quiet ∧
      cdecide (S x a0 q).c (q % 384) =
        decide (q+1 = tim (J0 a0+i) ∨ q+1 = (zn a0 i).t1+xlag (J0 a0+i))) ∧
    Wait2Spec a0 i (zn a0 i).t2 (S x a0 (zn a0 i).t2).c ∧
    (∀ q, b ≤ q → q ≤ 2^(J0 a0+i) → (S x a0 q).c = (S x a0 b).c) := by
  have hJ : 33 ≤ J0 a0 := by unfold J0; omega
  have g := good_zn a0 h8 i
  have glo := g.lo
  rw [zn_J] at glo
  have to := t_order a0 h8 i
  have kr := kap_range (J0 a0+i)
  have et : tim (J0 a0+i) = 2^(J0 a0+i)+kap (J0 a0+i) := rfl
  have b33 : 2^33 ≤ 2^(J0 a0+i) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨xc,xr,xm,xt⟩ := xlag_count a0 h8 i
  have pb := Nat.two_pow_pos (J0 a0+i-1)
  have cl := climb2 x a0
    (fun q c => PreSpec a0 i q c ∧ (q ≤ 2^(J0 a0+i) → c = (S x a0 b).c))
    (fun q c o => o = quiet ∧ cdecide c (q % 384) =
      decide (q+1 = tim (J0 a0+i) ∨ q+1 = (zn a0 i).t1+xlag (J0 a0+i)))
    (b-1) (zn a0 i).t2
    (by
      rw [show b-1+1 = b by omega]
      exact ⟨⟨fun _ => ⟨hm,hg,hj⟩,fun h => by omega,fun h => by omega,fun h => by omega⟩,
        fun _ => rfl⟩)
    (by
      intro q c l u p live pulse
      obtain ⟨⟨p1,p2,p3,p4⟩,same⟩ := p
      rcases Nat.lt_trichotomy q (2^(J0 a0+i)) with c1 | c1 | c1
      · obtain ⟨m,gg,j⟩ := p1 (by omega)
        rw [(idle_seg x a0 h8 i q c m gg j (by omega) live pulse).1 c1]
        refine ⟨⟨⟨fun _ => ⟨m,gg,j⟩,fun h => by omega,fun h => by omega,fun h => by omega⟩,
          fun _ => same (by omega)⟩,rfl,?_⟩
        rw [cdecide_quiet c _ (.inr (.inl m)),decide_eq_false (by omega)]
      · obtain ⟨m,gg,j⟩ := p1 (by omega)
        obtain ⟨r1,r2,r3,r4⟩ := (idle_seg x a0 h8 i q c m gg j (by omega) live pulse).2 c1
        refine ⟨⟨⟨fun h => by omega,fun _ _ => ⟨r1,r2,r3⟩,fun h => by omega,fun h => by omega⟩,
          fun h => by omega⟩,r4,?_⟩
        rw [cdecide_quiet c _ (.inr (.inl m)),decide_eq_false (by omega)]
      · rcases Nat.lt_or_ge q (tim (J0 a0+i)) with c2 | c2
        · obtain ⟨m,gg,j⟩ := p2 c1 c2
          obtain ⟨s1,s2,s3⟩ := armed_seg (J0 a0+i) q c (by omega) m c1 c2 (heard x a0 q) live pulse
          have dd : cdecide c (q % 384) =
              decide (q+1 = tim (J0 a0+i) ∨ q+1 = (zn a0 i).t1+xlag (J0 a0+i)) := by
            rw [s3]; exact decide_eq_decide.mpr (by omega)
          rcases Nat.lt_or_ge (q+1) (tim (J0 a0+i)) with c3 | c3
          · rw [s1 c3]
            exact ⟨⟨⟨fun h => by omega,fun _ _ => ⟨m,gg,j⟩,fun h => by omega,fun h => by omega⟩,
              fun h => by omega⟩,rfl,dd⟩
          · rw [s2 (by omega)]
            exact ⟨⟨⟨fun h => by omega,fun h => by omega,fun _ _ => ⟨rfl,gg,j⟩,
              fun h => by omega⟩,fun h => by omega⟩,rfl,dd⟩
        · rcases Nat.lt_trichotomy q (zn a0 i).t1 with c3 | c3 | c3
          · obtain ⟨m,gg,j⟩ := p3 c2 (by omega)
            rw [(wait1_seg x a0 h8 fit i q c m j al c2 live pulse).1 c3]
            refine ⟨⟨⟨fun h => by omega,fun h => by omega,fun _ _ => ⟨m,gg,j⟩,fun h => by omega⟩,
              fun h => by omega⟩,rfl,?_⟩
            rw [cdecide_quiet c _ (.inr (.inr (.inl m))),decide_eq_false (by omega)]
          · obtain ⟨m,gg,j⟩ := p3 c2 (by omega)
            rw [(wait1_seg x a0 h8 fit i q c m j al c2 live pulse).2 c3]
            refine ⟨⟨⟨fun h => by omega,fun h => by omega,fun h => by omega,
              fun _ => ⟨rfl,gg,j,?_⟩⟩,fun h => by omega⟩,rfl,?_⟩
            · show (if c.j4.val = 1 then (17 : Fin 18) else 5).val = _
              rw [c3,←xc,j]
              split <;> rfl
            · rw [cdecide_quiet c _ (.inr (.inr (.inl m))),decide_eq_false (by omega)]
          · have w2 := wait2_seg x a0 h8 fit i q c (p4 c3) al c3 live pulse
            obtain ⟨r1,r2⟩ := w2.1 u
            refine ⟨⟨⟨fun h => by omega,fun h => by omega,fun h => by omega,fun _ => r1⟩,
              fun h => by omega⟩,r2,?_⟩
            rw [w2.2.2 (by omega)]
            exact decide_eq_decide.mpr (by omega))
  refine ⟨fun q l u => cl.2 q (by omega) u,
    (cl.1 (zn a0 i).t2 (by omega) (Nat.le_refl _)).1.2.2.2 to,
    fun q l u => (cl.1 q (by omega) (by omega)).2 u⟩

#print axioms enter
end

/-! ### One generation -/

/-- The registers that fix the phases of the interpreter in generation `k`. -/
structure Phases (z : Z) (k : Nat) (c : Ctl) : Prop where
  g : c.g.val = z.J % 3
  j4 : c.j4.val = z.J % 4
  cur : c.cur = decide (k % 2 = 1)
  g0 : c.g0 = decide (k = 0)

theorem GenReg.phases {z : Z} {k q : Nat} {c : Ctl} (r : GenReg z k q c) : Phases z k c :=
  ⟨r.g,r.j4,r.cur,r.g0⟩

section
variable (x : Frame) (a0 : Nat)

/-- The slot in which generation `k` of zone `i` starts: the second park
echo, or the herald of the generation before. -/
def hs (i : Nat) : Nat → Nat
  | 0 => (zn a0 i).t2
  | k+1 => her (zn a0 i) k

omit x in
theorem hs_zero (i : Nat) : hs a0 i 0 = (zn a0 i).t2 := rfl
omit x in
theorem hs_succ (i k : Nat) : hs a0 i (k+1) = her (zn a0 i) k := rfl

/-- The offset of the first sample of a generation from its start. -/
def roff (i : Nat) : Nat → Nat
  | 0 => 12+3*((J0 a0+i+2)%3)
  | _+1 => 9

/-- What the control part holds in the slot where a generation starts. -/
def FireSpec (i : Nat) : Nat → Ctl → Prop
  | 0,c => Wait2Spec a0 i (zn a0 i).t2 c
  | k+1,c => ActSpec x a0 (zn a0 i) k (her (zn a0 i) k) c

/-- The device in the slot where generation `k` of zone `i` starts: all
earlier frames had a move, the interpreter has finished and holds the
header of the frame to be read. -/
structure AtR (i k : Nat) : Prop where
  kl : k ≤ p2 (zn a0 i)
  run : Board.running x ((zn a0 i).N+k) = true
  core : Rep (S x a0 (hs a0 i k)).d
    (.done (frame x ((zn a0 i).N+k)).state (frame x ((zn a0 i).N+k)).bit)
  l1 : (S x a0 (hs a0 i k)).hold = false
  l2 : (S x a0 (hs a0 i k)).l2 = false
  ctl : FireSpec x a0 i k (S x a0 (hs a0 i k)).c

variable (h8 : 8 ≤ a0) (fit : 8192*(x.row.length+2) ≤ dly (J0 a0))
include h8

omit x in
/-- Slots of a zone from its second park echo to a herald. -/
theorem zone_between (i k q : Nat) (kl : k ≤ p2 (zn a0 i)) (lo : (zn a0 i).t2 < q)
    (hi : q ≤ her (zn a0 i) k) : InZone (J0 a0+i) q := by
  have g := good_zn a0 h8 i
  have glo := g.lo
  have to := t_order a0 h8 i
  have sp := span g k (dly (zn a0 i).J) (by omega) (by omega)
  have eh : her (zn a0 i) k = mk (zn a0 i) k+dly (zn a0 i).J := rfl
  rw [←zn_J]; unfold InZone; omega

omit x in
theorem hs_order (i k : Nat) (kl : k ≤ p2 (zn a0 i)) :
    (zn a0 i).t2 ≤ hs a0 i k ∧ hs a0 i k+1600 ≤ mk (zn a0 i) k ∧
    mk (zn a0 i) k < her (zn a0 i) k ∧ 2^(J0 a0) ≤ hs a0 i k ∧
    mk (zn a0 i) k ≤ hs a0 i k+1801 := by
  have g := good_zn a0 h8 i
  have big := dly_big _ g.big
  have yr := yy_range (zn a0 i).J
  have eh : ∀ j, her (zn a0 i) j = mk (zn a0 i) j+dly (zn a0 i).J := fun _ => rfl
  have ep : per (zn a0 i) = dly (zn a0 i).J+1600 := rfl
  have e0 : mk (zn a0 i) 0 = (zn a0 i).t2+yy (zn a0 i).J := by unfold mk; omega
  have glo := g.lo
  have to := t_order a0 h8 i
  have pl := Nat.pow_le_pow_right (show 0 < 2 by decide) (show J0 a0 ≤ (zn a0 i).J by rw [zn_J]; omega)
  cases k with
  | zero =>
    have := eh 0
    exact ⟨Nat.le_refl _,by show (zn a0 i).t2+1600 ≤ _; omega,by omega,
      by show _ ≤ (zn a0 i).t2; omega,by show _ ≤ (zn a0 i).t2+1801; omega⟩
  | succ k =>
    have := eh k; have := eh (k+1)
    have ms := mk_succ (zn a0 i) k
    have mm := mk_mono (zn a0 i) (Nat.zero_le k)
    exact ⟨by show _ ≤ her (zn a0 i) k; omega,by show her (zn a0 i) k+1600 ≤ _; omega,by omega,
      by show _ ≤ her (zn a0 i) k; omega,by show _ ≤ her (zn a0 i) k+1801; omega⟩

include fit

set_option maxHeartbeats 1000000 in
/-- Phases, offsets and clean samples of a generation. -/
theorem gen_geom (i k : Nat) (kl : k ≤ p2 (zn a0 i)) :
    (hs a0 i k+roff a0 i k) % 384 =
      rph ((J0 a0+i) % 3) ((J0 a0+i) % 4) (decide (k = 0)) (decide (k % 2 = 1)) ∧
    (mk (zn a0 i) k+9) % 384 = wpre ((J0 a0+i) % 3) (decide (k % 2 = 1))+1 ∧
    0 < roff a0 i k ∧ roff a0 i k ≤ 384 ∧
    hs a0 i k+roff a0 i k+1538 ≤ mk (zn a0 i) k+9 ∧
    mk (zn a0 i) k+9 ≤ hs a0 i k+roff a0 i k+1921 ∧
    ∀ j, 1536*j ≤ dly (zn a0 i).J → heard x a0 (hs a0 i k+roff a0 i k+384*j) =
      (alive x ((zn a0 i).N+k) && wbit x ((zn a0 i).N+k) j) := by
  have g := good_zn a0 h8 i
  have yr := yy_range (zn a0 i).J
  have res := g.res
  have ec := ech_cases (J0 a0+i)
  have gl : (J0 a0+i) % 3 < 3 := Nat.mod_lt _ (by decide)
  have gl2 : (J0 a0+i+2) % 3 < 3 := Nat.mod_lt _ (by decide)
  have k2 : k % 2 < 2 := Nat.mod_lt _ (by decide)
  have dm := dly_mod (zn a0 i).J
  have eh : ∀ j, her (zn a0 i) j = mk (zn a0 i) j+dly (zn a0 i).J := fun _ => rfl
  have ep : per (zn a0 i) = dly (zn a0 i).J+1600 := rfl
  have mmk := mk_mod g k
  rw [zn_J] at res mmk
  have wp : (mk (zn a0 i) k+9) % 384 = wpre ((J0 a0+i) % 3) (decide (k % 2 = 1))+1 := by
    rw [wpre_eq]; split at mmk <;> omega
  cases k with
  | zero =>
    have e0 : mk (zn a0 i) 0 = (zn a0 i).t2+yy (zn a0 i).J := by unfold mk; omega
    refine ⟨?_,wp,by show 0 < 12+3*((J0 a0+i+2)%3); omega,
      by show 12+3*((J0 a0+i+2)%3) ≤ 384; omega,
      by show (zn a0 i).t2+(12+3*((J0 a0+i+2)%3))+1538 ≤ _; omega,
      by show _ ≤ (zn a0 i).t2+(12+3*((J0 a0+i+2)%3))+1921; omega,fun j jl => ?_⟩
    · show ((zn a0 i).t2+(12+3*((J0 a0+i+2)%3))) % 384 = _
      rw [show decide (0 = 0) = true from rfl,rph_first]; omega
    · show heard x a0 ((zn a0 i).t2+(12+3*((J0 a0+i+2)%3))+384*j) = _
      rw [heard_eq x a0 _ (by omega),←Nat.add_assoc,hear_parked x a0 h8 fit i j jl]
      rfl
  | succ k =>
    have mm := mk_mod g k
    have ms := mk_succ (zn a0 i) k
    have := eh k
    have k2' : k % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [zn_J] at mm
    have hr : her (zn a0 i) k % 384 = 137+3*((J0 a0+i)%3)+192*(k%2) := by
      split at mm <;> omega
    refine ⟨?_,wp,by show (0:Nat) < 9; decide,by show (9:Nat) ≤ 384; decide,
      by show her (zn a0 i) k+9+1538 ≤ _; omega,
      by show _ ≤ her (zn a0 i) k+9+1921; omega,fun j jl => ?_⟩
    · show (her (zn a0 i) k+9) % 384 = _
      rw [show decide (k+1 = 0) = false from decide_eq_false (by omega),rph_later]; omega
    · show heard x a0 (her (zn a0 i) k+9+384*j) = _
      rw [heard_eq x a0 _ (by omega),hear_data x a0 h8 fit i k j (by omega) jl]
      rfl

set_option maxHeartbeats 1000000 in
/-- A generation starts: the control part goes to the pending marker and
the interpreter is restarted on the frame. -/
theorem fire_live (i k : Nat) (ar : AtR x a0 i k)
    (adv : (advance (frame x ((zn a0 i).N+k))).isSome = true) :
    PendSpec (zn a0 i) k (hs a0 i k+1) (S x a0 (hs a0 i k+1)).c ∧
    Rep (S x a0 (hs a0 i k+1)).d (Serial.init (frame x ((zn a0 i).N+k))) ∧
    (S x a0 (hs a0 i k+1)).hold = false ∧ (S x a0 (hs a0 i k+1)).l2 = false ∧
    (co x a0 (hs a0 i k)).2.alarm = false ∧
    cdecide (S x a0 (hs a0 i k)).c (hs a0 i k % 384) = false := by
  obtain ⟨kl,run,core,l1,l2,ctl⟩ := ar
  have li := live_iff (S x a0 (hs a0 i k)).d _ core
  have lv : live (S x a0 (hs a0 i k)).d = true := li.1.mpr adv
  have ho := hs_order a0 h8 i k kl
  have g := good_zn a0 h8 i
  have key : ∀ r : Ctl × Out, co x a0 (hs a0 i k) = r → r.2 = ⟨false,true⟩ →
      (S x a0 (hs a0 i k+1)).c = r.1 ∧
      Rep (S x a0 (hs a0 i k+1)).d (Serial.init (frame x ((zn a0 i).N+k))) ∧
      (S x a0 (hs a0 i k+1)).hold = false ∧ (S x a0 (hs a0 i k+1)).l2 = false ∧
      (co x a0 (hs a0 i k)).2.alarm = false := by
    intro r e o
    have rs : (co x a0 (hs a0 i k)).2.rst = true := by rw [e,o]
    obtain ⟨d1,d2,d3⟩ := S_reset x a0 _ rs
    exact ⟨by rw [S_c,e],by rw [d1]; exact li.2 lv,d2,d3,by rw [e,o]⟩
  cases k with
  | zero =>
    simp only [hs_zero] at *
    have to := t_order a0 h8 i
    have w2 := wait2_seg x a0 h8 fit i (zn a0 i).t2 _ ctl run to true
      (decide ((zn a0 i).t2 = E0 a0-1))
    have fire := (w2.2.1 rfl).1
    have cz : co x a0 (zn a0 i).t2 = cstep (S x a0 (zn a0 i).t2).c ((zn a0 i).t2 % 384)
        (heard x a0 (zn a0 i).t2) true (decide ((zn a0 i).t2 = E0 a0-1)) := by
      unfold co; rw [lv]
    obtain ⟨c1,c2,c3,c4,c5⟩ := key _ (cz.trans fire) rfl
    obtain ⟨hm,hg,hj,ht⟩ := ctl
    obtain ⟨_,xr,_,xt⟩ := xlag_count a0 h8 i
    have hs0 := her0_stp g
    have ks := k0_spec g
    have pr := p_range (zn a0 i)
    have yr := yy_range (zn a0 i).J
    have e0 : mk (zn a0 i) 0 = (zn a0 i).t2+yy (zn a0 i).J := by unfold mk; omega
    have eh : her (zn a0 i) 0 = mk (zn a0 i) 0+dly (zn a0 i).J := rfl
    refine ⟨?_,c2,c3,c4,c5,?_⟩
    · rw [c1]
      refine ⟨rfl,⟨by rw [zn_J]; exact hg,by rw [zn_J]; exact hj,rfl,?_,rfl,?_⟩,?_⟩
      · exact (decide_eq_false (by omega)).symm
      · show ((0 : Fin 6)).val = pcv (zn a0 i) 0
        unfold pcv; rw [if_pos (by omega)]; rfl
      · show ((5 : Fin 18)).val = _
        have e5 : ((5 : Fin 18)).val = 5 := rfl
        rw [e5]; omega
    · rw [w2.2.2 (Nat.le_refl _)]
      exact decide_eq_false (by omega)
  | succ k =>
    simp only [hs_succ] at *
    have eh : her (zn a0 i) k = mk (zn a0 i) k+dly (zn a0 i).J := rfl
    have big := dly_big _ g.big
    have fire := ((act_seg x a0 h8 fit i k (her (zn a0 i) k) _ ctl (by omega) run (by omega)
      (Nat.le_refl _) true (decide (her (zn a0 i) k = E0 a0-1))).2 rfl).1
    have cz : co x a0 (her (zn a0 i) k) = cstep (S x a0 (her (zn a0 i) k)).c
        (her (zn a0 i) k % 384) (heard x a0 (her (zn a0 i) k)) true
        (decide (her (zn a0 i) k = E0 a0-1)) := by
      unfold co; rw [lv]
    obtain ⟨c1,c2,c3,c4,c5⟩ := key _ cz fire.2
    exact ⟨by rw [c1]; exact fire.1,c2,c3,c4,c5,cdecide_quiet _ _ (.inr (.inr (.inr (.inl ctl.mode))))⟩

set_option maxHeartbeats 1000000 in
/-- A generation that is not the last of its zone: the marker, a park pulse
if it is due, and then the shift register up to the herald. -/
theorem ctl_mid (i k : Nat) (kl : k < p2 (zn a0 i))
    (sp : PendSpec (zn a0 i) k (hs a0 i k+1) (S x a0 (hs a0 i k+1)).c)
    (al : alive x ((zn a0 i).N+k+1) = true) :
    (∀ q, hs a0 i k < q → q < her (zn a0 i) k → (co x a0 q).2 = quiet ∧
      cdecide (S x a0 q).c (q % 384) = decide (q+1 = mk (zn a0 i) k ∨
        ((k = p1 (zn a0 i) ∨ k = p2 (zn a0 i)) ∧ q+1 = pul (zn a0 i) k))) ∧
    ActSpec x a0 (zn a0 i) k (her (zn a0 i) k) (S x a0 (her (zn a0 i) k)).c ∧
    (∀ q, hs a0 i k < q → q ≤ her (zn a0 i) k → Phases (zn a0 i) k (S x a0 q).c) := by
  have ho := hs_order a0 h8 i k (by omega)
  have g := good_zn a0 h8 i
  have alN : alive x (zn a0 i).N = true := alive_down x (by omega) al
  have ep : pul (zn a0 i) k = mk (zn a0 i) k-3-3*((zn a0 i).J%3) := rfl
  have cl := climb2 x a0
    (fun q c => (q+1 ≤ mk (zn a0 i) k → PendSpec (zn a0 i) k q c) ∧
      (mk (zn a0 i) k ≤ q → ActSpec x a0 (zn a0 i) k q c))
    (fun q c o => o = quiet ∧ cdecide c (q % 384) = decide (q+1 = mk (zn a0 i) k ∨
        ((k = p1 (zn a0 i) ∨ k = p2 (zn a0 i)) ∧ q+1 = pul (zn a0 i) k)))
    (hs a0 i k) (her (zn a0 i) k)
    ⟨fun _ => sp,fun h => by omega⟩
    (by
      intro q c l u p live pulse
      obtain ⟨pp,pa⟩ := p
      rcases Nat.lt_trichotomy (q+1) (mk (zn a0 i) k) with c1 | c1 | c1
      · have zq := zone_between a0 h8 i k q (by omega) (by omega) (by omega)
        obtain ⟨r1,r2,r3⟩ :=
          (pend_seg x a0 h8 i k q c (pp (by omega)) (by omega) alN zq live pulse).1 c1
        refine ⟨⟨fun _ => r1,fun h => by omega⟩,r2,?_⟩
        rw [r3]
        exact decide_eq_decide.mpr ⟨fun h => .inr h,fun h => h.elim (fun e => by omega) id⟩
      · have zq := zone_between a0 h8 i k q (by omega) (by omega) (by omega)
        obtain ⟨r1,r2,_,r4⟩ :=
          (pend_seg x a0 h8 i k q c (pp (by omega)) (by omega) alN zq live pulse).2 c1
        refine ⟨⟨fun h => by omega,fun _ => r4 (by omega)⟩,r1,?_⟩
        rw [r2]; exact (decide_eq_true (.inl c1)).symm
      · have as := pa (by omega)
        obtain ⟨r1,r2⟩ :=
          (act_seg x a0 h8 fit i k q c as kl al (by omega) (by omega) live pulse).1 u
        refine ⟨⟨fun h => by omega,fun _ => r1⟩,r2,?_⟩
        rw [cdecide_quiet c _ (.inr (.inr (.inr (.inl as.mode))))]
        exact (decide_eq_false (by omega)).symm)
  refine ⟨fun q l u => cl.2 q l u,(cl.1 _ (by omega) (Nat.le_refl _)).2 (by omega),
    fun q l u => ?_⟩
  obtain ⟨pp,pa⟩ := cl.1 q l u
  rcases Nat.lt_or_ge q (mk (zn a0 i) k) with c1 | c1
  · exact (pp (by omega)).reg.phases
  · exact (pa c1).reg.phases

set_option maxHeartbeats 2000000 in
/-- The last generation of a zone: the marker with its park pulse, then
idle to the next clock echo, its pulse, the two park echoes and the dummy
marker of the next zone. -/
theorem ctl_last (i : Nat)
    (sp : PendSpec (zn a0 i) (p2 (zn a0 i)) (hs a0 i (p2 (zn a0 i))+1)
      (S x a0 (hs a0 i (p2 (zn a0 i))+1)).c)
    (al : alive x ((zn a0 i).N+p2 (zn a0 i)+1) = true) :
    (∀ q, hs a0 i (p2 (zn a0 i)) < q → q < (zn a0 (i+1)).t2 → (co x a0 q).2 = quiet ∧
      cdecide (S x a0 q).c (q % 384) =
        decide (q+1 = mk (zn a0 i) (p2 (zn a0 i)) ∨ q+1 = pul (zn a0 i) (p2 (zn a0 i)) ∨
          q+1 = tim (J0 a0+(i+1)) ∨ q+1 = (zn a0 (i+1)).t1+xlag (J0 a0+(i+1)))) ∧
    FireSpec x a0 (i+1) 0 (S x a0 (zn a0 (i+1)).t2).c ∧
    (∀ q, hs a0 i (p2 (zn a0 i)) < q → q ≤ her (zn a0 i) (p2 (zn a0 i)) →
      Phases (zn a0 i) (p2 (zn a0 i)) (S x a0 q).c) := by
  have ho := hs_order a0 h8 i (p2 (zn a0 i)) (Nat.le_refl _)
  have g := good_zn a0 h8 i
  have alN : alive x (zn a0 i).N = true := alive_down x (by omega) al
  have ep : pul (zn a0 i) (p2 (zn a0 i)) =
      mk (zn a0 i) (p2 (zn a0 i))-3-3*((zn a0 i).J%3) := rfl
  have mb := mk_big g (p2 (zn a0 i))
  have sp2 := span g (p2 (zn a0 i)) (dly (zn a0 i).J) (by omega) (by omega)
  have eh : her (zn a0 i) (p2 (zn a0 i)) = mk (zn a0 i) (p2 (zn a0 i))+dly (zn a0 i).J := rfl
  have e2 : 2^(zn a0 i).J = 2^(J0 a0+i) := by rw [zn_J]
  have s2 : 2^(J0 a0+(i+1)) = 2*2^(J0 a0+i) := by
    rw [show J0 a0+(i+1) = (J0 a0+i)+1 by omega,Nat.pow_succ]; omega
  have et : tim (J0 a0+(i+1)) = 2^(J0 a0+(i+1))+kap (J0 a0+(i+1)) := rfl
  have kr := kap_range (J0 a0+(i+1))
  have g' := good_zn a0 h8 (i+1)
  have glo' := g'.lo
  rw [zn_J] at glo'
  have cl := climb2 x a0 (fun q c => PendSpec (zn a0 i) (p2 (zn a0 i)) q c)
    (fun q c o => o = quiet ∧
      cdecide c (q % 384) = decide (q+1 = pul (zn a0 i) (p2 (zn a0 i))))
    (hs a0 i (p2 (zn a0 i))) (mk (zn a0 i) (p2 (zn a0 i))-1) sp
    (by
      intro q c l u p live pulse
      have zq := zone_between a0 h8 i (p2 (zn a0 i)) q (Nat.le_refl _) (by omega) (by omega)
      obtain ⟨r1,r2,r3⟩ :=
        (pend_seg x a0 h8 i _ q c p (Nat.le_refl _) alN zq live pulse).1 (by omega)
      refine ⟨r1,r2,?_⟩
      rw [r3]
      exact decide_eq_decide.mpr ⟨fun h => h.2,fun h => ⟨.inr rfl,h⟩⟩)
  -- the slot before the marker
  have atm := cl.1 (mk (zn a0 i) (p2 (zn a0 i))-1) (by omega) (Nat.le_refl _)
  have zqm := zone_between a0 h8 i (p2 (zn a0 i)) (mk (zn a0 i) (p2 (zn a0 i))-1)
    (Nat.le_refl _) (by omega) (by omega)
  obtain ⟨f1,f2,f3,_⟩ := (pend_seg x a0 h8 i _ _ _ atm (Nat.le_refl _) alN zqm
    (live (S x a0 (mk (zn a0 i) (p2 (zn a0 i))-1)).d)
    (decide (mk (zn a0 i) (p2 (zn a0 i))-1 = E0 a0-1))).2 (by omega)
  obtain ⟨fm,fg,fj,fc,f0⟩ := f3 rfl
  have sm : S x a0 (mk (zn a0 i) (p2 (zn a0 i))) =
      S x a0 (mk (zn a0 i) (p2 (zn a0 i))-1+1) := by
    rw [show mk (zn a0 i) (p2 (zn a0 i))-1+1 = mk (zn a0 i) (p2 (zn a0 i)) by omega]
  have en := enter x a0 h8 fit (i+1) (mk (zn a0 i) (p2 (zn a0 i)))
    (by rw [show J0 a0+(i+1)-1 = J0 a0+i by omega]; omega) (by omega)
    (by rw [sm,S_c]; exact fm)
    (by rw [sm,S_c]; show (cstep _ _ _ _ _).1.g.val = _; rw [fg]; omega)
    (by rw [sm,S_c]; show (cstep _ _ _ _ _).1.j4.val = _; rw [fj]; omega)
    (by rw [zn_N]; exact al)
  refine ⟨fun q l u => ?_,en.2.1,fun q l u => ?_⟩
  · rcases Nat.lt_trichotomy (q+1) (mk (zn a0 i) (p2 (zn a0 i))) with c1 | c1 | c1
    · obtain ⟨o1,o2⟩ := cl.2 q l (by omega)
      refine ⟨o1,?_⟩
      rw [o2]; exact decide_eq_decide.mpr (by omega)
    · have eq : q = mk (zn a0 i) (p2 (zn a0 i))-1 := by omega
      rw [eq]
      refine ⟨f1,?_⟩
      rw [f2]
      exact (decide_eq_true (.inl (by omega))).symm
    · obtain ⟨o1,o2⟩ := en.1 q (by omega) u
      refine ⟨o1,?_⟩
      rw [o2]; exact decide_eq_decide.mpr (by omega)
  · rcases Nat.lt_or_ge q (mk (zn a0 i) (p2 (zn a0 i))) with c1 | c1
    · exact (cl.1 q l (by omega)).reg.phases
    · rw [en.2.2 q c1 (by omega),sm,S_c]
      exact ⟨by show (cstep _ _ _ _ _).1.g.val = _; rw [fg,zn_J],
        by show (cstep _ _ _ _ _).1.j4.val = _; rw [fj,zn_J],fc,f0⟩

set_option maxHeartbeats 2000000 in
/-- The interpreter through one generation: it decides the writes of the
next word, bit by bit, and ends holding the header of the next frame. -/
theorem data_gen (i k : Nat) (kl : k ≤ p2 (zn a0 i))
    (run : Board.running x ((zn a0 i).N+k+1) = true) (pos : 0 < x.row.length)
    (start : Rep (S x a0 (hs a0 i k+1)).d (Serial.init (frame x ((zn a0 i).N+k))) ∧
      (S x a0 (hs a0 i k+1)).hold = false ∧ (S x a0 (hs a0 i k+1)).l2 = false)
    (quiet : ∀ q, hs a0 i k < q → q < her (zn a0 i) k → (co x a0 q).2.rst = false)
    (ph : ∀ q, hs a0 i k < q → q ≤ her (zn a0 i) k → Phases (zn a0 i) k (S x a0 q).c) :
    (∀ q, hs a0 i k < q → q ≤ her (zn a0 i) k →
      ((decide (q % 384 = wpre (S x a0 q).c.g.val (S x a0 q).c.cur) && (S x a0 q).l2) = true ↔
        ∃ j, q+1 = mk (zn a0 i) k+9+384*j ∧ wbit x ((zn a0 i).N+k+1) j = true)) ∧
    Rep (S x a0 (her (zn a0 i) k)).d (.done (frame x ((zn a0 i).N+k+1)).state
      (frame x ((zn a0 i).N+k+1)).bit) ∧
    (S x a0 (her (zn a0 i) k)).hold = false ∧ (S x a0 (her (zn a0 i) k)).l2 = false := by
  obtain ⟨hrp,hwp,o0,o1,w0,w1,clean⟩ := gen_geom x a0 h8 fit i k kl
  have ho := hs_order a0 h8 i k kl
  have g := good_zn a0 h8 i
  have f := fits g x.row.length (Nat.le_trans fit (dly_mono a0 h8 i))
  have eh : her (zn a0 i) k = mk (zn a0 i) k+dly (zn a0 i).J := rfl
  have sz := size_frame x ((zn a0 i).N+k)
  have sz1 := size_frame x ((zn a0 i).N+k+1)
  have run0 : Board.running x ((zn a0 i).N+k) = true := alive_down x (by omega) run
  have adv : advance (frame x ((zn a0 i).N+k)) = some (frame x ((zn a0 i).N+k+1)) := by
    apply frame_adv
    have r := run
    rw [Board.running,Bool.and_eq_true] at r
    exact r.2
  have ne : (frame x ((zn a0 i).N+k)).row ≠ [] := by
    intro z; rw [z,List.length_nil] at sz; omega
  have zj := zn_J a0 i
  have al := data_run (fun q => (S x a0 q).d) (fun q => (S x a0 q).hold)
    (fun q => (S x a0 q).l2) (heard x a0) (hs a0 i k) (her (zn a0 i) k-hs a0 i k)
    (rph ((J0 a0+i) % 3) ((J0 a0+i) % 4) (decide (k = 0)) (decide (k % 2 = 1))) (roff a0 i k)
    (fun k' p l => by
      have sd := S_data x a0 (hs a0 i k+k') (quiet _ (by omega) (by omega))
      have pq := ph (hs a0 i k+k') (by omega) (by omega)
      rw [S_sampling,pq.g,pq.j4,pq.cur,pq.g0,zj] at sd
      simp only [decide_eq_true_eq] at sd
      exact sd)
    _ start ⟨o0,o1⟩ hrp
  have word : ∀ k', 0 < k' → k' ≤ her (zn a0 i) k-hs a0 i k → _ := fun k' p l =>
    data_word (frame x ((zn a0 i).N+k)) (frame x ((zn a0 i).N+k+1)) adv ne (by omega)
      (fun j => heard x a0 (hs a0 i k+roff a0 i k+384*j))
      (fun j hj => by
        show heard x a0 (hs a0 i k+roff a0 i k+384*j) = _
        rw [clean j (by omega)]
        show (Board.running x ((zn a0 i).N+k) && _) = _
        rw [run0]; rfl)
      (by
        show heard x a0 (hs a0 i k+roff a0 i k+384*(3*(frame x ((zn a0 i).N+k)).row.length)) = _
        rw [clean _ (by omega)]
        show (Board.running x ((zn a0 i).N+k) && _) = _
        rw [run0]
        exact Serial.outside _ _ (Nat.le_refl _))
      (al k' p l) (hs a0 i k) (mk (zn a0 i) k+9-hs a0 i k)
      (wpre ((J0 a0+i) % 3) (decide (k % 2 = 1)))
      (by rw [show hs a0 i k+(mk (zn a0 i) k+9-hs a0 i k) = mk (zn a0 i) k+9 by omega]; exact hwp)
      ⟨by omega,by omega⟩
  constructor
  · intro q l u
    have w := (word (q-hs a0 i k) (by omega) (by omega)).1
    have pq := ph q l u
    rw [show hs a0 i k+(q-hs a0 i k) = q by omega] at w
    rw [pq.g,pq.cur,zj,w]
    constructor
    · rintro ⟨j,e,b⟩
      exact ⟨j,by omega,b⟩
    · rintro ⟨j,e,b⟩
      exact ⟨j,by omega,b⟩
  · have w := (word (her (zn a0 i) k-hs a0 i k) (by omega) (Nat.le_refl _)).2 (by omega)
    rw [show hs a0 i k+(her (zn a0 i) k-hs a0 i k) = her (zn a0 i) k by omega] at w
    exact w

#print axioms gen_geom
#print axioms fire_live
#print axioms ctl_mid
#print axioms ctl_last
#print axioms data_gen
end
end CA.Echo.Zone
