import ZoneSchedule
import Epoch
import Launch
import Serial

/-! # The prescribed write stream of the zone schedule

The stream is specified from the frames of the interpreter. It is used
only to prove the invariant: the controller never sees it. This file
defines it and classifies every write by its zone and its slot class. -/
namespace CA.Echo.Zone
open CA.Echo.Port CA.Echo.Reuse CA.Diagonal.Pair CA.Diagonal.Pair.Echo Stream15

/-! ### The echo of a stream -/

theorem fold_zero (L : List Nat) (f : Nat → Bool) (h : ∀ m ∈ L, f m = false) :
    fold L f = false := by
  induction L with
  | nil => rfl
  | cons m ms ih =>
    rw [fold,h m (by simp),ih (fun j hj => h j (by simp [hj]))]
    rfl

theorem fold_single (L : List Nat) (f : Nat → Bool) (m0 : Nat) (nd : L.Nodup)
    (mem : m0 ∈ L) (on : f m0 = true) (off : ∀ m ∈ L, m ≠ m0 → f m = false) :
    fold L f = true := by
  induction L with
  | nil => simp at mem
  | cons m ms ih =>
    rw [List.nodup_cons] at nd
    rw [fold]
    rcases List.mem_cons.mp mem with e | e
    · subst e
      rw [on,fold_zero ms f (fun j hj => off j (by simp [hj]) (fun e => nd.1 (e ▸ hj)))]
      rfl
    · rw [off m (by simp) (fun e' => nd.1 (e' ▸ e)),ih nd.2 e (fun j hj => off j (by simp [hj]))]
      rfl

theorem history_nodup (W : Stream) (q : Nat) : (history W q).Nodup :=
  (history_order W q).imp (fun h => Nat.ne_of_gt h)

/-- No earlier write at a power-of-two distance: the echo is zero. -/
theorem echo_none (W : Stream) (q : Nat)
    (h : ∀ m a, W m = true → q = m+2^a → False) : echo (history W q) q = false := by
  apply fold_zero
  intro m hm
  obtain ⟨lt,w⟩ := (in_history W q m).mp hm
  apply Bool.eq_false_iff.mpr
  intro t
  obtain ⟨_,a,e⟩ := (tap_spec q m).mp t
  exact h m a w (by omega)

/-- Exactly one earlier write at a power-of-two distance: the echo is one. -/
theorem echo_one (W : Stream) (q m0 a0 : Nat) (w : W m0 = true) (e : q = m0+2^a0)
    (uniq : ∀ m a, W m = true → q = m+2^a → m = m0) : echo (history W q) q = true := by
  have pos := Nat.two_pow_pos a0
  apply fold_single _ _ m0 (history_nodup W q) ((in_history W q m0).mpr ⟨by omega,w⟩)
  · exact (tap_spec q m0).mpr ⟨by omega,a0,by omega⟩
  · intro m hm ne
    obtain ⟨lt,wm⟩ := (in_history W q m).mp hm
    apply Bool.eq_false_iff.mpr
    intro t
    obtain ⟨_,a,ea⟩ := (tap_spec q m).mp t
    exact ne (uniq m a wm (by omega))

/-- Residue of a power of two modulo 384. -/
theorem pow_res (a : Nat) :
    (a < 7 ∧ 2^a < 128 ∧ (2^a = 1 ∨ 2^a = 2 ∨ 2^a = 4 ∨ 2^a = 8 ∨ 2^a = 16 ∨ 2^a = 32 ∨ 2^a = 64)) ∨
    (7 ≤ a ∧ a % 2 = 1 ∧ 2^a % 384 = 128) ∨ (8 ≤ a ∧ a % 2 = 0 ∧ 2^a % 384 = 256) := by
  rcases Nat.lt_or_ge a 7 with s | b
  · left
    refine ⟨s,?_,?_⟩
    · exact Nat.pow_lt_pow_right (by decide) s
    · have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
      rcases this with e | e | e | e | e | e | e <;> subst e <;> simp
  · right
    rcases Nat.mod_two_eq_zero_or_one a with e | e
    · right
      refine ⟨by omega,e,?_⟩
      rw [show a = 2*((a-8)/2)+8 by omega]
      exact pow_even_mod _
    · left
      refine ⟨b,e,?_⟩
      rw [show a = 2*((a-7)/2)+7 by omega]
      exact pow_odd_mod _

theorem cast_pow (a : Nat) : ((2^a : Nat) : Int) = (2:Int)^a := Int.natCast_pow 2 a

/-- An echo from one zone into another. -/
theorem cross (K J a h q : Nat) (hK : InZone K h) (hJ : InZone J q) (e : q = h+2^a) :
    K = J ∨ (K+1 = J ∧ a+1 = J) ∨ (K+2 = J ∧ a = J) := by
  unfold InZone at hK hJ
  rcases Nat.lt_trichotomy K J with lt | eq | gt
  · right
    have := zone_echo K J a (h : Int) (q : Int) lt
      (by have := cast_pow K; omega) (by have := cast_pow K; omega)
      (by have := cast_pow J; omega) (by have := cast_pow J; omega)
      (by have := cast_pow a; omega)
    exact this
  · exact .inl eq
  · exfalso
    have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show J+1 ≤ K by omega)
    rw [Nat.pow_succ] at le
    have := Nat.two_pow_pos a
    omega

theorem zone_unique (K J q : Nat) (hK : InZone K q) (hJ : InZone J q) : K = J := by
  unfold InZone at hK hJ
  rcases Nat.lt_trichotomy K J with lt | eq | gt
  · exfalso
    have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show K+1 ≤ J by omega)
    rw [Nat.pow_succ] at le; omega
  · exact eq
  · exfalso
    have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show J+1 ≤ K by omega)
    rw [Nat.pow_succ] at le; omega

/-- No slot of a zone is a power of two. -/
theorem zone_not_pow (J a q : Nat) (hJ : InZone J q) (e : q = 2^a) : False := by
  unfold InZone at hJ
  exact between_pows J a (q : Int) (by have := cast_pow J; omega) (by have := cast_pow J; omega)
    (by have := cast_pow a; omega)

/-! ### The zones of one run -/

section
variable (a0 : Nat)

/-- The first active zone. -/
def J0 : Nat := 4*a0+1
def z0 : Z := ⟨J0 a0,5*2^(J0 a0-2)+6,5*2^(J0 a0-2)+6+dly (J0 a0)+6400,0⟩
def zn : Nat → Z
  | 0 => z0 a0
  | i+1 => next (zn i)

theorem zn_J (i : Nat) : (zn a0 i).J = J0 a0+i := by
  induction i with
  | zero => rfl
  | succ i ih => change (zn a0 i).J+1 = _; omega

theorem good_z0 (h : 8 ≤ a0) : Good (z0 a0) := by
  have big := dly_big (J0 a0) (by unfold J0; omega)
  have q : 2^(J0 a0) = 4*2^(J0 a0-2) := by
    rw [show J0 a0 = (J0 a0-2)+2 by unfold J0; omega,Nat.pow_add]
    simp only [Nat.add_sub_cancel]; omega
  have pm := pow_mod (J0 a0-2) (by unfold J0; omega)
  have e1 : ech (J0 a0-2+1) = 128 := by unfold ech; rw [if_neg (by unfold J0; omega)]
  have e2 : ech (J0 a0) = 256 := by unfold ech; rw [if_pos (by unfold J0; omega)]
  have dm := dly_mod (J0 a0)
  have hx : xlag (J0 a0) = yy (J0 a0)+4800 := by unfold xlag; rw [if_pos (by unfold J0; omega)]
  refine ⟨by unfold z0 J0; simp only; omega,?_,?_,?_,?_,?_⟩
  · change 5*2^(J0 a0-2)+6+xlag (J0 a0)+dly (J0 a0)+lag = 5*2^(J0 a0-2)+6+dly (J0 a0)+6400+yy (J0 a0)
    rw [hx]; unfold lag; omega
  · change (5*2^(J0 a0-2)+6+dly (J0 a0)+6400) % 384 = 6+ech (J0 a0)
    rw [e1] at pm; rw [e2]; omega
  · change 5*2^(J0 a0) < 4*(5*2^(J0 a0-2)+6); omega
  · change 4*(5*2^(J0 a0-2)+6+dly (J0 a0)+6400) ≤ 5*2^(J0 a0)+28*dly (J0 a0); omega
  · change 0*2^22 ≤ _; omega

theorem good_zn (h : 8 ≤ a0) (i : Nat) : Good (zn a0 i) := by
  induction i with
  | zero => exact good_z0 a0 h
  | succ i ih => exact good_next ih

theorem dly_mono (h : 8 ≤ a0) (i : Nat) : dly (J0 a0) ≤ dly (zn a0 i).J := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have dn := dly_next _ (good_zn a0 h i).big
    change _ ≤ dly ((zn a0 i).J+1)
    rw [dn]; split <;> omega

end

/-! ### The stream -/

section
variable (x : Frame) (a0 : Nat)

def wbit (n i : Nat) : Bool := Serial.bit (frame x n).row i
def alive (n : Nat) : Bool := Board.running x n
/-- The two park pulses of the start. -/
def u1 : Nat := 3*2^(J0 a0-2)+6
def u2 : Nat := u1 a0+dly (J0 a0)+6400

/-- Writes of the start: the clock, two park pulses and the first word. -/
def LW (q : Nat) : Prop :=
  q = 0 ∨ q = u1 a0 ∨ q = u2 a0 ∨
    ∃ i, wbit x 0 i = true ∧ q = u2 a0+12+3*((J0 a0+2)%3)+384*i

/-- Writes of a zone other than its pulse at the clock echo: the dummy
marker, and for every generation its marker, its park pulse if it has one,
and its word. -/
def Own (z : Z) (q : Nat) : Prop :=
  (alive x z.N = true ∧ q = z.t1+xlag z.J) ∨
  ∃ k, k ≤ p2 z ∧ alive x (z.N+k+1) = true ∧
    (q = mk z k ∨ ((k = p1 z ∨ k = p2 z) ∧ q = pul z k) ∨
      ∃ i, wbit x (z.N+k+1) i = true ∧ q = mk z k+9+384*i)

def ZW (z : Z) (q : Nat) : Prop := (alive x z.N = true ∧ q = tim z.J) ∨ Own x z q

/-- The prescribed writes. -/
def WP (q : Nat) : Prop := LW x a0 q ∨ ∃ i, ZW x (zn a0 i) q

theorem wbit_lt (n i : Nat) (h : wbit x n i = true) : i < 3*(x.row.length+2*n) := by
  apply Classical.byContradiction
  intro ge
  have := Serial.outside (frame x n).row i (by rw [size_frame]; omega)
  unfold wbit at h
  rw [this] at h
  contradiction

variable (h8 : 8 ≤ a0) (fit : 8192*(x.row.length+2) ≤ dly (J0 a0))
include h8 fit

theorem own_zone (i q : Nat) (w : Own x (zn a0 i) q) : InZone (J0 a0+i) q := by
  have g := good_zn a0 h8 i
  have f := fits g x.row.length (Nat.le_trans fit (dly_mono a0 h8 i))
  rw [←zn_J]
  rcases w with ⟨_,rfl⟩ | ⟨k,hk,_,rfl | ⟨_,rfl⟩ | ⟨j,hj,rfl⟩⟩
  · exact dummy_zone g
  · exact mk_zone g k 0 (by omega) (Nat.zero_le _)
  · rename_i pk
    have r := p_range (zn a0 i)
    exact pul_zone g k (by have := (k0_spec g).1; rcases pk with e | e <;> omega) (by omega)
  · have lt := wbit_lt x _ _ hj
    rw [Nat.add_assoc]
    exact mk_zone g k (9+384*j) (by omega) (by omega)

theorem start_zone (q : Nat) (w : LW x a0 q) (ne : q ≠ 0) : InZone (J0 a0-1) q := by
  have big := dly_big (J0 a0) (by unfold J0; omega)
  have g := good_z0 a0 h8
  have w8 := wide g
  change 256*dly (J0 a0) ≤ 2^(J0 a0) at w8
  have q1 : 2^(J0 a0) = 4*2^(J0 a0-2) := by
    rw [show J0 a0 = (J0 a0-2)+2 by unfold J0; omega,Nat.pow_add]
    simp only [Nat.add_sub_cancel]; omega
  have q2 : 2^(J0 a0-1) = 2*2^(J0 a0-2) := by
    rw [show J0 a0-1 = (J0 a0-2)+1 by unfold J0; omega,Nat.pow_succ]; omega
  unfold InZone
  rcases w with rfl | rfl | rfl | ⟨j,hj,rfl⟩
  · exact absurd rfl ne
  · unfold u1; omega
  · unfold u2 u1; omega
  · have lt := wbit_lt x _ _ hj
    unfold u2 u1; omega

/-- Where a write that is heard inside a zone can come from: a pulse at a
clock echo, the zone itself, the previous zone at delay `2^(J-1)`, or the
zone before that at delay `2^J`. -/
theorem contrib (i a h q : Nat) (w : WP x a0 h) (hq : InZone (J0 a0+i) q) (e : q = h+2^a) :
    (∃ i', alive x (zn a0 i').N = true ∧ h = tim (J0 a0+i')) ∨
    Own x (zn a0 i) h ∨
    (a+1 = J0 a0+i ∧ ((i = 0 ∧ LW x a0 h ∧ h ≠ 0) ∨ ∃ i', i'+1 = i ∧ Own x (zn a0 i') h)) ∨
    (a = J0 a0+i ∧ ((i = 1 ∧ LW x a0 h ∧ h ≠ 0) ∨ ∃ i', i'+2 = i ∧ Own x (zn a0 i') h)) := by
  have hJ : 33 ≤ J0 a0 := by unfold J0; omega
  rcases w with l | ⟨i',⟨al,rfl⟩ | o⟩
  · by_cases z : h = 0
    · subst z
      exact absurd (by omega) (zone_not_pow _ a q hq)
    · have sz := start_zone x a0 h8 fit h l z
      rcases cross _ _ a h q sz hq e with c | c | c
      · omega
      · exact .inr (.inr (.inl ⟨by omega,.inl ⟨by omega,l,z⟩⟩))
      · exact .inr (.inr (.inr ⟨by omega,.inl ⟨by omega,l,z⟩⟩))
  · rw [zn_J]
    exact .inl ⟨i',al,rfl⟩
  · have oz := own_zone x a0 h8 fit i' h o
    rcases cross _ _ a h q oz hq e with c | c | c
    · have : i' = i := by omega
      subst this
      exact .inr (.inl o)
    · exact .inr (.inr (.inl ⟨by omega,.inr ⟨i',by omega,o⟩⟩))
    · exact .inr (.inr (.inr ⟨by omega,.inr ⟨i',by omega,o⟩⟩))

omit fit in
/-- Residues of the writes of a zone. -/
theorem own_mod (i q : Nat) (w : Own x (zn a0 i) q) :
    (q % 384 = 201+3*((J0 a0+i)%3) ∧ (q = (zn a0 i).t1+xlag (zn a0 i).J ∨
        ∃ k, k % 2 = 1 ∧ k ≤ p2 (zn a0 i) ∧ q = mk (zn a0 i) k)) ∨
    (q % 384 = 9+3*((J0 a0+i)%3) ∧ ∃ k, k % 2 = 0 ∧ k ≤ p2 (zn a0 i) ∧ q = mk (zn a0 i) k) ∨
    (q % 384 = 6 ∧ ∃ k, k % 2 = 0 ∧ (k = p1 (zn a0 i) ∨ k = p2 (zn a0 i)) ∧ q = pul (zn a0 i) k) ∨
    (q % 384 = 198 ∧ ∃ k, k % 2 = 1 ∧ k = p1 (zn a0 i) ∧ q = pul (zn a0 i) k) ∨
    (q % 384 = 18+3*((J0 a0+i)%3) ∧ ∃ k j, k % 2 = 0 ∧ k ≤ p2 (zn a0 i) ∧
        alive x ((zn a0 i).N+k+1) = true ∧
        wbit x ((zn a0 i).N+k+1) j = true ∧ q = mk (zn a0 i) k+9+384*j) ∨
    (q % 384 = 210+3*((J0 a0+i)%3) ∧ ∃ k j, k % 2 = 1 ∧ k ≤ p2 (zn a0 i) ∧
        alive x ((zn a0 i).N+k+1) = true ∧
        wbit x ((zn a0 i).N+k+1) j = true ∧ q = mk (zn a0 i) k+9+384*j) := by
  have g := good_zn a0 h8 i
  have r := p_range (zn a0 i)
  have ks := (k0_spec g).1
  rw [←zn_J]
  rcases w with ⟨_,rfl⟩ | ⟨k,hk,al,rfl | ⟨pk,rfl⟩ | ⟨j,hj,rfl⟩⟩
  · exact .inl ⟨dummy_mod g,.inl rfl⟩
  · have m := mk_mod g k
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · rw [if_pos e] at m
      exact .inr (.inl ⟨m,k,e,hk,rfl⟩)
    · rw [if_neg (by omega)] at m
      exact .inl ⟨m,.inr ⟨k,e,hk,rfl⟩⟩
  · have m := mk_mod g k
    have b := mk_big g k
    have ep : pul (zn a0 i) k = mk (zn a0 i) k-3-3*((zn a0 i).J%3) := rfl
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · rw [if_pos e] at m
      exact .inr (.inr (.inl ⟨by omega,k,e,pk,rfl⟩))
    · rw [if_neg (by omega)] at m
      refine .inr (.inr (.inr (.inl ⟨by omega,k,e,?_,rfl⟩)))
      rcases pk with pk | pk
      · exact pk
      · omega
  · have m := mk_mod g k
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · rw [if_pos e] at m
      exact .inr (.inr (.inr (.inr (.inl ⟨by omega,k,j,e,hk,al,hj,rfl⟩))))
    · rw [if_neg (by omega)] at m
      exact .inr (.inr (.inr (.inr (.inr ⟨by omega,k,j,e,hk,al,hj,rfl⟩))))

omit fit in
theorem start_mod (q : Nat) (w : LW x a0 q) :
    q = 0 ∨ (q % 384 = 6 ∧ (q = u1 a0 ∨ q = u2 a0)) ∨
    (q % 384 = 18+3*((J0 a0+2)%3) ∧ ∃ j, wbit x 0 j = true ∧
      q = u2 a0+12+3*((J0 a0+2)%3)+384*j) := by
  have pm := pow_mod (J0 a0-2) (by unfold J0; omega)
  have e1 : ech (J0 a0-2+1) = 128 := by unfold ech; rw [if_neg (by unfold J0; omega)]
  rw [e1] at pm
  have dm := dly_mod (J0 a0)
  have m1 : u1 a0 % 384 = 6 := by unfold u1; omega
  have m2 : u2 a0 % 384 = 6 := by unfold u2; omega
  rcases w with rfl | rfl | rfl | ⟨j,hj,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨m1,.inl rfl⟩)
  · exact .inr (.inl ⟨m2,.inr rfl⟩)
  · exact .inr (.inr ⟨by omega,j,hj,rfl⟩)

#print axioms own_zone
#print axioms start_zone
#print axioms contrib
#print axioms own_mod
end

#print axioms echo_one
#print axioms cross
end CA.Echo.Zone
