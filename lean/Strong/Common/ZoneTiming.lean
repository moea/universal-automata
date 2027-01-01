import DelayReuse

/-! # Timing by echoes inside clock zones

Arithmetic behind a controller that keeps one delay `D = 2^e` for many
generations and changes it only between the zones cut out by the clock
echoes. A write in slot `h` is heard in every slot `h + 2^a`.

* `no_offset_difference`: a difference of two powers of two is not
  `μ*D + r` with `μ ≥ 1` and `0 < 2r < D`.
* `herald`: markers are written every `D + c` slots. The echo of one marker
  is followed exactly `c` slots later by the echo of another only for
  consecutive markers, at delays `2D` and `D`.
* `park_first`, `park_old`: after clock echo `2^(J+1)` the first echo, of
  the parity of `J`, of a pulse written in `[2^J, 7*2^J/4)` has delay `2^J`,
  and it precedes every such echo of an older pulse.
* `stop_first`: the first echo of the other parity of a pulse written at the
  clock echo `2^J` that arrives after `9*2^J/8` has delay `2^(J-1)`.
* `zone_echo`: zones inside `[5*2^J/4, 25*2^J/16)` hear an earlier zone only
  from the previous one at delay `2^(J-1)` and from the one before at `2^J`. -/
namespace CA.Echo.Zone
open CA.Echo.Reuse

theorem two_pow_inj (a b : Nat) (h : (2:Int)^a = 2^b) : a = b := by
  have pa := two_pow_pos a
  have pb := two_pow_pos b
  rcases two_pow_cases a b with c | c | c
  · omega
  · exact c.symm
  · omega

theorem two_pow_lt (a b : Nat) (h : (2:Int)^a < 2^b) : a < b := by
  apply Classical.byContradiction
  intro n
  have := two_pow_le b (a-b)
  rw [show b+(a-b) = a by omega] at this
  omega

/-- `2^a` divides `2^b` for `a ≤ b`, with a power of two as quotient. -/
theorem two_pow_split (a b : Nat) (h : a ≤ b) : (2:Int)^b = 2^a * 2^(b-a) := by
  have := two_pow_add a (b-a)
  rwa [show a+(b-a) = b by omega] at this

theorem pos_of_mul (b u : Int) (hb : 0 < b) (h : 0 < b*u) : 0 < u := by
  rcases Int.lt_trichotomy u 0 with n | n | n
  · have : b*u ≤ b*0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · subst n; omega
  · exact n

/-- **No difference of two powers of two is `μ*2^e + r`** with `μ ≥ 1` and
`0 < 2r < 2^e`. -/
theorem no_offset_difference (e X Y : Nat) (μ r : Int) (hμ : 1 ≤ μ) (r0 : 0 < r)
    (small : 2*r < 2^e) (h : (2:Int)^X - 2^Y = μ*2^e + r) : False := by
  have pe := two_pow_pos e
  have pX := two_pow_pos X
  have pY := two_pow_pos Y
  have pos : 0 < μ*(2:Int)^e := Int.mul_pos (by omega) pe
  have XY : Y < X := two_pow_lt Y X (by omega)
  rcases Nat.lt_or_ge Y e with low | high
  · -- 2^Y is a proper divisor of 2^e
    have sE := two_pow_split Y e (by omega)
    have sX := two_pow_split Y X (by omega)
    have pQ := two_pow_pos (e-Y)
    have pP := two_pow_pos (X-Y)
    have Q2 : 2 ≤ (2:Int)^(e-Y) := by
      have := two_pow_le 1 (e-Y-1)
      rw [show 1+(e-Y-1) = e-Y by omega] at this
      simpa using this
    -- r = 2^Y * u
    have eq : (2:Int)^Y * (2^(X-Y) - 1 - μ*2^(e-Y)) = r := by
      have : (2:Int)^Y * (2^(X-Y) - 1 - μ*2^(e-Y)) =
          2^Y*2^(X-Y) - 2^Y - μ*(2^Y*2^(e-Y)) := by
        rw [Int.mul_sub,Int.mul_sub,Int.mul_one,←Int.mul_assoc,Int.mul_comm (2^Y) μ,Int.mul_assoc]
      rw [this,←sE,←sX]
      omega
    have u0 : 0 < (2:Int)^(X-Y) - 1 - μ*2^(e-Y) := pos_of_mul _ _ pY (by omega)
    have u1 : 2*((2:Int)^(X-Y) - 1 - μ*2^(e-Y)) < 2^(e-Y) := by
      apply Int.lt_of_mul_lt_mul_left (a := (2:Int)^Y) _ (by omega)
      rw [←sE]
      have : (2:Int)^Y * (2*(2^(X-Y) - 1 - μ*2^(e-Y))) = 2*r := by
        rw [←eq,Int.mul_left_comm]
      omega
    -- 2^(X-Y) lies strictly between two consecutive multiples of 2^(e-Y)
    have big : (2:Int)^(e-Y) < 2^(X-Y) := by
      have : 1*(2:Int)^(e-Y) ≤ μ*2^(e-Y) := Int.mul_le_mul_of_nonneg_right hμ (by omega)
      omega
    have lt := two_pow_lt _ _ big
    have sP := two_pow_split (e-Y) (X-Y) (by omega)
    have k : (2:Int)^(X-Y-(e-Y)) - μ = 0 := by
      apply small_multiple ((2:Int)^(e-Y)) _ pQ
      · rw [Int.mul_sub,←sP,Int.mul_comm]; omega
      · rw [Int.mul_sub,←sP,Int.mul_comm]; omega
    have : (2:Int)^(X-Y) = μ*2^(e-Y) := by
      rw [sP,Int.mul_comm]
      have : (2:Int)^(X-Y-(e-Y)) = μ := by omega
      rw [this]
    omega
  · -- both powers are multiples of 2^e
    have sY := two_pow_split e Y high
    have sX := two_pow_split e X (by omega)
    have k : (2:Int)^(X-e) - 2^(Y-e) - μ = 0 := by
      apply small_multiple ((2:Int)^e) _ pe
      · rw [Int.mul_sub,Int.mul_sub,←sX,←sY,Int.mul_comm]; omega
      · rw [Int.mul_sub,Int.mul_sub,←sX,←sY,Int.mul_comm]; omega
    have : (2:Int)^e * (2^(X-e) - 2^(Y-e) - μ) = r := by
      rw [Int.mul_sub,Int.mul_sub,←sX,←sY,Int.mul_comm]; omega
    rw [k] at this
    omega

/-- **The herald.** Markers are written in slots `s + k*(2^e + c)`. Suppose
an echo of marker `i` at delay `2^x` is followed `c` slots later by an echo
of marker `l` at delay `2^y`, and put `m = l - i`. If `2(|m|+1)c < 2^e` and
`c` is not itself a difference of two powers of two, then `l = i+1` and the
delays are `2*2^e` and `2^e`. -/
theorem herald (e x y : Nat) (c m : Int) (hc : 0 < c)
    (nodiff : ∀ x y : Nat, (2:Int)^x + c ≠ 2^y)
    (small : 2*(m+1)*c < 2^e ∧ 2*(1-m)*c < 2^e)
    (h : m*(2^e + c) + 2^y = 2^x + c) : m = 1 ∧ x = e+1 ∧ y = e := by
  have pe := two_pow_pos e
  have px := two_pow_pos x
  have py := two_pow_pos y
  have expand : m*((2:Int)^e + c) = m*2^e + m*c := Int.mul_add _ _ _
  rcases Int.lt_trichotomy m 1 with lt | one | gt
  · rcases Int.lt_trichotomy m 0 with neg | zero | pos
    · -- an earlier marker cannot follow a later one
      exfalso
      have e1 : (2*(1-m))*c = 2*((1-m)*c) := Int.mul_assoc _ _ _
      have e2 : (1-m)*c = c - m*c := by rw [Int.sub_mul,Int.one_mul]
      have e3 : (-m)*(2:Int)^e = -(m*2^e) := Int.neg_mul _ _
      apply no_offset_difference e y x (-m) ((1-m)*c) (by omega)
        (Int.mul_pos (by omega) hc) (by omega)
      omega
    · subst zero
      exact absurd (by omega) (nodiff x y)
    · omega
  · subst one
    have hd : (2:Int)^x - 2^y = 2^e := by omega
    have xy : y < x := two_pow_lt y x (by omega)
    rcases two_pow_cases x y with c1 | c1 | c1
    · rcases two_pow_cases e y with c2 | c2 | c2
      · -- 2^y ≤ 2^e/2: then 2^x is strictly between 2^e and 2*2^e
        exfalso
        rcases two_pow_cases x e with c3 | c3 | c3
        · omega
        · subst c3; omega
        · omega
      · subst c2
        refine ⟨rfl,?_,rfl⟩
        have : (2:Int)^x = 2^(y+1) := by rw [Int.pow_succ]; omega
        exact two_pow_inj _ _ this
      · omega
    · omega
    · omega
  · exfalso
    have e1 : (2*(m+1))*c = 2*((m+1)*c) := Int.mul_assoc _ _ _
    have e2 : (m+1)*c = m*c + c := by rw [Int.add_mul,Int.one_mul]
    have e4 : (m-1)*c = m*c - c := by rw [Int.sub_mul,Int.one_mul]
    have mc : 0 < (m-1)*c := Int.mul_pos (by omega) hc
    apply no_offset_difference e x y m ((m-1)*c) (by omega) mc (by omega)
    omega

/-- After clock echo `2*2^J` the first echo, of the parity of `J`, of a
pulse written in `[2^J, 7*2^J/4)` has delay at least `2^J`. -/
theorem park_first (J a : Nat) (h : Int) (hi : 4*h < 7*2^J) (par : a % 2 = J % 2)
    (late : 2*(2:Int)^J ≤ h + 2^a) : J ≤ a := by
  apply Classical.byContradiction
  intro n
  have le := two_pow_le (a+2) (J-(a+2))
  rw [show a+2+(J-(a+2)) = J by omega,Int.pow_succ,Int.pow_succ] at le
  omega

/-- Every such echo of an older pulse arrives after delay `4*2^J`, which is
later than the echo at delay `2^J` of any pulse written before `2*2^J`. -/
theorem park_old (J a : Nat) (h : Int) (old : h < 2^J) (par : a % 2 = J % 2)
    (late : 2*(2:Int)^J ≤ h + 2^a) : 4*(2:Int)^J ≤ 2^a := by
  have lt : J < a := two_pow_lt J a (by omega)
  have le := two_pow_le (J+2) (a-(J+2))
  rw [show J+2+(a-(J+2)) = a by omega,Int.pow_succ,Int.pow_succ] at le
  omega

/-- A pulse is written `κ` slots after clock echo `2^J`. Its first echo of
the parity of `J+1` that arrives after slot `9*2^J/8 + κ` has delay at least
`2^J/2`. -/
theorem stop_first (J a : Nat) (κ : Int) (par : a % 2 = (J+1) % 2)
    (late : 9*(2:Int)^J + 8*κ < 8*((2:Int)^J + κ + 2^a)) : J ≤ a+1 := by
  apply Classical.byContradiction
  intro n
  have le := two_pow_le (a+3) (J-(a+3))
  rw [show a+3+(J-(a+3)) = J by omega,Int.pow_succ,Int.pow_succ,Int.pow_succ] at le
  omega

/-- **Echoes between zones.** Let `h` lie in the zone of `K` and `q` in the
zone of a later `J`, a zone being a part of `[5*2^J/4, 25*2^J/16)`. If
`q - h` is a power of two, then either `K = J-1` and the delay is `2^(J-1)`,
or `K = J-2` and the delay is `2^J`. -/
theorem zone_echo (K J a : Nat) (h q : Int) (KJ : K < J)
    (hl : 5*(2:Int)^K ≤ 4*h) (hh : 16*h < 25*2^K)
    (ql : 5*(2:Int)^J ≤ 4*q) (qh : 16*q < 25*2^J) (d : q - h = 2^a) :
    (K+1 = J ∧ a+1 = J) ∨ (K+2 = J ∧ a = J) := by
  have pK := two_pow_pos K
  have pJ := two_pow_pos J
  rcases Nat.lt_or_ge (K+2) J with far | near
  · -- three or more zones back: strictly between 2^J and 2*2^J
    exfalso
    have le := two_pow_le (K+3) (J-(K+3))
    rw [show K+3+(J-(K+3)) = J by omega,Int.pow_succ,Int.pow_succ,Int.pow_succ] at le
    exact between_pows J a (q-h) (by omega) (by omega) d
  · rcases Nat.lt_or_ge (K+1) J with two | one
    · right
      have eJ : J = K+2 := by omega
      subst eJ
      have s : (2:Int)^(K+2) = 4*2^K := by rw [Int.pow_succ,Int.pow_succ]; omega
      refine ⟨rfl,?_⟩
      rcases two_pow_cases a (K+2) with c | c | c
      · omega
      · exact c.symm
      · omega
    · left
      have eJ : J = K+1 := by omega
      subst eJ
      have s : (2:Int)^(K+1) = 2*2^K := by rw [Int.pow_succ]; omega
      refine ⟨rfl,?_⟩
      rcases two_pow_cases a K with c | c | c
      · omega
      · omega
      · omega

/-- The lag of 1600 slots used in the slot-level experiment is not a
difference of two powers of two. -/
theorem lag_ok (x y : Nat) : (2:Int)^x + 1600 ≠ 2^y := by
  intro h
  have px := two_pow_pos x
  have p10 : (2:Int)^10 = 1024 := by decide
  have p11 : (2:Int)^11 = 2048 := by decide
  rcases Nat.lt_or_ge x 9 with small | big
  · have le := two_pow_le x (8-x)
    rw [show x+(8-x) = 8 by omega,show (2:Int)^8 = 256 by decide] at le
    exact between_pows 10 y ((2:Int)^x+1600) (by omega) (by omega) h
  · have xy : x < y := two_pow_lt x y (by omega)
    have le := two_pow_le (x+1) (y-(x+1))
    rw [show x+1+(y-(x+1)) = y by omega,Int.pow_succ] at le
    have lt : x < 11 := two_pow_lt x 11 (by omega)
    have nine : (2:Int)^9 = 512 := by decide
    rcases (show x = 9 ∨ x = 10 by omega) with e | e <;> subst e
    · exact between_pows 11 y ((2:Int)^9+1600) (by omega) (by omega) h
    · exact between_pows 11 y ((2:Int)^10+1600) (by omega) (by omega) h

theorem two_pow_mod384 : ∀ b : Nat,
    (2:Int)^b % 384 = 1 ∨ (2:Int)^b % 384 = 2 ∨ (2:Int)^b % 384 = 4 ∨ (2:Int)^b % 384 = 8 ∨
    (2:Int)^b % 384 = 16 ∨ (2:Int)^b % 384 = 32 ∨ (2:Int)^b % 384 = 64 ∨
    (2:Int)^b % 384 = 128 ∨ (2:Int)^b % 384 = 256
  | 0 => by decide
  | b+1 => by have := two_pow_mod384 b; rw [Int.pow_succ]; omega

/-- **Clean reads when generations alternate between two channels.** Slots
repeat with period 384 and the lag `c` is 64 modulo 128 and 64 modulo 384,
so consecutive generations use residues 64 apart modulo 128. A read of a
field of generation `k` and a write of a field of generation `k-m` differ
by `m*(D+c) + δ + D` with `δ` a multiple of 384. If the words have extent
`L ≤ D/2` and `m*c + L ≤ D`, this is a power of two only for the field being
read. -/
theorem alternate_read (a b : Nat) (c L m δ : Int) (hc : c % 384 = 64) (hc0 : 0 < c)
    (hL : 2 * L ≤ 2^a) (hδ : δ % 384 = 0) (lo : -L < δ) (hi : δ < L)
    (hm : -1 ≤ m) (hG : m * c + L ≤ 2^a)
    (h : m * (2^a + c) + δ + 2^a = 2^b) : m = 0 ∧ δ = 0 ∧ b = a := by
  have hX := two_pow_pos a
  have hY := two_pow_mod384 b
  rcases Int.lt_trichotomy m 0 with hneg | hzero | hpos
  · -- the generation being written now: the difference is δ - c
    have hm1 : m = -1 := by omega
    subst hm1
    exfalso
    have d : δ - c = 2^b := by
      rw [Int.mul_add] at h
      omega
    rcases hY with r | r | r | r | r | r | r | r | r <;> omega
  · subst hzero
    rcases two_pow_cases a b with h1 | h1 | h1
    · exfalso; omega
    · subst h1; exact ⟨rfl, by omega, rfl⟩
    · exfalso; omega
  · exfalso
    have hmX : 1 * (2:Int)^a ≤ m * 2^a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hmc : 1 * c ≤ m * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.mul_add] at h
    have hba : a < b := two_pow_lt a b (by omega)
    have hsplit := two_pow_split a b (by omega)
    have hE : (2:Int)^(b - a) = 2^(b - a - 1) * 2 := by
      have : b - a = (b - a - 1) + 1 := by omega
      rw [this, Int.pow_succ]
      have : b - a - 1 + 1 - 1 = b - a - 1 := by omega
      rw [this]
    have key : (2:Int)^a * ((2:Int)^(b - a) - (m + 1)) = m * c + δ := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_comm ((2:Int)^a) m, ← hsplit]; omega
    have k0 := small_multiple ((2:Int)^a) ((2:Int)^(b - a) - (m + 1)) hX (by omega) (by omega)
    rw [k0, Int.mul_zero] at key
    -- m is odd, so m*c is 64 modulo 128, while δ is 0 modulo 128
    have hm2 : m = 2 * (2:Int)^(b - a - 1) - 1 := by omega
    have hmc2 : m * c = 2 * ((2:Int)^(b - a - 1) * c) - c := by
      rw [hm2, Int.sub_mul, Int.one_mul, Int.mul_assoc]
    have hc2 : c = 64 * (c / 64) := by omega
    have e : (2:Int)^(b - a - 1) * c = 64 * ((2:Int)^(b - a - 1) * (c / 64)) := by
      conv => lhs; rw [hc2]
      rw [Int.mul_left_comm]
    omega

#print axioms no_offset_difference
#print axioms lag_ok
#print axioms alternate_read
#print axioms herald
#print axioms park_first
#print axioms park_old
#print axioms stop_first
#print axioms zone_echo
end CA.Echo.Zone
