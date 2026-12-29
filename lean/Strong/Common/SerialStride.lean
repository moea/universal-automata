import SerialTiming

/-! Minimum uniform field spacing for a shared raw clock.

Only singleton data writes need to be tested against the clock. A test may
have any eventual period, independently of the field spacing. Neither the
controller size nor the field encoding enters the lower bound. -/
namespace CA.SerialLine.Stride
open Diagonal.Pair Diagonal.Pair.Echo
set_option maxHeartbeats 2000000

/-- A row offers slots `base n + d*i` for `i < width n`. The separation
condition is just the port's power-of-two gap test on two adjacent ones.
The clock must catch every sufficiently late power and read the same echo
with a single extra data write as it would with the initial mark alone. -/
structure Shared (d : Nat) (base width : Nat → Nat) (test : Nat → Prop) : Prop where
  positive : 0 < d
  separated : ¬ Power d
  grows : ∀ B, ∃ N, ∀ n, N ≤ n → B ≤ base n ∧ B ≤ width n
  periodic : ∃ t p, 0 < p ∧ ∀ q, t ≤ q → (test (q+p) ↔ test q)
  catches : ∃ t, ∀ q, t ≤ q → Power q → test q
  clean : ∀ n i, i < width n → ∀ q, test q → echo [base n+d*i,0] q = echo [0] q

/-- The next word starts a fixed number of slots after the first field
of this word returns. The recovery delay doubles from one word to the next. -/
def FixedLag (base : Nat → Nat) : Prop :=
  ∃ k L, ∀ n, base (n+1) = base n + 2^(k+n) + L

/-- All candidate spacings below 12 except the forbidden dyadic gaps.
Each write residue can echo at a recurring power residue, except for
residue −1 at spacing 6 or 10. The exponent shift 60 preserves the
positive-exponent power residues for every spacing in this list. -/
private theorem residues {d : Nat} (lo : 0 < d) (hi : d < 12) (gap : ¬ Power d) :
    2 < d ∧ 2^61 % d = 2 % d ∧ ∀ w : Nat,
      ((d = 6 ∨ d = 10) ∧ w % d + 1 = d) ∨
      ∃ j k : Nat, (w + 2^k) % d = 2^(j+1) % d := by
  have mem : d ∈ [3,5,6,7,9,10,11] := by
    have h (k : Nat) : d ≠ 2^k := fun e => gap ⟨k,e⟩
    have := h 0
    have := h 1
    have := h 2
    have := h 3
    simp
    omega
  have table : [3,5,6,7,9,10,11].all (fun a =>
      decide (2 < a ∧ 2^61 % a = 2 % a) &&
      (List.range a).all fun r =>
        decide ((a = 6 ∨ a = 10) ∧ r+1 = a) ||
        (List.range 10).any fun j =>
          (List.range 10).any fun k => decide ((r + 2^k) % a = 2^(j+1) % a)) = true := by
    decide +kernel
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.any_eq_true, List.mem_range] at table
  obtain ⟨⟨large,cycle⟩,row⟩ := table d mem
  refine ⟨large,cycle,fun w => ?_⟩
  rcases row (w%d) (Nat.mod_lt _ lo) with ok|⟨j,_,k,_,eq⟩
  · exact .inl ok
  · rw [Nat.mod_add_mod] at eq
    exact .inr ⟨j,k,eq⟩

private theorem cycle {d : Nat} (step : 2^61 % d = 2 % d) (j n : Nat) :
    2^(j+1+60*n) % d = 2^(j+1) % d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show j+1+60*(n+1) = j+60*n+61 by omega, Nat.pow_add,
      ← Nat.mul_mod_mod, step, Nat.mul_mod_mod, ← Nat.pow_succ,
      show (j+60*n).succ = j+1+60*n by omega, ih]

/-- A whole period of candidate fields suffices. A later point in the
same progression can be brought back by a multiple of the clock period. -/
private theorem pullback {d p t : Nat} {test : Nat → Prop}
    (per : ∀ q, t ≤ q → (test (q+p) ↔ test q)) (hp : 0 < p)
    {w q : Nat} (late : t ≤ w) (le : w ≤ q) (eq : w % d = q % d) (hit : test q) :
    ∃ i, i < p ∧ test (w+d*i) := by
  let a := q/d - w/d
  have pos : w+d*a = q := by
    rw [Nat.mul_sub]
    have := Nat.mod_add_div q d
    have := Nat.mod_add_div w d
    omega
  have back (x k : Nat) (lt : t ≤ x) (h : test (x+p*k)) : test x := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc] at h
      exact ih ((per _ (by omega)).mp h)
  refine ⟨a%p,Nat.mod_lt _ hp,back _ (d*(a/p)) (by omega) ?_⟩
  rw [Nat.mul_left_comm p d, Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div, pos]
  exact hit

variable {d : Nat} {base width : Nat → Nat} {test : Nat → Prop}

/-- If a smaller spacing worked, every sufficiently late row would have
to start at the very same residue −1 modulo 6 or 10. -/
theorem rigid (s : Shared d base width test) (hi : d < 12) :
    (d = 6 ∨ d = 10) ∧ ∃ N, ∀ n, N ≤ n → base n % d + 1 = d := by
  obtain ⟨_,shift,table⟩ := residues s.positive hi s.separated
  obtain ⟨t,p,hp,per⟩ := s.periodic
  obtain ⟨a,powers⟩ := s.catches
  obtain ⟨N,growth⟩ := s.grows (t+p)
  have row (n : Nat) (hn : N ≤ n) : (d = 6 ∨ d = 10) ∧ base n % d + 1 = d := by
    obtain ⟨start,size⟩ := growth n hn
    rcases table (base n) with h|⟨j,k,e⟩
    · exact h
    have pos := Nat.two_pow_pos k
    let b := a + base n + 2^k
    let q := 2^(j+1+60*b)
    have lt : b < q := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    have on := powers q (by unfold b at lt; omega) ⟨_,rfl⟩
    obtain ⟨i,ip,clock⟩ := pullback per hp (w:=base n+2^k)
      (by omega) (by unfold b at lt; omega) (e.trans (cycle shift j b).symm) on
    have actual : tap (base n+2^k+d*i) (base n+d*i) = true :=
      (tap_spec _ _).mpr ⟨by omega,k,by omega⟩
    have clean := s.clean n i (by omega) _ clock
    simp [echo,fold,actual] at clean
  exact ⟨(row N (Nat.le_refl N)).1,N,fun n hn => (row n hn).2⟩

/-- No fixed-lag shared-clock schedule in this model uses fewer than
twelve slots per field. The clock period need not equal the stride. -/
theorem minimum (s : Shared d base width test) (lag : FixedLag base) : 12 ≤ d := by
  apply Nat.le_of_not_lt
  intro hi
  obtain ⟨values,⟨N,h⟩⟩ := rigid s hi
  obtain ⟨k,L,step⟩ := lag
  have eq (j : Nat) (hj : N ≤ j) : (2^(k+j) + L) % d = 0 := by
    have e := h (j+1) (by omega)
    rw [step,Nat.add_assoc,Nat.add_mod] at e
    have := h j hj
    rcases values with rfl|rfl <;> omega
  have q := eq (N+1) (by omega)
  rw [←Nat.add_assoc,Nat.pow_succ,Nat.mul_two,Nat.add_assoc,Nat.add_mod,
    eq N (by omega),Nat.add_zero,Nat.mod_mod] at q
  obtain ⟨large,shift,_⟩ := residues s.positive hi s.separated
  have late := cycle shift 0 (k+N)
  rw [show 0+1+60*(k+N) = k+N+(1+59*(k+N)) by omega, Nat.pow_add, ←Nat.mod_mul_mod,
    q, Nat.zero_mul, Nat.zero_mod, Nat.pow_one, Nat.mod_eq_of_lt large] at late
  contradiction

/-- A second lower bound does not assume a fixed lag or a doubling rule.
Infinitely often a field of a different word can be written during the
current read interval, with at least two field periods remaining. The
read samples must be unaffected by this one independently chosen write. -/
def Overlap (d : Nat) (base width : Nat → Nat) : Prop :=
  ∀ N, ∃ n m j T : Nat, N ≤ n ∧ N ≤ m ∧ m ≠ n ∧ j < width m ∧ Power T ∧
    let z := base m + d*j
    base n + T ≤ z ∧ z + 2*d ≤ base n + T + d*width n ∧
    ∀ i, i < width n → echo [z,0] (base n+T+d*i) = echo [0] (base n+T+d*i)

/-- At spacing six the representatives are 1, 2 and 4. At spacing
ten they are 1, 2, 4, 8 and 16. All fit into two field periods. -/
private theorem small_power (shape : d = 6 ∨ d = 10) {T : Nat} (pow : Power T) :
    ∃ δ, Power δ ∧ 0 < δ ∧ δ < 2*d ∧ δ % d = T % d := by
  obtain ⟨k,rfl⟩ := pow
  let m := if d=6 then 2 else 4
  have cycle_end : 2^m < 2*d ∧ 1 ≤ m ∧ 2^(m+1) % d = 2 % d := by
    unfold m
    rcases shape with rfl|rfl <;> decide
  have reduce (r : Nat) : ∃ j, j ≤ m ∧ 2^j % d = 2^r % d := by
    induction r with
    | zero => exact ⟨0,Nat.zero_le _,rfl⟩
    | succ r ih =>
      obtain ⟨j,le,eq⟩ := ih
      have twice : 2^(j+1) % d = 2^(r+1) % d := by
        rw [Nat.pow_succ,Nat.pow_succ,← Nat.mod_mul_mod,eq,Nat.mod_mul_mod]
      rcases Nat.lt_or_eq_of_le le with lt|rfl
      · exact ⟨j+1,lt,twice⟩
      · exact ⟨1,cycle_end.2.1,cycle_end.2.2.symm.trans twice⟩
  obtain ⟨j,le,eq⟩ := reduce k
  exact ⟨2^j,⟨j,rfl⟩,Nat.two_pow_pos _,
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) le) cycle_end.1,eq⟩

/-- A single fresh write at z would echo at z + δ, inside the read
interval and precisely on a sampled field. -/
theorem minimum_overlap (s : Shared d base width test) (pipe : Overlap d base width) :
    12 ≤ d := by
  apply Nat.le_of_not_lt
  intro hi
  obtain ⟨shape,N,h⟩ := rigid s hi
  obtain ⟨n,m,j,T,hn,hm,_,_,pow,lo,stop,quiet⟩ := pipe N
  obtain ⟨δ,dyadic,positive,small,phase⟩ := small_power shape pow
  have rn := h n hn
  have rm := h m hm
  let z := base m + d*j
  let i := (z+δ-(base n+T))/d
  have index : i < width n ∧ base n+T+d*i = z+δ := by
    unfold i z
    rcases shape with rfl|rfl <;> omega
  have actual : tap (z+δ) z = true :=
    (tap_spec _ _).mpr ⟨by omega,by rw [Nat.add_sub_cancel_left]; exact dyadic⟩
  have clear : echo [z,0] (base n+T+d*i) = echo [0] (base n+T+d*i) := quiet i index.1
  rw [index.2] at clear
  simp [echo,fold,actual] at clear

/-! Instantiate the lower bound with the schedule used by the circuit.
The field index increases at the same rate across pair boundaries. -/

open Together OnePort OnePort.Three CA.Echo

theorem field_time (m n i j : Nat) :
    atSlot (Three.field m n i j) = first m n + 12*(3*i+j) := by
  unfold first atSlot Three.field OnePort.write
  omega

theorem lag_time (m n : Nat) :
    first m (n+1) = first m n + 2^(m+1+n) + 42 := by
  rw [show m+1+n=m+n+1 by omega,Nat.pow_succ]
  unfold first atSlot Three.field OnePort.write
  rw [double]
  unfold start
  omega

/-- The phase logic of the installed board is a raw clock for the same
set of potential fields as in the three-field port theorem. -/
theorem attained {m b : Nat} (big : max 114 (36*b+49)+1 ≤ 2^m) (even : m%2 = 0) :
    Shared 12 (first m) (fun n => 3*(b+2*n)) clockPhase ∧ FixedLag (first m) := by
  refine ⟨⟨by decide,?_,?_,?_,?_,?_⟩,m+1,42,lag_time m⟩
  · exact fun e => power_mod 12 e rfl
  · intro B
    refine ⟨B,?_⟩
    intro n hn
    unfold first atSlot Three.field OnePort.write
    omega
  · exact ⟨0,12,by decide,fun q _ => by unfold clockPhase; omega⟩
  · refine ⟨4,?_⟩
    intro q late dyadic
    unfold clockPhase
    have := spacing dyadic
    omega
  · intro n a _ q test
    have ph : (first m n + 12*a)%12=9 ∨ (first m n + 12*a)%12=11 := by
      have := residue big even n (3*0+0)
      unfold first atSlot Three.field
      split at this <;> omega
    have none : tap q (first m n+12*a) = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨lt,p⟩ := (tap_spec _ _).mp hit
      have := spacing p
      unfold clockPhase at test
      omega
    simp [echo,fold,none]

/-- For late words the first field of the next word lies well inside
the current read interval. It is 42 slots after the first read, so
every subsequent sample is a multiple of three slots after it. -/
theorem overlap_attained (m b : Nat) : Overlap 12 (first m) (fun n => 3*(b+2*n)) := by
  intro N
  let n := N+3
  let T := 2^(m+1+n)
  have next : 0 < 3*(b+2*(n+1)) := by omega
  refine ⟨n,n+1,0,T,by omega,by omega,by omega,next,⟨_,rfl⟩,?_⟩
  dsimp only [Nat.mul_zero,Nat.add_zero]
  rw [lag_time m n,show 2^(m+1+n) = T from rfl]
  refine ⟨by omega,by omega,?_⟩
  intro i _
  have clear : tap (first m n+T+12*i) (first m n+T+42) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have no := power_mod _ ((tap_spec _ _).mp yes).2
    omega
  simp [echo,fold,clear]

/-- The compiled initialization achieves the lower bound in both
measurements, twelve slots per field and 36 per complete triple. -/
theorem optimal (b : Nat) :
    Shared 12 (first (exponent b)) (fun n => 3*(b+2*n)) clockPhase ∧
    FixedLag (first (exponent b)) ∧
    (∀ n i j, atSlot (Three.field (exponent b) n (i+1) j) =
      atSlot (Three.field (exponent b) n i j) + 36) ∧
    ∀ d u f c, Shared d u f c → FixedLag u → 12 ≤ d ∧ 36 ≤ 3*d := by
  obtain ⟨installed,lag⟩ := attained (large b) (by unfold exponent; omega)
  refine ⟨installed,lag,fun n i j => (timing n i j).1,?_⟩
  intro d u f c s h
  have := minimum s h
  omega

#print axioms minimum
#print axioms minimum_overlap
#print axioms overlap_attained
#print axioms attained
#print axioms optimal
end CA.SerialLine.Stride
