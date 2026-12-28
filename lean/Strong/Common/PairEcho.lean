import PairPower

/-! Linear superposition of timed writes to a bare Rule 90 line.
All times count pairs of physical ticks. A write m occurs at m·2^k.
Lists count repetitions by parity, so duplicate writes cancel. -/
namespace CA.Diagonal.Pair.Echo

def fold (L : List Nat) (f : Nat → Bool) : Bool :=
  match L with
  | [] => false
  | m::ms => f m ^^ fold ms f

def combine (a b : Row) : Row := fun i => a i ^^ b i
def zero : Row := fun _ => false

def item (k m t : Nat) : Row :=
  if m*2^k ≤ t then bits (t-m*2^k) else zero

def state (k : Nat) (L : List Nat) (t : Nat) : Row := fun i =>
  fold L (fun m => item k m t i)

def field (k : Nat) (L : List Nat) (t : Nat) := paint (state k L t)
def fire (k : Nat) (L : List Nat) (t : Nat) := fold L (fun m => decide (m*2^k=t))
def tap (h m : Nat) := decide (m < h) && clock ((h-m)*4-1) 0
def echo (L : List Nat) (h : Nat) := fold L (tap h)

theorem tap_spec (h m : Nat) : tap h m = true ↔ m<h ∧ Power (h-m) := by
  by_cases lt : m < h
  · have a := (strobes (h-m) 2 (by omega) (by decide) 0 (by decide) (by decide)).1
    unfold tap
    rw [decide_eq_true lt,Bool.true_and]
    exact a.trans ⟨fun z => ⟨lt,z⟩,fun z => z.2⟩
  simp [tap,lt]

private theorem parity_write (k : Nat) (hk : 1 ≤ k) (m : Nat) :
    (↑(m * 2^k : Nat) : Int) % 2 = 0 := by
  rw [show k=k-1+1 by omega,Nat.pow_succ,←Nat.mul_assoc]
  omega

theorem item_alt (k m t : Nat) (hk : 1 ≤ k) : Alt t (item k m t) := by
  unfold item
  split
  · intro i hi
    have a := parity_write k hk m
    exact parity seed seed_ok _ i (by omega)
  · intro i hi; rfl

theorem state_alt (k : Nat) (L : List Nat) (t : Nat) (hk : 1 ≤ k) :
    Alt t (state k L t) := by
  induction L with
  | nil => intro i hi; rfl
  | cons m ms ih =>
    intro i hi
    change (item k m t i ^^ state k ms t i) = false
    rw [item_alt k m t hk i hi,ih i hi]
    rfl

private theorem linear (a b : Row) (t : Nat) (ha : Alt t a) (hb : Alt t b) (i : Int) :
    line (combine a b) i = (line a i ^^ line b i) := by
  unfold line combine
  by_cases h : (i+t)%2=0
  · rw [ha (i-1) (by omega),hb (i-1) (by omega)]
    simp
  · rw [ha i h,hb i h]
    simp

theorem superpose (k : Nat) (L : List Nat) (t : Nat) (hk : 1 ≤ k) (x : Int) :
    field k L t x x = fold L (fun m => if m*2^k ≤ t then clock (t-m*2^k) x else false) := by
  have f : field k L t x x = line (state k L t) x := by simp [field,paint]
  rw [f]
  clear f
  induction L with
  | nil => rfl
  | cons m ms ih =>
    change line (combine (item k m t) (state k ms t)) x = _
    rw [linear _ _ t (item_alt k m t hk) (state_alt k ms t hk),ih,fold]
    unfold item
    split <;> rfl

private theorem item_next (k m t : Nat) (i : Int) :
    item k m (t+1) i =
    (rule90 (item k m t) i ^^ (decide (m*2^k=t+1) && seed i)) := by
  unfold item
  by_cases past : m*2^k ≤ t
  · rw [if_pos (by omega),if_pos past,decide_eq_false (by omega),Bool.false_and,
      Bool.xor_false,show t+1-m*2^k=t-m*2^k+1 by omega]
    unfold bits
    rw [iter_add]
    rfl
  by_cases now : m*2^k=t+1
  · rw [if_pos (by omega),if_neg past,decide_eq_true now,now,Nat.sub_self]
    simp [bits,iter,rule90,zero]
  rw [if_neg (by omega),if_neg past,decide_eq_false now]
  rfl

private theorem shuffle : ∀ a b c d e f u : Bool,
    (((a ^^ b) ^^ (c && u)) ^^ ((d ^^ e) ^^ (f && u))) =
    (((a ^^ d) ^^ (b ^^ e)) ^^ ((c ^^ f) && u)) := by decide +kernel

theorem state_next (k : Nat) (L : List Nat) (t : Nat) (i : Int) :
    state k L (t+1) i =
      (rule90 (state k L t) i ^^ (fire k L (t+1) && seed i)) := by
  induction L with
  | nil => rfl
  | cons m ms ih =>
    change (item k m (t+1) i ^^ state k ms (t+1) i) = _
    rw [item_next,ih]
    exact shuffle (item k m t (i-1)) (item k m t (i+1)) (decide (m*2^k=t+1))
      (state k ms t (i-1)) (state k ms t (i+1)) (fire k ms (t+1)) (seed i)

private theorem fold_false (L : List Nat) (f : Nat → Bool) (h : ∀ m ∈ L, f m = false) :
    fold L f = false := by
  induction L with
  | nil => rfl
  | cons m ms ih =>
    rw [fold,h m (by simp),ih (by intro j hj; exact h j (by simp [hj]))]
    rfl

private theorem fold_congr (L : List Nat) (f g : Nat → Bool)
    (h : ∀ m ∈ L, f m = g m) : fold L f = fold L g := by
  induction L with
  | nil => rfl
  | cons m ms ih =>
    rw [fold,fold,h m (by simp),ih (by intro j hj; exact h j (by simp [hj]))]

theorem evolve (n : Nat) (hn : n ∈ [453,461]) (k : Nat) (hk : 1 ≤ k)
    (L : List Nat) (t : Nat) (x y : Int) :
    field k L (t+1) x y =
      (iter (Rule.ofNat n).ca.step 2 (field k L t) x y ^^
       (fire k L (t+1) && paint seed x y)) := by
  unfold field
  rw [advance n hn t _ (state_alt k L t hk)]
  have e : state k L (t+1) = combine (rule90 (state k L t))
      (fun i => fire k L (t+1) && seed i) := by
    funext i
    exact state_next k L t i
  have a : Alt (t+1) (fun i => fire k L (t+1) && seed i) := by
    intro i hi
    by_cases z : i = 0
    · have b : fire k L (t+1) = false := by
        apply fold_false
        intro m _
        have even := parity_write k hk m
        exact decide_eq_false (by omega)
      simp [b]
    · simp [seed,z]
  rw [e]
  unfold paint
  rw [linear _ _ (t+1) (alternate t _ (state_alt k L t hk)) a]
  unfold line
  cases fire k L (t+1) <;> cases decide (x=y) <;> simp

private theorem slot_lt (h m k d : Nat) (hd : 0<d) (bound : d ≤ 2^k) :
    m * 2^k ≤ h*2^k-d ↔ m<h ∨ h=0 ∧ m=0 := by
  have hq := Nat.two_pow_pos k
  by_cases hm : m<h
  · have a := Nat.mul_le_mul_right (2^k) (show m+1 ≤ h by omega)
    rw [Nat.add_mul,Nat.one_mul] at a
    omega
  have a := Nat.mul_le_mul_right (2^k) (show h ≤ m by omega)
  by_cases zero : h=0
  · rw [zero,Nat.zero_mul,Nat.zero_sub]
    simp [Nat.mul_eq_zero]
  have b := Nat.mul_le_mul_right (2^k) (show 1 ≤ h by omega)
  rw [Nat.one_mul] at b
  omega

private theorem elapsed (h m k d : Nat) :
    h*2^k-d-m*2^k = (h-m)*2^k-d := by
  rw [Nat.sub_mul]
  omega

theorem quiet_before (k : Nat) (hk : 1 ≤ k) (L : List Nat) (h d : Nat)
    (hh : 0 < h) (hd : 0 < d) (bound : d ≤ 2^k)
    (no : ∀ m ∈ L, m<h → ¬Power (h-m))
    (x : Int) (xl : 1-(↑(2^k : Nat) : Int) < x) (xr : x < (↑(2^k : Nat) : Int)) :
    field k L (h*2^k-d) x x = false := by
  rw [superpose _ _ _ hk]
  apply fold_false
  intro m hm
  split
  · rename_i cond
    have a : m<h := by rw [slot_lt _ _ _ _ hd bound] at cond; omega
    rw [elapsed]
    exact Pair.quiet_before _ _ d (by omega) (no m hm a) bound x xl xr
  rfl

theorem quiet_after (k : Nat) (hk : 1 ≤ k) (L : List Nat) (h d : Nat)
    (bound : d < 2^k) (off : h ∉ L) (x : Int)
    (xl : 1+(d : Int)-(↑(2^k : Nat) : Int) < x) (xr : x < (↑(2^k : Nat) : Int)-d) :
    field k L (h*2^k+d) x x = false := by
  rw [superpose _ _ _ hk]
  apply fold_false
  intro m hm
  split
  · rename_i cond
    have a : m<h := by
      have ne : m≠h := by intro e; exact off (e ▸ hm)
      by_cases b : m<h
      · exact b
      have z := Nat.mul_le_mul_right (2^k) (show h+1 ≤ m by omega)
      rw [Nat.add_mul,Nat.one_mul] at z
      omega
    have age : h*2^k+d-m*2^k=(h-m)*2^k+d := by
      have le := Nat.mul_le_mul_right (2^k) (show m ≤ h by omega)
      rw [Nat.sub_mul]; omega
    rw [age]
    obtain ⟨a,lo,hi⟩ := Pair.bracket (h-m) (by omega)
    have low := Nat.mul_le_mul_right (2^k) lo
    rw [←Nat.pow_add] at low
    have high := Nat.mul_le_mul_right (2^k) (show h-m+1 ≤ 2^a*2 by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm,←Nat.pow_add] at high
    exact clock_gap (a+k) _ (by omega) x (by omega) (by omega)
  rfl

theorem power_mod (d : Nat) (h : Power d) : d%3 ≠ 0 := by
  obtain ⟨a,rfl⟩ := h
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ]; omega

theorem quiet_mod (k : Nat) (hk : 1 ≤ k) (L : List Nat) (h d : Nat)
    (hh : 0<h) (hd : 0<d) (bound : d ≤ 2^k)
    (matchup : ∀ m ∈ L, m<h → m%3 = h%3)
    (x : Int) (xl : 1-(↑(2^k : Nat) : Int) < x) (xr : x < (↑(2^k : Nat) : Int)) :
    field k L (h*2^k-d) x x = false := by
  apply quiet_before k hk L h d hh hd bound _ x xl xr
  intro m hm lt pw
  have no := power_mod _ pw
  have eq := matchup m hm lt
  omega

private theorem twice (k d : Nat) (hd : 0<d) (b : d ≤ 2^k)
    (i : Int) (l : -(↑(2^(k+1) : Nat) : Int) ≤ i) (r : i ≤ ↑(2^(k+1) : Nat)) :
    bits (2^(k+2)-d) i = bits (2^(k+1)-d) i := by
  have dbl := Nat.pow_succ 2 k
  have quad := Nat.pow_succ 2 (k+1)
  let p := (↑(2^k : Nat) : Int)
  let q := (↑(2^(k+1) : Nat) : Int)
  rw [show 2^(k+2)-d = (2^k-d+2^k)+2^(k+1) by rw [Nat.pow_succ _ (k+1),Nat.pow_succ _ k]; omega,
    show 2^(k+1)-d = 2^k-d+2^k by rw [Nat.pow_succ]; omega,splitBits,splitBits,splitBits,splitBits]
  rw [show i-q+p=i-p by unfold q p; omega,
      show i+q-p=i+p by unfold q p; omega,
      outside (2^k-d) (i-q-p) (by unfold p q; omega),
      outside (2^k-d) (i+q+p) (by unfold p q; omega)]
  simp [p]

private theorem replica (a k d : Nat) (hk : 1 ≤ k) (hd : 0<d) (b : 2*d ≤ 2^k)
    (i : Int) (l : -(↑(2^k : Nat) : Int) ≤ i) (r : i ≤ ↑(2^k : Nat)) :
    bits (2^a*2^k-d) i = bits (2^k-d) i := by
  induction a with
  | zero => rw [Nat.pow_zero,Nat.one_mul]
  | succ a ih =>
    have p := Nat.mul_le_mul_right (2^k) (Nat.two_pow_pos a)
    rw [Nat.one_mul,←Nat.pow_add] at p
    have eq : 2^(a+k-1+1)=2^(a+k) := by rw [show a+k-1+1=a+k by omega]
    have d2 : d ≤ 2^(a+k-1) := by rw [Nat.pow_succ] at eq; omega
    have e := twice (a+k-1) d hd d2 i (by omega) (by omega)
    rw [←Nat.pow_add] at ih ⊢
    rw [eq,show a+k-1+2=a+1+k by omega] at e
    exact e.trans ih

theorem echo_profile (k : Nat) (hk : 1 ≤ k) (L : List Nat) (h d : Nat)
    (hh : 0<h) (hd : 0<d) (b : 2*d ≤ 2^k)
    (x : Int) (xl : 1-(↑(2^k : Nat) : Int) < x) (xr : x < (↑(2^k : Nat) : Int)) :
    field k L (h*2^k-d) x x = (echo L h && clock (2^k-d) x) := by
  rw [superpose _ _ _ hk]
  have f (m : Nat) : (if m*2^k ≤ h*2^k-d then clock (h*2^k-d-m*2^k) x else false) =
      (tap h m && clock (2^k-d) x) := by
    simp only [slot_lt h m k d hd (by omega)]
    by_cases yes : m < h ∧ Power (h-m)
    · rw [if_pos (Or.inl yes.1),(tap_spec h m).mpr yes,Bool.true_and,elapsed]
      obtain ⟨a,eq⟩ := yes.2
      unfold clock line
      rw [eq,replica a k d hk hd b x (by omega) (by omega),
          replica a k d hk hd b (x-1) (by omega) (by omega)]
    have zero : tap h m = false := by
      cases e : tap h m with
      | false => rfl
      | true => exact (yes ((tap_spec h m).mp e)).elim
    rw [zero,Bool.false_and]
    split
    · rename_i cond
      have lt : m<h := by omega
      rw [elapsed]
      exact Pair.quiet_before _ _ d (by omega) (fun z => yes ⟨lt,z⟩) (by omega) x xl xr
    rfl
  cases q : clock (2^k-d) x
  · rw [Bool.and_false]
    exact fold_false _ _ (fun m _ => by rw [f,q,Bool.and_false])
  · rw [Bool.and_true]
    exact fold_congr _ _ _ (fun m _ => by rw [f,q,Bool.and_true])

theorem probe (k : Nat) (hk : 2 ≤ k) (L : List Nat) (h : Nat) (hh : 0<h)
    (x : Int) (xl : 1-(↑(2^k : Nat) : Int) < x) (xr : x < (↑(2^k : Nat) : Int)) :
    field k L (h*2^k-1) x x = echo L h ∧
    field k L (h*2^k-2) x x = (echo L h && decide (x%4=2 ∨ x%4=3)) := by
  have q : 4 ≤ 2^k := by
    have q := Nat.mul_le_mul_right 4 (Nat.two_pow_pos (k-2))
    rw [show k = k-2+2 by omega,Nat.pow_add]
    omega
  have a := clock_last (k-1) x
  have b := clock_penultimate (k-2) x
  rw [show k-1+1=k by omega] at a
  rw [show k-2+2=k by omega] at b
  have e : clock (2^k-2) x = decide (x%4=2 ∨ x%4=3) := by
    apply Bool.eq_iff_iff.mpr
    rw [b (by omega) (by omega),decide_eq_true_eq]
  rw [echo_profile k (by omega) L h 1 hh (by decide) (by omega) x xl xr,
      echo_profile k (by omega) L h 2 hh (by decide) (by omega) x xl xr,
      a (by omega) (by omega),e,Bool.and_true]
  exact ⟨rfl,rfl⟩

#print axioms evolve
#print axioms probe
#print axioms quiet_mod
#print axioms quiet_after
#print axioms echo_profile
end CA.Diagonal.Pair.Echo
