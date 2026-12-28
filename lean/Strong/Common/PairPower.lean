import Pair

/-! The diagonal Rule 90 clock. Dyadic duplication gives a sharp central
gap. The last two stages of a dyadic interval admit closed formulas. -/
namespace CA.Diagonal.Pair

theorem duplicate (w : Row) (k : Nat) (i : Int) :
    iter rule90 (2^k) w i = (w (i-(↑(2^k : Nat) : Int)) ^^ w (i+(↑(2^k : Nat) : Int))) := by
  induction k generalizing i w with
  | zero => rfl
  | succ k ih =>
    let p := (↑(2^k : Nat) : Int)
    rw [Nat.pow_succ,Nat.mul_two,iter_add,ih,ih,ih,Int.natCast_add]
    rw [show i-p-p=i-(p+p) by omega,show i-p+p=i by omega,
        show i+p-p=i by omega,show i+p+p=i+(p+p) by omega]
    cases w i <;> cases w (i-(p+p)) <;> cases w (i+(p+p)) <;> rfl

def seed : Row := fun i => decide (i = 0)
def bits (t : Nat) := iter rule90 t seed
def clock (t : Nat) := line (bits t)

theorem seed_ok : Alt 0 seed := by
  intro i hi
  exact decide_eq_false (by omega)

theorem physical (n : Nat) (hn : n ∈ [453,461]) (t : Nat) (x : Int) :
    iter (Rule.ofNat n).ca.step (2*t) (paint seed) x x = clock t x := by
  rw [orbit n hn seed seed_ok]
  simp [paint,clock,bits]

theorem splitBits (k t : Nat) (i : Int) :
    bits (t+2^k) i =
      (bits t (i-(↑(2^k : Nat) : Int)) ^^ bits t (i+(↑(2^k : Nat) : Int))) := by
  unfold bits
  rw [iter_add,duplicate]

theorem outside (t : Nat) (i : Int) (far : i < -(t : Int) ∨ (t : Int) < i) :
    bits t i = false := by
  induction t generalizing i with
  | zero => exact decide_eq_false (by omega)
  | succ t ih =>
    unfold bits
    rw [iter_add]
    change (bits t (i-1) ^^ bits t (i+1)) = false
    rw [ih _ (by omega),ih _ (by omega)]
    rfl

theorem gap (k t : Nat) (lo : 2^k ≤ t) (i : Int)
    (left : (t : Int)-2*(↑(2^k : Nat) : Int) < i)
    (right : i < 2*(↑(2^k : Nat) : Int)-(t : Int)) : bits t i = false := by
  have h := splitBits k (t-2^k) i
  rw [Nat.sub_add_cancel lo] at h
  rw [h,outside _ _ (by omega),outside _ _ (by omega)]
  rfl

theorem clock_gap (k t : Nat) (lo : 2^k ≤ t) (x : Int)
    (left : (t : Int)-2*(↑(2^k : Nat) : Int)+1 < x)
    (right : x < 2*(↑(2^k : Nat) : Int)-(t : Int)) : clock t x = false := by
  unfold clock line
  rw [gap k t lo x (by omega) right,gap k t lo (x-1) (by omega) (by omega)]
  rfl


private theorem xor_true (a b : Bool) :
    (a ^^ b) = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true) := by
  cases a <;> cases b <;> decide

theorem bits_last (k : Nat) (i : Int) :
    bits (2^(k+1)-1) i =
      decide (-(↑(2^(k+1) : Nat) : Int) < i ∧ i < (↑(2^(k+1) : Nat) : Int) ∧ i%2 = 1) := by
  induction k generalizing i with
  | zero =>
    change ((decide (i-1 = 0)) ^^ (decide (i+1 = 0))) =
      decide (-2 < i ∧ i < 2 ∧ i%2 = 1)
    apply Bool.eq_iff_iff.mpr
    simp only [xor_true,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  | succ k ih =>
    have hp := Nat.two_pow_pos (k+1)
    have even : (↑(2^(k+1) : Nat) : Int) % 2 = 0 := by rw [Nat.pow_succ]; omega
    rw [Nat.pow_succ _ (k+1),show 2^(k+1)*2-1=2^(k+1)-1+2^(k+1) by omega,
      splitBits,ih,ih]
    apply Bool.eq_iff_iff.mpr
    simp only [xor_true,decide_eq_true_eq,decide_eq_false_iff_not]
    omega

theorem bits_penultimate (k : Nat) (i : Int) :
    bits (2^(k+2)-2) i =
      decide (-(↑(2^(k+2) : Nat) : Int) < i ∧ i < (↑(2^(k+2) : Nat) : Int) ∧ i%4 = 2) := by
  induction k generalizing i with
  | zero =>
    change bits (0+2^1) i = decide (-4 < i ∧ i < 4 ∧ i%4 = 2)
    rw [splitBits]
    change ((decide (i-2 = 0)) ^^ (decide (i+2 = 0))) =
      decide (-4 < i ∧ i < 4 ∧ i%4 = 2)
    apply Bool.eq_iff_iff.mpr
    simp only [xor_true,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  | succ k ih =>
    have hp : 2 ≤ 2^(k+2) := by
      have h := Nat.two_pow_pos (k+1)
      rw [Nat.pow_succ _ (k+1)]
      omega
    have four : (↑(2^(k+2) : Nat) : Int) % 4 = 0 := by rw [Nat.pow_add]; omega
    rw [Nat.pow_succ _ (k+2),show 2^(k+2)*2-2=2^(k+2)-2+2^(k+2) by omega,
      splitBits,ih,ih]
    apply Bool.eq_iff_iff.mpr
    simp only [xor_true,decide_eq_true_eq,decide_eq_false_iff_not]
    omega

theorem clock_last (k : Nat) (x : Int)
    (l : -(↑(2^(k+1) : Nat) : Int) < x) (r : x ≤ (↑(2^(k+1) : Nat) : Int)) :
    clock (2^(k+1)-1) x = true := by
  have even : (↑(2^(k+1) : Nat) : Int) % 2 = 0 := by rw [Nat.pow_succ]; omega
  unfold clock line
  rw [bits_last,bits_last]
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem clock_penultimate (k : Nat) (x : Int)
    (l : -(↑(2^(k+2) : Nat) : Int) < x) (r : x ≤ (↑(2^(k+2) : Nat) : Int)) :
    clock (2^(k+2)-2) x = true ↔ x%4 = 2 ∨ x%4 = 3 := by
  have four : (↑(2^(k+2) : Nat) : Int) % 4 = 0 := by rw [Nat.pow_add]; omega
  unfold clock line
  rw [bits_penultimate,bits_penultimate]
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem bracket (h : Nat) (hh : 0 < h) : ∃ k : Nat, 2^k ≤ h ∧ h < 2^k*2 := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases hz : h = 0
    · exact ⟨0,by omega,by omega⟩
    obtain ⟨k,lo,hi⟩ := ih (by omega)
    by_cases step : h+1 < 2^k*2
    · exact ⟨k,by omega,step⟩
    · exact ⟨k+1,by rw [Nat.pow_succ]; omega,by rw [Nat.pow_succ]; omega⟩

def Power (h : Nat) := ∃ a : Nat, h = 2^a

/-- The whole central window is empty from (h−1)Q through hQ for
nonpowers h. For powers the statement holds at hQ itself. -/
theorem quiet (h k t : Nat) (hh : 0 < h)
    (left : (h-1)*2^k ≤ t) (right : t ≤ h*2^k)
    (skip : Power h → t = h*2^k) (x : Int)
    (xl : 1-(↑(2^k : Nat) : Int) < x) (xr : x < (↑(2^k : Nat) : Int)) :
    clock t x = false := by
  obtain ⟨a,lo,hi⟩ := bracket h hh
  have low : 2^(a+k) ≤ t := by
    rw [Nat.pow_add]
    by_cases eq : h=2^a
    · rw [skip ⟨a,eq⟩,eq]; exact Nat.le_refl _
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2^a ≤ h-1 by omega)) left
  have high : t+2^k ≤ 2^(a+k)*2 := by
    have b := Nat.mul_le_mul_right (2^k) (show h+1 ≤ 2^a*2 by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm] at b
    rw [Nat.pow_add]
    omega
  exact clock_gap _ _ low x (by omega) (by omega)

theorem quiet_tick (h k : Nat) (hh : 0 < h) (x : Int)
    (xl : 1-(↑(2^k : Nat) : Int) < x) (xr : x < (↑(2^k : Nat) : Int)) :
    clock (h*2^k) x = false := by
  apply quiet _ _ _ hh _ (Nat.le_refl _) (fun _ => rfl) x xl xr
  exact Nat.mul_le_mul_right _ (by omega)

theorem quiet_before (h k d : Nat) (hh : 0 < h) (no : ¬ Power h)
    (hd : d ≤ 2^k) (x : Int)
    (xl : 1-(↑(2^k : Nat) : Int) < x) (xr : x < (↑(2^k : Nat) : Int)) :
    clock (h*2^k-d) x = false := by
  apply quiet _ _ _ hh _ (Nat.sub_le _ _) (fun hp => (no hp).elim) x xl xr
  have eq : h * 2^k = (h-1)*2^k + 2^k := by
    rw [← Nat.succ_mul, show (h-1).succ = h by omega]
  omega

theorem strobes (h k : Nat) (hh : 0 < h) (hk : 2 ≤ k) (x : Int)
    (xl : 1-(↑(2^k : Nat) : Int) < x) (xr : x < (↑(2^k : Nat) : Int)) :
    (clock (h*2^k-1) x = true ↔ Power h) ∧
    (clock (h*2^k-2) x = true ↔ Power h ∧ (x%4 = 2 ∨ x%4 = 3)) := by
  by_cases yes : Power h
  · obtain ⟨a,eq⟩ := yes
    have hp : 2^k ≤ h*2^k := by
      have e := Nat.mul_le_mul_right (2^k) (show 1 ≤ h by omega)
      simpa using e
    have id : h * 2^k = 2^(a+k) := by rw [eq,Nat.pow_add]
    rw [id] at hp ⊢
    have h1 := clock_last (a+k-1) x
    have h2 := clock_penultimate (a+k-2) x
    rw [show a+k-1+1 = a+k by omega] at h1
    rw [show a+k-2+2 = a+k by omega] at h2
    have e : Power h := ⟨a,eq⟩
    simp only [h1 (by omega) (by omega),h2 (by omega) (by omega),e,true_and,iff_self,and_self]
  · have h2 : 2 ≤ 2^k := by
      have eq : k=k-1+1 := by omega
      have a := Nat.two_pow_pos (k-1)
      rw [eq,Nat.pow_succ]
      omega
    rw [quiet_before h k 1 hh yes (by omega) x xl xr,
        quiet_before h k 2 hh yes h2 x xl xr]
    simp [yes]

theorem extremes (t : Nat) : bits t (-(t : Int)) = true ∧ bits t t = true := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    have prev (i : Int) : bits (t+1) i = (bits t (i-1) ^^ bits t (i+1)) := by
      unfold bits
      rw [iter_add]
      rfl
    rw [prev,prev,show -(↑(t+1) : Int)+1 = -(t : Int) by omega,
        show (↑(t+1) : Int)-1 = (t : Int) by omega,ih.1,ih.2,
        outside _ _ (by omega),outside _ _ (by omega)]
    exact ⟨rfl,rfl⟩

theorem gap_edges (k t : Nat) (lo : 2^k ≤ t) (hi : t < 2^k*2) :
    bits t ((t : Int)-2*(↑(2^k : Nat) : Int)) = true ∧
    bits t (2*(↑(2^k : Nat) : Int)-(t : Int)) = true := by
  have a := splitBits k (t-2^k) ((t : Int)-2*(↑(2^k : Nat) : Int))
  have b := splitBits k (t-2^k) (2*(↑(2^k : Nat) : Int)-(t : Int))
  rw [Nat.sub_add_cancel lo] at a b
  rw [a,b,show (t : Int)-2*(↑(2^k : Nat) : Int)+↑(2^k : Nat) = ↑(t-2^k : Nat) by omega,
    show 2*(↑(2^k : Nat) : Int)-(t : Int)-↑(2^k : Nat) = -(↑(t-2^k : Nat) : Int) by omega,
    (extremes (t-2^k)).1,(extremes (t-2^k)).2,
    outside _ _ (by omega),outside _ _ (by omega)]
  exact ⟨rfl,rfl⟩

#print axioms duplicate
#print axioms physical
#print axioms gap
#print axioms gap_edges
#print axioms quiet_before
#print axioms strobes
end CA.Diagonal.Pair
