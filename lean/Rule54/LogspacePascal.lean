import LogspaceSchedule

/-! Computing a Pascal digit without storing the stream. The list of
selected indices is implicit in a bitwise test on the descending counter. -/
namespace Detector.Loader

/-- XOR the entries at indices n-1 down to 0 into a single Boolean. -/
def xorLoop (f : Nat → Bool) : Nat → Bool → Bool
  | 0, acc => acc
  | j+1, acc => xorLoop f j (f j ^^ acc)

private theorem splitLoop (f : Nat → Bool) (l n : Nat) (acc : Bool) :
    xorLoop f (l+n) acc = xorLoop f l (xorLoop (fun j => f (l+j)) n acc) := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,xorLoop,ih]
    rfl

private theorem agreeLoop {f g : Nat → Bool} {n : Nat} (h : ∀ j, j < n → f j = g j)
    (acc : Bool) : xorLoop f n acc = xorLoop g n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => rw [xorLoop,xorLoop,h n (by omega),ih (fun j hj => h j (by omega))]

/-- No index above k can pass the test. -/
private theorem skip {k l : Nat} (h : k < l) (n : Nat) (b : Nat → Bool) (acc : Bool) :
    xorLoop (fun j => if (l+j) &&& k == l+j then b (l+j) else false) n acc = acc := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : (l+n) &&& k < l+n := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    rw [xorLoop,if_neg (fun e => (Nat.ne_of_lt lt) (beq_iff_eq.mp e)),Bool.false_xor,ih]

private theorem low {m j k : Nat} (hj : j < 2^m) (hk : k < 2^m) :
    j &&& (2^m+k) = j &&& k := by
  have lt : j &&& (2^m+k) < 2^m := Nat.lt_of_le_of_lt Nat.and_le_left hj
  rw [← Nat.mod_eq_of_lt lt,Nat.and_mod_two_pow,Nat.add_mod_left,
      Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk]

private theorem high {m j k : Nat} (hj : j < 2^m) (hk : k < 2^m) :
    (2^m+j) &&& (2^m+k) = 2^m+(j &&& k) := by
  have hp : 0 < 2^m := by omega
  rw [← Nat.div_add_mod ((2^m+j) &&& (2^m+k)) (2^m),Nat.and_div_two_pow,
      Nat.and_mod_two_pow,Nat.add_mod_left,Nat.add_mod_left,Nat.add_div_left j hp,
      Nat.add_div_left k hp,Nat.div_eq_of_lt hj,Nat.div_eq_of_lt hk,
      Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk,Nat.and_self,Nat.mul_one]

private theorem difference (b : Nat → Bool) (m k i : Nat) (hk : k < 2^m) (acc : Bool) :
    xorLoop (fun j => if j &&& k == j then b (i+j) else false) (2^m) acc =
      (diff k b i ^^ acc) := by
  induction m generalizing k i acc with
  | zero =>
    rw [Nat.pow_zero] at hk
    rw [show k=0 by omega]
    rfl
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_two] at hk ⊢
    rw [splitLoop]
    by_cases small : k < 2^m
    · rw [skip small _ (fun j => b (i+j)),ih k i small]
    · obtain ⟨l,rfl⟩ : ∃ l, k = 2^m+l := ⟨k-2^m,by omega⟩
      have hl : l < 2^m := by omega
      have first (v : Bool) :
          xorLoop (fun j => if j &&& (2^m+l) == j then b (i+j) else false) (2^m) v =
            (diff l b i ^^ v) := by
        rw [← ih l i hl]
        exact agreeLoop (fun j hj => by rw [low hj hl]) v
      rw [first,diff_split,Bool.xor_assoc,← ih l (i+2^m) hl]
      apply congrArg (diff l b i ^^ ·)
      apply agreeLoop
      intro j hj
      rw [high hj hl,Nat.add_assoc]
      simp only [beq_iff_eq,Nat.add_left_cancel_iff]

/-- A single backwards pass tests each possible submask of k. The loop
requires just the input accessor, k, a counter and one parity bit. -/
theorem pascal_loop (b : Nat → Bool) {m k : Nat} (hk : k < 2^m) :
    pascal b k = xorLoop (fun j => if j &&& k == j then b j else false) (2^m) false := by
  simpa only [pascal,Nat.zero_add,Bool.xor_false] using (difference b m k 0 hk false).symm

/-- The same pass may start at k itself, without computing a power of two. -/
theorem pascal_short (b : Nat → Bool) (k : Nat) :
    pascal b k = xorLoop (fun j => if j &&& k == j then b j else false) (k+1) false := by
  have h : k < 2^k := Nat.lt_two_pow_self
  rw [pascal_loop b h,show 2^k=k+1+(2^k-(k+1)) by omega,splitLoop,skip (Nat.lt_succ_self k)]

end Detector.Loader
