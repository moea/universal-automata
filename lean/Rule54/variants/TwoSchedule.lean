import LogspaceLoader

/-! The stream schedule for both counters, with index zero at the least
significant bit. This module replaces LogspaceSchedule in the `loader2`
replay. Four blocks of `n` bits are scanned: the timing stream, the right
digits, a copy of the left digits that absorbs the coupling between
neighbouring blocks, and the left digits. -/
namespace Detector.Loader
open Rule54Lean

/-- Iterate finite differences. The index increases towards the left. -/
def diff : Nat → (Nat → Bool) → Nat → Bool
  | 0, b, i => b i
  | k+1, b, i => diff k b i ^^ diff k b (i+1)

private theorem diff_add (k n : Nat) (b : Nat → Bool) :
    diff (k+n) b = diff n (diff k b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [Nat.add_succ, diff, ih]
    rfl

private theorem diff_agree {b c : Nat → Bool} {i k : Nat}
    (h : ∀ j, j ≤ k → b (i+j) = c j) : diff k b i = diff k c 0 := by
  suffices ∀ l t, l+t ≤ k → diff l b (i+t) = diff l c t from this k 0 (by omega)
  intro l
  induction l with
  | zero => exact fun t ht => h t (by omega)
  | succ l ih =>
    intro t ht
    rw [diff, diff, ih t (by omega), Nat.add_assoc, ih (t+1) (by omega)]

/-- Submask expansion by the leading bit. -/
theorem diff_power (m : Nat) (b : Nat → Bool) (i : Nat) :
    diff (2^m) b i = (b i ^^ b (i+2^m)) := by
  induction m generalizing b i with
  | zero => rfl
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_two, diff_add, ih, ih, ih, Nat.add_assoc]
    generalize b i = x
    generalize b (i+2^m) = y
    generalize b (i+(2^m+2^m)) = z
    cases x <;> cases y <;> cases z <;> rfl

theorem diff_split (m k : Nat) (b : Nat → Bool) (i : Nat) :
    diff (2^m+k) b i = (diff k b i ^^ diff k b (i+2^m)) := by
  rw [Nat.add_comm (2^m) k, diff_add, diff_power]

/-- Pascal transform of the little-endian digits, also its own inverse. -/
def pascal (b : Nat → Bool) (k : Nat) := diff k b 0

private theorem involution (b : Nat → Bool) (k i : Nat) :
    diff k (pascal b) i = diff i b k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [diff, ih, ih, diff]
    cases diff i b k <;> cases diff i b (k+1) <;> rfl

/-- The four blocks after the final pair of sweeps, in reverse order:
timing, right digits, the spacer and left digits. -/
private def finalBits (c d : Nat → Bool) (n i : Nat) : Bool :=
  if i < n then true else if i < n+n then pascal d (i-n)
  else if i < n+n+n then false else if i < n+n+n+n then pascal c (i-(n+n+n)) else false

private theorem left_bit (c d : Nat → Bool) {k n : Nat} (hk : k < n) :
    diff k (finalBits c d n) (n+n+n) = c k := by
  rw [diff_agree (c := pascal c) (by
    intro j hj
    simp [finalBits,show ¬ n+n+n+j < n by omega,show ¬ n+n+n+j < n+n by omega,
      show ¬ n+n+n+j < n+n+n by omega,show n+n+n+j < n+n+n+n by omega]),involution]
  rfl

private theorem right_bit (c d : Nat → Bool) {k n : Nat} (hk : k < n) :
    diff k (finalBits c d n) n = d k := by
  rw [diff_agree (c := pascal d) (by
    intro j hj
    simp [finalBits,show n+j < n+n by omega,show ¬n+j < n by omega]),involution]
  rfl

private theorem release_bit (c d : Nat → Bool) {k n : Nat} (hk : k < n) :
    diff k (finalBits c d n) 0 = decide (k = 0) := by
  rw [diff_agree (c := fun _ => true) (by
    intro j hj
    simp [finalBits,show j < n by omega])]
  suffices ∀ l i, diff l (fun _ => true) i = decide (l = 0) from this k 0
  intro l
  induction l with
  | zero => intro i; rfl
  | succ l ih =>
    intro i
    rw [diff,ih,ih]; cases l <;> rfl

/-- A segment of the reverse-indexed stream in physical reading order. -/
def segment (f : Nat → Bool) (a : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => f (a+n) :: segment f a n

private theorem scan_diff (k : Nat) (f : Nat → Bool) (a n : Nat) :
    scanBits (diff k f (a+n)) (segment (diff (k+1) f) a n) =
      (segment (diff k f) a n, diff k f a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (diff k f (a+n.succ) ^^ diff (k+1) f (a+n)) = diff k f (a+n) := by
      rw [diff,Nat.add_succ]
      cases diff k f (a+n) <;> cases diff k f (a+n+1) <;> rfl
    rw [segment,scanBits,h,ih,segment]

/-- Read b(k-1), ..., b(0), most significant first. -/
def accumulate (b : Nat → Bool) : Nat → Nat → Nat
  | 0, r => r
  | k+1, r => accumulate b k (2*r+(b k).toNat)

private theorem last_bit (b : Nat → Bool) (k r : Nat) :
    accumulate b (k+1) r = 2 * accumulate (fun i => b (i+1)) k r + (b 0).toNat := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [accumulate, ih]
    rfl

def digit (w : List Bool) (i : Nat) : Bool := w[i]?.getD false

private theorem accumulate_bits (w : List Bool) (n : Nat) (h : w.length ≤ n) :
    accumulate (digit w) n 0 = SourceMachine.bits w := by
  induction n generalizing w with
  | zero =>
    have e : w = [] := by simpa using h
    rw [e]
    rfl
  | succ n ih =>
    rw [last_bit]
    cases w with
    | nil =>
      have e : (fun i => digit [] (i+1)) = digit [] := rfl
      rw [e, ih [] (by simp)]
      rfl
    | cons a w =>
      have e : (fun i => digit (a::w) (i+1)) = digit w := rfl
      rw [e, ih w (by simpa using h)]
      rfl

private theorem segment_append (f : Nat → Bool) (a p q : Nat) :
    segment f a (q+p) = segment f (a+q) p ++ segment f a q := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [← Nat.add_assoc, segment, ih, segment, Nat.add_assoc]
    rfl

private theorem outside (c d : Nat → Bool) (n k : Nat) (i : Nat) (hi : n+n+n+n ≤ i) :
    diff k (finalBits c d n) i = false := by
  induction k generalizing i with
  | zero => simp [diff,finalBits,show ¬ i < n by omega,show ¬ i < n+n by omega,
      show ¬ i < n+n+n by omega,show ¬ i < n+n+n+n by omega]
  | succ k ih => rw [diff, ih i hi, ih _ (by omega)]; rfl

private def atStep (c d : Nat → Bool) (n k l r : Nat) :=
  let w := diff k (finalBits c d n)
  start (segment w (n+n+n) n) (segment w n (n+n)) (segment w 0 n) l r

private theorem perform (c d : Nat → Bool) (n k l r : Nat) (hk : k < n) :
    Quiet (atStep c d n (k+1) l r)
      (Tag.trim (!(decide (k = 0)))
        (atStep c d n k (2*l+(c k).toNat) (2*r+(d k).toNat))) := by
  let w := diff (k+1) (finalBits c d n)
  have a := scan_diff k (finalBits c d n) (n+n+n) n
  have b := scan_diff k (finalBits c d n) n (n+n)
  have z := scan_diff k (finalBits c d n) 0 n
  rw [outside c d n k (n+n+n+n) (by omega)] at a
  rw [show n+(n+n) = n+n+n by omega] at b
  rw [Nat.zero_add] at z
  have s := quiet_double_sweep (segment w (n+n+n) n) (segment w n (n+n)) (segment w 0 n) l r
  dsimp only [w] at s
  rw [a] at s
  dsimp only at s
  rw [left_bit c d hk] at s b
  rw [b] at s
  dsimp only at s
  rw [right_bit c d hk] at s z
  rw [z] at s
  dsimp only at s
  rw [release_bit c d hk] at s
  exact s

private theorem advance (c d : Nat → Bool) (n k l r : Nat) (hk : k < n) :
    Quiet (atStep c d n (k+1) l r)
      (released (accumulate c (k+1) l) (accumulate d (k+1) r)) := by
  induction k generalizing l r with
  | zero =>
    refine Quiet.trans (perform c d n 0 l r hk) ?_
    exact quiet_release_sweep _ _ _ _ _
  | succ k ih =>
    refine Quiet.trans (perform c d n (k+1) l r hk) ?_
    exact ih _ _ (by omega)

private theorem agreement (f g : Nat → Bool) (a n : Nat)
    (h : ∀ j, j < n → f (a+j) = g j) : segment f a n = segment g 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segment, segment, Nat.zero_add, h n (by omega), ih (by
      intro j hj
      exact h j (by omega))]

/-- Initial streams: the left digits, the same again followed by the right
digits, and the complemented right digits. Each bit of a Pascal transform
can be read by iterating 'diff_split' through the high set bits of its index. -/
def planned (c d : Nat → Bool) (n : Nat) :=
  start (segment (pascal c) 0 n) (segment (pascal c) 0 n ++ segment (pascal d) 0 n)
    (segment (fun i => !(pascal d i)) 0 n) 0 0

private theorem begin_plan (c d : Nat → Bool) (n m : Nat) (h : n = 2^m) :
    atStep c d n n 0 0 = planned c d n := by
  have H (i : Nat) :
      diff n (finalBits c d n) i = (finalBits c d n i ^^ finalBits c d n (i+n)) := by
    subst n
    exact diff_power m _ _
  have x := agreement (diff n (finalBits c d n)) (pascal c) (n+n+n) n (by
    intro j hj
    rw [H]
    simp [finalBits,show ¬ n+n+n+j < n by omega,show ¬ n+n+n+j < n+n by omega,
      show ¬ n+n+n+j < n+n+n by omega,show n+n+n+j < n+n+n+n by omega,
      show ¬ n+n+n+j+n < n by omega,show ¬ n+n+n+j+n < n+n by omega,
      show ¬ n+n+n+j+n < n+n+n by omega,show ¬ n+n+n+j+n < n+n+n+n by omega])
  have s := agreement (diff n (finalBits c d n)) (pascal c) (n+n) n (by
    intro j hj
    rw [H]
    simp [finalBits,show ¬ n+n+j < n by omega,show ¬ n+n+j < n+n by omega,
      show n+n+j < n+n+n by omega,
      show ¬ n+n+j+n < n by omega,show ¬ n+n+j+n < n+n by omega,
      show ¬ n+n+j+n < n+n+n by omega,show n+n+j+n < n+n+n+n by omega,
      show n+n+j+n-(n+n+n) = j by omega])
  have r := agreement (diff n (finalBits c d n)) (pascal d) n n (by
    intro j hj
    rw [H]
    simp [finalBits,show ¬ n+j < n by omega,show n+j < n+n by omega,
      show ¬ n+j+n < n by omega,show ¬ n+j+n < n+n by omega,show n+j+n < n+n+n by omega])
  have y := agreement (diff n (finalBits c d n)) (fun i => !(pascal d i)) 0 n (by
    intro j hj
    rw [H,Nat.zero_add]
    simp [finalBits,hj,show ¬ j+n < n by omega,show j+n < n+n by omega])
  unfold atStep planned
  dsimp only
  rw [x,y,segment_append,s,r]

theorem planned_runs (u w : List Bool) (m : Nat) (hu : u.length ≤ 2^m) (hw : w.length ≤ 2^m) :
    Quiet (planned (digit u) (digit w) (2^m))
      (released (SourceMachine.bits u) (SourceMachine.bits w)) := by
  rw [←begin_plan (digit u) (digit w) (2^m) m rfl, ←accumulate_bits u (2^m) hu,
    ←accumulate_bits w (2^m) hw]
  have hp : 0 < 2^m := Nat.pow_pos (by decide)
  generalize 2^m = n at *
  cases n with
  | zero => contradiction
  | succ k => exact advance (digit u) (digit w) _ k 0 0 (by omega)

/-- Both tape rays fit in `2^m` digits. -/
def Fits (t : SourceMachine.Tape) (m : Nat) : Prop :=
  t.left.length ≤ 2^m ∧ t.right.length ≤ 2^m

/-- Reach the folded interpreter input. Neither counter is materialized
at the start. -/
theorem planned_input (t : SourceMachine.Tape) (h : t.head = false)
    (m : Nat) (hw : Fits t m) :
    Quiet (planned (digit t.left) (digit t.right) (2^m))
      (((SourceMachine.encode 0 t false).map SourceMachine.symbolCode).map fold) := by
  rw [initial_word t h]
  exact planned_runs t.left t.right m hw.1 hw.2

theorem planned_length (c d : Nat → Bool) (n : Nat) :
    (planned c d n).length = 8*n+8 := by
  have data (f : Nat → Bool) (i : Nat) :
      (source (segment f 0 i)).length = 2*i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [source,segment,List.flatMap_cons,List.length_append,List.length_cons,
        List.length_nil] at *
      omega
  have both (f g : Nat → Bool) (i : Nat) :
      (source (segment f 0 i ++ segment g 0 i)).length = 4*i := by
    have e : source (segment f 0 i ++ segment g 0 i) =
        source (segment f 0 i) ++ source (segment g 0 i) := by
      simp [source]
    rw [e,List.length_append,data,data]
    omega
  simp only [planned,start,List.length_append,data,both]
  change 2+2*n+2+0+2+4*n+2+0+2*n = _
  omega

/-- Width exponent of all streams, even for an empty tape. -/
def width (t : SourceMachine.Tape) :=
  if t.left.length + t.right.length ≤ 1 then 0
  else (t.left.length + t.right.length - 1).log2 + 1

theorem width_sum (t : SourceMachine.Tape) :
    t.left.length + t.right.length ≤ 2^(width t) := by
  unfold width
  split
  · simpa
  · have h : t.left.length + t.right.length - 1 <
        2^((t.left.length + t.right.length-1).log2+1) := Nat.lt_log2_self
    omega

theorem width_spec (t : SourceMachine.Tape) : Fits t (width t) := by
  have h := width_sum t
  exact ⟨by omega,by omega⟩

theorem width_bound (t : SourceMachine.Tape) :
    2^(width t) ≤ 2*(t.left.length + t.right.length)+1 := by
  unfold width
  split
  · simp
  · rw [Nat.pow_succ]
    have h := Nat.log2_self_le (show t.left.length + t.right.length - 1 ≠ 0 by omega)
    omega

def compact (t : SourceMachine.Tape) (m : Nat) :=
  Weighted.encode (Weighted.seed (planned (digit t.left) (digit t.right) (2^m)))

theorem compact_guarded (t : SourceMachine.Tape) (m a : Nat) :
    3 ≤ (Weighted.run rules a (0,compact t m)).2.count true :=
  Weighted.guarded_orbit _ _ _

#print axioms diff_split
#print axioms planned_input
#print axioms planned_length
#print axioms width_spec
#print axioms width_bound
#print axioms compact_guarded
end Detector.Loader
