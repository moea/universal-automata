import TagLoader.Streams
/-!
# A loader for two unary counters

Twenty letters, with productions of length at most four, are added to a 2-tag
system that has a guard `gd ↦ gd gd`.  From a word of `6N + 8` letters that
carries two `N`-digit binary numbers `ℓ` and `r` (`N` a power of two), the
system reaches the word

  `hd  ca^(2ℓ)  gd gd  cb^(2r)`

and on the way selects only the twenty loader letters and the guard.
-/
namespace TagLoader

inductive Sym
  | Q | J | V
  | U | L | W
  | R | Ee | T
  | A | C | Z | B | D
  | Pl | Il | Fl
  | Pr | Ir | Fr
  | gd | hd | ca | cb
  deriving DecidableEq, Repr

open Sym

/-- The loader.  The productions of `hd`, `ca`, `cb` are never used; they belong
to the system that is being loaded. -/
def prod : Sym → List Sym
  | Q => [V, V] | V => [Q, J] | J => [gd, hd]
  | U => [W, W] | W => [U, L, U, L] | L => [ca, ca]
  | R => [T, T] | T => [R, Ee, R, Ee] | Ee => [cb, cb]
  | gd => [gd, gd]
  | A => [B, D] | C => [D, B, Z] | B => [A, Z] | D => [C, Z] | Z => []
  | Pl => [Il, Fl] | Il => [Pl, Z] | Fl => [Pl, Z, U, L]
  | Pr => [Ir, Fr] | Ir => [Pr, Z] | Fr => [Pr, Z, R, Ee]
  | hd => [] | ca => [] | cb => []

/-- The loader letters and the guard. -/
def own : Sym → Bool
  | hd => false | ca => false | cb => false
  | _ => true

/-- Selected letters must be loader letters or the guard. -/
def Own (x : Sym) : Prop := own x = true

/-- `n` copies of a word. -/
def pow (w : List Sym) : Nat → List Sym
  | 0 => []
  | n+1 => w ++ pow w n

theorem pow_add (w : List Sym) (m n : Nat) : pow w (m + n) = pow w m ++ pow w n := by
  induction m with
  | zero => simp [pow]
  | succ m ih =>
    have e : m + 1 + n = (m + n) + 1 := by omega
    rw [e]; simp [pow, ih]

@[simp] theorem pow_length (w : List Sym) (n : Nat) : (pow w n).length = n * w.length := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow, ih, Nat.succ_mul]; omega

theorem pow_double (x y : Sym) (n : Nat) : pow [x, y, x, y] n = pow [x, y] (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [e]; simp [pow, ih]

theorem pow_all (w : List Sym) (n : Nat) (h : w.all own = true) : (pow w n).all own = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow, List.all_append, h, ih, Bool.and_self]

theorem pow_pair_replicate (x : Sym) (n : Nat) : pow [x, x] n = List.replicate (2 * n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [e]; simp [pow, ih, List.replicate_succ]

/-- A stream in the first form: a pair per bit. -/
def sigma : List Bool → List Sym
  | [] => []
  | x :: X => (if x then C else A) :: Z :: sigma X

/-- A stream in the second form: two letters for a zero, three for a one. -/
def tau : List Bool → List Sym
  | [] => []
  | false :: X => B :: D :: tau X
  | true :: X => D :: B :: Z :: tau X

@[simp] theorem sigma_length (X : List Bool) : (sigma X).length = 2 * X.length := by
  induction X with
  | nil => rfl
  | cons x X ih => simp [sigma, ih]; omega

theorem sigma_all (X : List Bool) : (sigma X).all own = true := by
  induction X with
  | nil => rfl
  | cons x X ih => cases x <;> simp [sigma, ih, own]

theorem tau_all (X : List Bool) : (tau X).all own = true := by
  induction X with
  | nil => rfl
  | cons x X ih => cases x <;> simp [tau, ih, own]

/-- The length of the second form counts the ones modulo two. -/
theorem tau_parity : ∀ (X : List Bool) (p : Bool),
    ((tau X).length + p.toNat) % 2 = (carry p X).toNat
  | [], p => by cases p <;> rfl
  | x :: X, p => by
    have ih := tau_parity X (p ^^ x)
    cases p <;> cases x <;> simp [tau, carry] at ih ⊢ <;> omega

/-! ### What a sweep selects and emits -/

/-- Productions of the letters selected at parity `p`. -/
def emit (p : Bool) (u : List Sym) : List Sym := (sel p u).flatMap prod

@[simp] theorem emit_nil (p : Bool) : emit p [] = [] := by simp [emit]

theorem emit_cons2 (p : Bool) (x y : Sym) (t : List Sym) :
    emit p (x :: y :: t) = prod (if p then y else x) ++ emit p t := by
  simp [emit, sel_cons2]

theorem emit_single (p : Bool) (x : Sym) : emit p [x] = if p then [] else prod x := by
  cases p <;> simp [emit, sel]

theorem emit_pow (p : Bool) (x y : Sym) (n : Nat) (v : List Sym) :
    emit p (pow [x, y] n ++ v) = pow (prod (if p then y else x)) n ++ emit p v := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    simp only [pow, List.cons_append, List.nil_append, emit_cons2, ih, List.append_assoc]

theorem emit_sigma_false (X : List Bool) (v : List Sym) :
    emit false (sigma X ++ v) = tau X ++ emit false v := by
  induction X with
  | nil => simp [sigma, tau]
  | cons x X ih => cases x <;> simp [sigma, tau, emit_cons2, ih, prod]

theorem emit_sigma_true (X : List Bool) (v : List Sym) :
    emit true (sigma X ++ v) = emit true v := by
  induction X with
  | nil => simp [sigma]
  | cons x X ih => cases x <;> simp [sigma, emit_cons2, ih, prod]

/-- The second sweep turns a stream into its running sums, and leaves the
parity equal to the carry. -/
theorem emit_tau : ∀ (X : List Bool) (p : Bool) (v : List Sym),
    emit p (tau X ++ v) = sigma (pxor p X) ++ emit (carry p X) v
  | [], p, v => by simp [tau, sigma, pxor, carry]
  | false :: X, false, v => by
    simp [tau, sigma, pxor, carry, emit_cons2, emit_tau X false v, prod]
  | false :: X, true, v => by
    have h := emit_tau X true v
    have e : emit true (B :: D :: (tau X ++ v)) = prod D ++ emit true (tau X ++ v) := by
      simp [emit_cons2]
    simp [tau, sigma, pxor, carry, e, h, prod]
  | true :: X, false, v => by
    have h := emit_tau X true v
    have e : emit false (D :: B :: Z :: (tau X ++ v)) = prod D ++ emit true (tau X ++ v) := by
      simp [emit, sel, prod]
    simp [tau, sigma, pxor, carry, e, h, prod]
  | true :: X, true, v => by
    have h := emit_tau X false v
    have e : emit true (D :: B :: Z :: (tau X ++ v)) = prod B ++ emit false (tau X ++ v) := by
      simp [emit, sel, prod]
    simp [tau, sigma, pxor, carry, e, h, prod]

/-! ### The two forms of the word -/

/-- First form without its header `Q J`, followed by `v`. -/
def body1 (l r : Nat) (Xl Xr Y : List Bool) (v : List Sym) : List Sym :=
  sigma Xl ++ (Pl :: Z :: (pow [U, L] l ++ (gd :: gd ::
    (sigma Xr ++ (Pr :: Z :: (pow [R, Ee] r ++ (sigma Y ++ v)))))))

/-- Second form without its header `V V`, followed by `v`. -/
def body2 (l r : Nat) (Xl Xr Y : List Bool) (v : List Sym) : List Sym :=
  tau Xl ++ (Il :: Fl :: (pow [W, W] l ++ (gd :: gd ::
    (tau Xr ++ (Ir :: Fr :: (pow [T, T] r ++ (tau Y ++ v)))))))

def form1 (l r : Nat) (Xl Xr Y : List Bool) : List Sym := Q :: J :: body1 l r Xl Xr Y []
def form2 (l r : Nat) (Xl Xr Y : List Bool) : List Sym := V :: V :: body2 l r Xl Xr Y []

/-- The word that the loaded system starts from. -/
def target (l r : Nat) : List Sym :=
  hd :: (List.replicate (2 * l) ca ++ gd :: gd :: List.replicate (2 * r) cb)

theorem body1_append (l r : Nat) (Xl Xr Y : List Bool) (v w : List Sym) :
    body1 l r Xl Xr Y v ++ w = body1 l r Xl Xr Y (v ++ w) := by
  simp [body1, List.append_assoc]

theorem body2_append (l r : Nat) (Xl Xr Y : List Bool) (v w : List Sym) :
    body2 l r Xl Xr Y v ++ w = body2 l r Xl Xr Y (v ++ w) := by
  simp [body2, List.append_assoc]

theorem body1_length (l r : Nat) (Xl Xr Y : List Bool) (v : List Sym) :
    (body1 l r Xl Xr Y v).length =
      2 * Xl.length + 2 * Xr.length + 2 * Y.length + 2 * l + 2 * r + 6 + v.length := by
  simp [body1]; omega

theorem body1_all (l r : Nat) (Xl Xr Y : List Bool) (v : List Sym) (hv : v.all own = true) :
    (body1 l r Xl Xr Y v).all own = true := by
  simp [body1, List.all_append, sigma_all, pow_all, own, hv]

theorem body2_all (l r : Nat) (Xl Xr Y : List Bool) (v : List Sym) (hv : v.all own = true) :
    (body2 l r Xl Xr Y v).all own = true := by
  simp [body2, List.all_append, tau_all, pow_all, own, hv]

/-- The first sweep. -/
theorem emit_body1_false (l r : Nat) (Xl Xr Y : List Bool) (v : List Sym) :
    emit false (body1 l r Xl Xr Y v) = body2 l r Xl Xr Y (emit false v) := by
  simp [body1, body2, emit_sigma_false, emit_cons2, emit_pow, prod]

/-- The release sweep: only the second letters are selected. -/
theorem emit_body1_true (l r : Nat) (Xl Xr Y : List Bool) (v : List Sym) :
    emit true (body1 l r Xl Xr Y v) =
      pow [ca, ca] l ++ (gd :: gd :: (pow [cb, cb] r ++ emit true v)) := by
  simp [body1, emit_sigma_true, emit_cons2, emit_pow, prod]

/-- The second sweep: running sums in all three streams, and both counters
doubled and incremented by the carries. -/
theorem emit_body2 (l r : Nat) (Xl Xr Y : List Bool) (v : List Sym) :
    emit false (body2 l r Xl Xr Y v) =
      body1 ((carry false Xl).toNat + 2 * l)
        ((carry (carry false Xl) Xr).toNat + 2 * r)
        (pxor false Xl) (pxor (carry false Xl) Xr)
        (pxor (carry (carry false Xl) Xr) Y)
        (emit (carry (carry (carry false Xl) Xr) Y) v) := by
  simp only [body1, body2, emit_tau, emit_cons2, emit_pow, pow_add, ite_self,
    List.append_assoc]
  cases carry false Xl <;> cases carry false Xr <;> cases carry true Xr <;>
    simp [prod, pow, pow_double]

theorem body2_parity (l r : Nat) (Xl Xr Y : List Bool) :
    (body2 l r Xl Xr Y []).length % 2 =
      (carry (carry (carry false Xl) Xr) Y).toNat := by
  have h1 := tau_parity Xl false
  have h2 := tau_parity Xr (carry false Xl)
  have h3 := tau_parity Y (carry (carry false Xl) Xr)
  simp only [body2, List.length_append, List.length_cons, pow_length, List.length_nil] at *
  have b1 := Bool.toNat_le (carry false Xl)
  have b2 := Bool.toNat_le (carry (carry false Xl) Xr)
  simp only [Bool.toNat_false, Nat.add_zero] at h1
  omega

theorem tau_length_le (X : List Bool) : (tau X).length ≤ 3 * X.length := by
  induction X with
  | nil => simp [tau]
  | cons x X ih => cases x <;> simp [tau] <;> omega

theorem body2_length_le (l r : Nat) (Xl Xr Y : List Bool) (v : List Sym) :
    (body2 l r Xl Xr Y v).length ≤
      3 * (Xl.length + Xr.length + Y.length) + 2 * l + 2 * r + 6 + v.length := by
  have h1 := tau_length_le Xl
  have h2 := tau_length_le Xr
  have h3 := tau_length_le Y
  simp only [body2, List.length_append, List.length_cons, pow_length, List.length_nil]
  omega

theorem form1_length (l r : Nat) (Xl Xr Y : List Bool) :
    (form1 l r Xl Xr Y).length =
      2 * Xl.length + 2 * Xr.length + 2 * Y.length + 2 * l + 2 * r + 8 := by
  simp [form1, body1_length]

end TagLoader
