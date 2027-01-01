import TagLoader.Loader
/-!
# The loader theorem

`loader_run`: from the start word of `6N + 8` letters (`N = 2^k`) the loader
reaches the target word `hd ca^(2ℓ) gd gd cb^(2r)` in at most
`N (9N + 9) + 3N + 3(ℓ + r) + 4` deletions, and every letter whose production
is used is one of the twenty loader letters or the guard.
`loader_numbers` states it for given numbers `ℓ, r < 2^N`.
`loader_general` transfers it to any 2-tag system that contains the
twenty-one productions.
-/
namespace TagLoader

open Sym

theorem all_forall {u : List Sym} (h : u.all own = true) : ∀ x ∈ u, Own x :=
  fun x hx => (List.all_eq_true.mp h) x hx

/-- The first sweep: every pair gives its first letter. -/
theorem run_sweep1 (l r : Nat) (Xl Xr Y : List Bool) :
    Run prod Own (Xl.length + Xr.length + Y.length + l + r + 4)
      (form1 l r Xl Xr Y) (form2 l r Xl Xr Y) := by
  have hlen : (form1 l r Xl Xr Y).length % 2 = 0 := by
    rw [form1_length]; omega
  have hall : (form1 l r Xl Xr Y).all own = true := by
    show (own Q && (own J && (body1 l r Xl Xr Y []).all own)) = true
    rw [body1_all l r Xl Xr Y [] rfl]; rfl
  have h := Run.sweep prod Own (form1 l r Xl Xr Y) [] hlen (all_forall hall)
  have e : (sel false (form1 l r Xl Xr Y)).flatMap prod = form2 l r Xl Xr Y := by
    show emit false (form1 l r Xl Xr Y) = _
    simp [form1, form2, emit_cons2, emit_body1_false, prod]
  have en : (form1 l r Xl Xr Y).length / 2 = Xl.length + Xr.length + Y.length + l + r + 4 := by
    rw [form1_length]; omega
  rw [en] at h
  simpa [e] using h

/-- The streams and counters after one update. -/
def after (l r : Nat) (Xl Xr Y : List Bool) (v : List Sym) : List Sym :=
  body1 ((carry false Xl).toNat + 2 * l)
    ((carry (carry false Xl) Xr).toNat + 2 * r)
    (pxor false Xl) (pxor (carry false Xl) Xr)
    (pxor (carry (carry false Xl) Xr) Y) v

/-- The second sweep.  If the last carry is zero the first form returns with
new data.  If it is one the header loses its `Q`. -/
theorem run_sweep2 (l r : Nat) (Xl Xr Y : List Bool) :
    ∃ n, n ≤ 2 * (Xl.length + Xr.length + Y.length) + l + r + 5 ∧
      Run prod Own n (form2 l r Xl Xr Y)
        (if carry (carry (carry false Xl) Xr) Y then J :: after l r Xl Xr Y []
         else Q :: J :: after l r Xl Xr Y []) := by
  have hpar := body2_parity l r Xl Xr Y
  have first : Run prod Own 1 (form2 l r Xl Xr Y) (body2 l r Xl Xr Y [Q, J]) := by
    have h0 : Run prod Own 0 (body2 l r Xl Xr Y [] ++ prod V) (body2 l r Xl Xr Y [Q, J]) := by
      rw [body2_append]; exact Run.refl _
    exact Run.cons (a := V) (b := V) rfl h0
  cases he : carry (carry (carry false Xl) Xr) Y with
  | false =>
    rw [he] at hpar
    have hall := all_forall (body2_all l r Xl Xr Y [] rfl)
    have h := Run.sweep prod Own (body2 l r Xl Xr Y []) [Q, J] hpar hall
    rw [body2_append] at h
    have e : (sel false (body2 l r Xl Xr Y [])).flatMap prod = after l r Xl Xr Y [] := by
      show emit false (body2 l r Xl Xr Y []) = _
      rw [emit_body2, he]; rfl
    rw [e] at h
    have hb := body2_length_le l r Xl Xr Y []
    simp only [List.length_nil] at hb
    refine ⟨1 + (body2 l r Xl Xr Y []).length / 2, by omega, ?_⟩
    simpa using first.trans h
  | true =>
    rw [he] at hpar
    have hq : (body2 l r Xl Xr Y [Q]).length = (body2 l r Xl Xr Y []).length + 1 := by
      rw [← List.nil_append [Q], ← body2_append, List.length_append]; rfl
    have hlen : (body2 l r Xl Xr Y [Q]).length % 2 = 0 := by
      rw [hq]; simp at hpar; omega
    have hall := all_forall (body2_all l r Xl Xr Y [Q] rfl)
    have h := Run.sweep prod Own (body2 l r Xl Xr Y [Q]) [J] hlen hall
    rw [body2_append] at h
    have e : (sel false (body2 l r Xl Xr Y [Q])).flatMap prod = after l r Xl Xr Y [] := by
      show emit false (body2 l r Xl Xr Y [Q]) = _
      rw [emit_body2, he]; rfl
    rw [e] at h
    have hb := body2_length_le l r Xl Xr Y []
    simp only [List.length_nil] at hb
    refine ⟨1 + (body2 l r Xl Xr Y [Q]).length / 2, by rw [hq]; omega, ?_⟩
    simpa using first.trans h

/-- The release sweep: `J` and every second letter are selected. -/
theorem run_release (l r : Nat) (Xl Xr Y : List Bool) :
    ∃ n, n ≤ Xl.length + Xr.length + Y.length + l + r + 4 ∧
      Run prod Own n (J :: body1 l r Xl Xr Y []) (target l r) := by
  have hlen := body1_length l r Xl Xr Y []
  have hall := body1_all l r Xl Xr Y [] rfl
  have hemit := emit_body1_true l r Xl Xr Y [gd]
  rw [← List.nil_append [gd], ← body1_append] at hemit
  match hb : body1 l r Xl Xr Y [] with
  | [] => rw [hb] at hlen; simp at hlen
  | x :: tail =>
    rw [hb] at hlen hall hemit
    have hall' : ∀ y ∈ tail ++ [gd], Own y := by
      intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact all_forall hall y (List.mem_cons_of_mem _ h)
      · simp at h; subst h; rfl
    have hl : (tail ++ [gd]).length =
        2 * Xl.length + 2 * Xr.length + 2 * Y.length + 2 * l + 2 * r + 6 := by
      simp at hlen ⊢; omega
    have hev : (tail ++ [gd]).length % 2 = 0 := by rw [hl]; omega
    have h := Run.sweep prod Own (tail ++ [gd]) [hd] hev hall'
    have e : (sel false (tail ++ [gd])).flatMap prod =
        pow [ca, ca] l ++ (gd :: gd :: (pow [cb, cb] r ++ emit true [gd])) := hemit
    rw [e] at h
    have first : Run prod Own ((tail ++ [gd]).length / 2 + 1) (J :: x :: tail)
        ([hd] ++ (pow [ca, ca] l ++ (gd :: gd :: (pow [cb, cb] r ++ emit true [gd])))) :=
      Run.cons (a := J) (b := x) rfl (by simpa [prod, List.append_assoc] using h)
    refine ⟨(tail ++ [gd]).length / 2 + 1, by rw [hl]; omega, ?_⟩
    simpa [target, pow_pair_replicate, emit_single] using first

/-! ### The streams of the array -/

/-- The number with binary digits `c 0, …, c (j-1)`, most significant first. -/
def val (c : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => (c j).toNat + 2 * val c j

section array
variable (k : Nat) (c d : Nat → Bool)

/-- The three streams at time `s`. -/
def rowL (s : Nat) : List Bool := seg (arr (2 ^ k) c d s) 0 (2 ^ k)
def rowR (s : Nat) : List Bool := seg (arr (2 ^ k) c d s) (2 ^ k) (2 ^ k)
def rowY (s : Nat) : List Bool := seg (arr (2 ^ k) c d s) (2 * 2 ^ k) (2 ^ k)

/-- The word after `j` updates, at array time `s`. -/
def state (s j : Nat) : List Sym :=
  form1 (val c j) (val d j) (rowL k c d s) (rowR k c d s) (rowY k c d s)

/-- The start word: both counters empty and the three streams of time `4N - 1`. -/
def start : List Sym := state k c d (4 * 2 ^ k - 1) 0

theorem rows_step (s j : Nat) (hj : j < 2 ^ k) (hs : s + 1 = j + 4 * 2 ^ k) :
    carry false (rowL k c d s) = c j ∧ pxor false (rowL k c d s) = rowL k c d (s + 1) ∧
    carry (c j) (rowR k c d s) = d j ∧ pxor (c j) (rowR k c d s) = rowR k c d (s + 1) ∧
    carry (d j) (rowY k c d s) = decide (j + 1 = 2 ^ k) ∧
    pxor (d j) (rowY k c d s) = rowY k c d (s + 1) := by
  have hN : 0 < 2 ^ k := Nat.two_pow_pos k
  have hrec : ∀ i, i < 3 * 2 ^ k →
      arr (2 ^ k) c d (s + 1) (i + 1) = (arr (2 ^ k) c d (s + 1) i ^^ arr (2 ^ k) c d s (i + 1)) :=
    fun i hi => arr_rec hN c d s i hi
  have h1 := seg_pxor _ _ _ hrec (2 ^ k) 0 (by omega)
  have h2 := seg_pxor _ _ _ hrec (2 ^ k) (2 ^ k) (by omega)
  have h3 := seg_pxor _ _ _ hrec (2 ^ k) (2 * 2 ^ k) (by omega)
  have z := arr_zero (k := k) c d (s + 1)
  have f1 := deliver_first (k := k) c d j hj
  have f2 := deliver_second (k := k) c d j hj
  have f3 := deliver_third (k := k) c d j hj
  rw [← hs] at f1 f2 f3
  have e1 : 0 + 2 ^ k = 2 ^ k := by omega
  have e2 : 2 ^ k + 2 ^ k = 2 * 2 ^ k := by omega
  have e3 : 2 * 2 ^ k + 2 ^ k = 3 * 2 ^ k := by omega
  rw [z, e1, f1] at h1
  rw [f1, e2, f2] at h2
  rw [f2, e3, f3] at h3
  exact ⟨h1.2, h1.1, h2.2, h2.1, h3.2, h3.1⟩

/-- One update, two sweeps. -/
theorem update (s j : Nat) (hj : j < 2 ^ k) (hs : s + 1 = j + 4 * 2 ^ k) :
    ∃ n, n ≤ 9 * 2 ^ k + 9 + 2 * (val c j + val d j) ∧
      Run prod Own n (state k c d s j)
        (if decide (j + 1 = 2 ^ k) then
          J :: body1 (val c (j + 1)) (val d (j + 1))
            (rowL k c d (s + 1)) (rowR k c d (s + 1)) (rowY k c d (s + 1)) []
         else state k c d (s + 1) (j + 1)) := by
  obtain ⟨hc, hxl, hd', hxr, he, hy⟩ := rows_step k c d s j hj hs
  obtain ⟨n, hn, h2⟩ :=
    run_sweep2 (val c j) (val d j) (rowL k c d s) (rowR k c d s) (rowY k c d s)
  have h1 := run_sweep1 (val c j) (val d j) (rowL k c d s) (rowR k c d s) (rowY k c d s)
  simp only [after, hc, hxl, hd', hxr, he, hy] at h2
  have l1 : (rowL k c d s).length = 2 ^ k := seg_length _ _ _
  have l2 : (rowR k c d s).length = 2 ^ k := seg_length _ _ _
  have l3 : (rowY k c d s).length = 2 ^ k := seg_length _ _ _
  rw [l1, l2, l3] at hn h1
  exact ⟨_, by omega, h1.trans h2⟩

theorem val_double (j : Nat) : 2 * val c j ≤ val c (j + 1) := by
  simp [val]

theorem chain : ∀ j, j < 2 ^ k →
    ∃ n, n ≤ j * (9 * 2 ^ k + 9) + 2 * (val c j + val d j) ∧
      Run prod Own n (start k c d) (state k c d (4 * 2 ^ k - 1 + j) j)
  | 0, _ => ⟨0, by simp, Run.refl _⟩
  | j+1, hj => by
    have hN : 0 < 2 ^ k := Nat.two_pow_pos k
    obtain ⟨n, hn, h⟩ := chain j (by omega)
    obtain ⟨m, hm, u⟩ := update k c d (4 * 2 ^ k - 1 + j) j (by omega) (by omega)
    have ne : decide (j + 1 = 2 ^ k) = false := by simp; omega
    rw [ne] at u
    have e : 4 * 2 ^ k - 1 + j + 1 = 4 * 2 ^ k - 1 + (j + 1) := by omega
    rw [e] at u
    have v1 := val_double c j
    have v2 := val_double d j
    refine ⟨_, ?_, h.trans u⟩
    rw [Nat.succ_mul]
    omega

/-- **The loader.**  From the start word the system reaches the target word
with both counters loaded, within the stated number of deletions.  Every
selected letter is a loader letter or the guard. -/
theorem loader_run :
    ∃ n, n ≤ 2 ^ k * (9 * 2 ^ k + 9) + 3 * 2 ^ k + 3 * (val c (2 ^ k) + val d (2 ^ k)) + 4 ∧
      Run prod Own n (start k c d) (target (val c (2 ^ k)) (val d (2 ^ k))) := by
  have hN : 0 < 2 ^ k := Nat.two_pow_pos k
  obtain ⟨n, hn, h⟩ := chain k c d (2 ^ k - 1) (by omega)
  obtain ⟨m, hm, u⟩ :=
    update k c d (4 * 2 ^ k - 1 + (2 ^ k - 1)) (2 ^ k - 1) (by omega) (by omega)
  have e : 2 ^ k - 1 + 1 = 2 ^ k := by omega
  have v1 := val_double c (2 ^ k - 1)
  have v2 := val_double d (2 ^ k - 1)
  rw [e] at u v1 v2
  simp only [decide_true, ite_true] at u
  obtain ⟨q, hq, rel⟩ := run_release (val c (2 ^ k)) (val d (2 ^ k))
    (rowL k c d (4 * 2 ^ k - 1 + (2 ^ k - 1) + 1)) (rowR k c d (4 * 2 ^ k - 1 + (2 ^ k - 1) + 1))
    (rowY k c d (4 * 2 ^ k - 1 + (2 ^ k - 1) + 1))
  have l1 : (rowL k c d (4 * 2 ^ k - 1 + (2 ^ k - 1) + 1)).length = 2 ^ k := seg_length _ _ _
  have l2 : (rowR k c d (4 * 2 ^ k - 1 + (2 ^ k - 1) + 1)).length = 2 ^ k := seg_length _ _ _
  have l3 : (rowY k c d (4 * 2 ^ k - 1 + (2 ^ k - 1) + 1)).length = 2 ^ k := seg_length _ _ _
  rw [l1, l2, l3] at hq
  refine ⟨_, ?_, (h.trans u).trans rel⟩
  have em : 2 ^ k * (9 * 2 ^ k + 9) = (2 ^ k - 1) * (9 * 2 ^ k + 9) + (9 * 2 ^ k + 9) := by
    obtain ⟨p, hp⟩ : ∃ p, 2 ^ k = p + 1 := ⟨2 ^ k - 1, by omega⟩
    rw [hp, Nat.add_sub_cancel, Nat.succ_mul]
  rw [em]
  omega

/-- The start word has `6N + 8` letters. -/
theorem start_length : (start k c d).length = 6 * 2 ^ k + 8 := by
  simp [start, state, form1_length, rowL, rowR, rowY, val]; omega

end array

/-! ### Numbers instead of digit functions -/

/-- Digit `j` of `L` written with `N` binary digits, most significant first. -/
def digit (N L : Nat) (j : Nat) : Bool := decide ((L / 2 ^ (N - 1 - j)) % 2 = 1)

theorem val_digit (N L : Nat) : ∀ j, j ≤ N → val (digit N L) j = L / 2 ^ (N - j) % 2 ^ j
  | 0, _ => by simp [val, Nat.mod_one]
  | j+1, h => by
    have ih := val_digit N L j (by omega)
    have e : N - j = (N - 1 - j) + 1 := by omega
    have e' : N - (j + 1) = N - 1 - j := by omega
    rw [val, ih, e, e', digit]
    generalize N - 1 - j = m
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    generalize L / 2 ^ m = a
    have hb : (decide (a % 2 = 1)).toNat = a % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
    rw [hb, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mod_mul]

theorem val_digit_full (N L : Nat) (h : L < 2 ^ N) : val (digit N L) N = L := by
  rw [val_digit N L N (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt h]

/-- **The loader, for numbers.**  Any two numbers below `2^N`, `N = 2^k`, are
loaded from a word of `6N + 8` letters. -/
theorem loader_numbers (k L R : Nat) (hL : L < 2 ^ 2 ^ k) (hR : R < 2 ^ 2 ^ k) :
    ∃ n, n ≤ 2 ^ k * (9 * 2 ^ k + 9) + 3 * 2 ^ k + 3 * (L + R) + 4 ∧
      Run prod Own n (start k (digit (2 ^ k) L) (digit (2 ^ k) R)) (target L R) := by
  have h := loader_run k (digit (2 ^ k) L) (digit (2 ^ k) R)
  rwa [val_digit_full _ _ hL, val_digit_full _ _ hR] at h

/-- **The loader in any 2-tag system.**  Let `prod'` be a 2-tag system over an
alphabet `β` and let `φ` name twenty-four of its letters so that the twenty
loader productions and the guard production hold.  Then the image of the start
word reaches the image of the target word, and the run only uses productions
of images of loader letters and of the guard.  Nothing is assumed about the
other productions of `prod'`, nor about the productions of the head and the
two counter letters. -/
theorem loader_general {β : Type} (prod' : β → List β) (φ : Sym → β)
    (hφ : ∀ x, Own x → prod' (φ x) = (prod x).map φ)
    (k L R : Nat) (hL : L < 2 ^ 2 ^ k) (hR : R < 2 ^ 2 ^ k) :
    ∃ n, n ≤ 2 ^ k * (9 * 2 ^ k + 9) + 3 * 2 ^ k + 3 * (L + R) + 4 ∧
      Run prod' (fun y => ∃ x, Own x ∧ φ x = y) n
        ((start k (digit (2 ^ k) L) (digit (2 ^ k) R)).map φ) ((target L R).map φ) ∧
      iter prod' n ((start k (digit (2 ^ k) L) (digit (2 ^ k) R)).map φ) = (target L R).map φ := by
  obtain ⟨n, hn, h⟩ := loader_numbers k L R hL hR
  have h' := h.map φ hφ
  exact ⟨n, hn, h', h'.iter⟩

end TagLoader
