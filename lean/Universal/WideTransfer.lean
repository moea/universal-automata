/-
Transfer of pattern occurrence for the wider notion of simulation, in
which the blocks may be rectangles and the picture may move by a fixed
translation in every generation. Universal.Transfer, Universal.Obstruction
and Universal.HalfStep treat squares that do not move. Both the transfer
theorem and the dependence on the encoding hold for the wider notion,
because occurrence at an arbitrary translate does not see a translation
and the exclusion of false matches only uses the vertical period.
-/
import Universal.HalfStep
import Universal.Freezing
namespace CA.Wide
open CA.Transfer CA.HalfStep

variable {β T : Type}

/-- Different letters have different W × H blocks. -/
def RectInjective (W H : Int) (φ : T → Int → Int → β) : Prop :=
  ∀ s t, (∀ i j, 0 ≤ i → i < W → 0 ≤ j → j < H → φ s i j = φ t i j) → s = t

/-- F simulates B with W × H blocks and g > 0 steps for each generation,
after which the picture has moved by v. -/
structure Runs (F : Automaton β) (B : Automaton T) (W H : Int) (g : Nat) (v : Int × Int)
    (φ : T → Int → Int → β) : Prop where
  width : 0 < W
  height : 0 < H
  delay : 0 < g
  inj : RectInjective W H φ
  sim : ∀ c, shift v (iter F.step g (encRect W H φ c)) = encRect W H φ (B.step c)

/-- Intrinsic universality with rectangular blocks and translations. -/
def Universal (F : Automaton β) : Prop :=
  ∀ (n : Nat) (B : Automaton (Fin n)), ∃ W H g v φ, Runs F B W H g v φ

theorem encRect_square (W : Int) (φ : T → Int → Int → β) : encRect W W φ = enc W φ := rfl

theorem shift_zero (c : Config β) : shift (0,0) c = c := by
  funext x y
  show c (x+0) (y+0) = c x y
  rw [Int.add_zero, Int.add_zero]

/-- The notion with square blocks that do not move is a special case. -/
theorem _root_.CA.IntrinsicallyUniversal.wide {F : Automaton β} (h : IntrinsicallyUniversal F) :
    Universal F := by
  intro n B
  obtain ⟨W, g, φ, hW, hg, inj, sim⟩ := h n B
  exact ⟨W, W, g, (0,0), φ, hW, hW, hg, inj, fun c => by
    rw [shift_zero, encRect_square]; exact sim c⟩

/-- Any finite alphabet may replace Fin n. -/
theorem Universal.coded {F : Automaton β} (h : Universal F) (code : Coded T) (B : Automaton T) :
    ∃ W H g v φ, Runs F B W H g v φ := by
  obtain ⟨W, H, g, v, φ, r⟩ := h _ (recode code B)
  refine ⟨W, H, g, v, fun t => φ (code.enc t), r.width, r.height, r.delay, ?_, ?_⟩
  · intro s t e
    have := r.inj _ _ e
    rw [← code.dec_enc s, this, code.dec_enc]
  · intro c
    have e := r.sim (fun x y => code.enc (c x y))
    have k : (recode code B).step (fun x y => code.enc (c x y)) = fun x y => code.enc (B.step c x y) := by
      funext x y
      simp only [Automaton.step, recode, code.dec_enc]
    rw [k] at e
    exact e

/-- n times the translation v. -/
def times (n : Nat) (v : Int × Int) : Int × Int := (n * v.1, n * v.2)

theorem shift_shift (u v : Int × Int) (c : Config β) :
    shift u (shift v c) = shift (u.1 + v.1, u.2 + v.2) c := by
  funext x y
  show c (x + u.1 + v.1) (y + u.2 + v.2) = c (x + (u.1 + v.1)) (y + (u.2 + v.2))
  rw [Int.add_assoc, Int.add_assoc]

/-- After n generations the picture has moved by n v. -/
theorem Runs.rounds {F : Automaton β} {B : Automaton T} {W H : Int} {g : Nat} {v : Int × Int}
    {φ : T → Int → Int → β} (r : Runs F B W H g v φ) (n : Nat) (c : Config T) :
    shift (times n v) (iter F.step (g*n) (encRect W H φ c)) = encRect W H φ (iter B.step n c) := by
  induction n generalizing c with
  | zero =>
    have : times 0 v = (0,0) := by simp [times]
    rw [this, shift_zero]; rfl
  | succ n ih =>
    show _ = encRect W H φ (iter B.step n (B.step c))
    rw [← ih, ← r.sim, iter_shift, shift_shift, ← iter_add, Nat.mul_succ, Nat.add_comm g]
    congr 1
    simp [times, Int.add_mul]

/-- The same after u further steps. -/
theorem Runs.between {F : Automaton β} {B : Automaton T} {W H : Int} {g : Nat} {v : Int × Int}
    {φ : T → Int → Int → β} (r : Runs F B W H g v φ) (n u : Nat) (c : Config T) :
    shift (times n v) (iter F.step (g*n+u) (encRect W H φ c))
      = iter F.step u (encRect W H φ (iter B.step n c)) := by
  rw [iter_add, ← iter_shift, r.rounds]

theorem read_rect {W H : Int} (hW : 0 < W) (hH : 0 < H) (φ : T → Int → Int → β)
    {i j : Int} (hi : 0 ≤ i) (hi' : i < W) (hj : 0 ≤ j) (hj' : j < H)
    (c : Config T) (x k : Int) :
    encRect W H φ c (W*x+i) (H*k+j) = φ (c x k) i j := by
  simp only [encRect, Int.mul_add_ediv_left _ _ (show W ≠ 0 by omega),
    Int.mul_add_ediv_left _ _ (show H ≠ 0 by omega),
    Int.ediv_eq_zero_of_lt hi hi', Int.ediv_eq_zero_of_lt hj hj', Int.add_zero]
  rw [Int.add_comm (W*x), Int.add_comm (H*k), Int.add_mul_emod_self_left,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt hi hi', Int.emod_eq_of_lt hj hj']

/-- Two letters are distinguished at some cell of their blocks. -/
theorem RectInjective.differ {W H : Int} {φ : T → Int → Int → β} (inj : RectInjective W H φ)
    {s t : T} (ne : s ≠ t) : ∃ i j : Int, 0 ≤ i ∧ i < W ∧ 0 ≤ j ∧ j < H ∧ φ s i j ≠ φ t i j := by
  apply Classical.byContradiction
  intro bad
  exact ne (inj _ _ fun i j l r t b => Classical.byContradiction fun ne => bad ⟨i,j,l,r,t,b,ne⟩)

/-! ### Part 1. Transfer of a given pattern -/

variable {S : Type}

/-- One W × H block per letter in block row zero, over a fixed tiling. -/
def planeRect (W H : Int) (ψ : S → Int → Int → β) (τ : Int → Int → β) (a : Int → S) : Config β :=
  fun x y => if y / H = 0 then ψ (a (x / W)) (x % W) (y % H) else τ (x % W) (y % H)

theorem planeRect_eq (W H : Int) (φ : Sym S → Int → Int → β) (a : Int → S) :
    encRect W H φ (initial a) = planeRect W H (fun s => φ (.inl s)) (φ blank) a := by
  funext x y
  unfold encRect initial planeRect
  split <;> rfl

theorem initial_strip {W H : Int} (hH : 0 < H) (φ : Sym S → Int → Int → β) (a : Int → S) :
    StripPeriodic H H (encRect W H φ (initial a)) := by
  intro x y z hy hz same
  have y0 := ediv_ne_zero hH y hy
  have z0 := ediv_ne_zero hH z hz
  simp only [encRect, initial, y0, z0, ↓reduceIte, same]

/-- **Transfer for the wider notion.** The blocks are W × H rectangles, the
picture moves by v in every generation, and the four cells of the host
pattern have the vertical spacing H m. Everything is fixed before the row. -/
theorem transfer_pattern [DecidableEq S] {F : Automaton β} (universal : Universal F)
    (code : Coded S) (G : Line S) (l : List (Int × S)) :
    ∃ (W H : Int) (g m : Nat) (v : Int × Int) (ψ : S → Int → Int → β) (τ : Int → Int → β) (p q : β),
      0 < W ∧ 0 < H ∧ 0 < g ∧ 0 < m ∧ p ≠ q ∧ RectInjective W H ψ ∧
      (∀ s, ∃ i j, 0 ≤ i ∧ i < W ∧ 0 ≤ j ∧ j < H ∧ ψ s i j ≠ τ i j) ∧
      (∀ (a : Int → S) (k : Nat) (x i j : Int), 0 ≤ i → i < W → 0 ≤ j → j < H →
        iter F.step (g*k) (planeRect W H ψ τ a) (W*x+i + k*v.1) (j + k*v.2)
          = ψ (iter G.step k a x) i j) ∧
      TransfersUnder F (planeRect W H ψ τ) G.step (Present l) (· = stamps (H*m) p q) := by
  let e := Event.pattern l
  obtain ⟨W, H, g, v, φ, r⟩ := universal.coded (code.sum codedBool) (alarm G e)
  have hW := r.width
  have hH := r.height
  let R := Route.radius F.nbhd
  obtain ⟨i, j, hi, hi', hj, hj', ne⟩ := r.inj.differ (s := fire) (t := blank) (by intro h; cases h)
  obtain ⟨m, hm, lo, _⟩ := spacing hH R g
  refine ⟨W, H, g, m, v, fun s => φ (.inl s), φ blank, φ fire i j, φ blank i j,
    hW, hH, r.delay, hm, ne, ?_, fun s => r.inj.differ (by intro h; cases h), ?_, fun a => ?_⟩
  · intro s t eq
    have := r.inj (.inl s) (.inl t) eq
    cases this; rfl
  · intro a k x i j hi hi' hj hj'
    have read := read_rect hW hH φ hi hi' hj hj' (iter (alarm G e).step k (initial a)) x 0
    rw [Int.mul_zero, Int.zero_add, (orbit G e a k).1 x, ← r.rounds] at read
    rw [← planeRect_eq]
    exact read
  · rw [← planeRect_eq]
    constructor
    · rintro ⟨t, x, hit⟩
      obtain ⟨s, hs, first⟩ := least (P := fun s => e.holds (iter G.step s a) x = true)
        ⟨t, (Event.pattern_holds l _ x).2 hit⟩
      obtain ⟨onRay, beyond⟩ := ray G e a s x hs first m
      refine ⟨_, rfl, g*(s+(m+1)), W*x+i + (times (s+(m+1)) v).1, H+j + (times (s+(m+1)) v).2, ?_⟩
      have read := read_rect (β := β) hW hH φ hi hi' hj hj'
        (iter (alarm G e).step (s+(m+1)) (initial a)) x
      have back (X Y : Int) : iter F.step (g*(s+(m+1))) (encRect W H φ (initial a))
          (X + (times (s+(m+1)) v).1) (Y + (times (s+(m+1)) v).2)
          = encRect W H φ (iter (alarm G e).step (s+(m+1)) (initial a)) X Y :=
        congrFun (congrFun (r.rounds (s+(m+1)) (initial a)) X) Y
      unfold occursAt
      simp only [stamps, List.forall_mem_cons, Int.add_zero]
      rw [Int.add_right_comm _ _ (H*(m:Int)), Int.add_right_comm _ _ (H*(m:Int)+H*(m:Int)),
        Int.add_right_comm _ _ (H*(m:Int)+H*(m:Int)+H*(m:Int)), back, back, back, back]
      rw [show H+j+(H*m+H*m+H*m) = H*(1+(m:Int)+m+m)+j by simp [Int.mul_add]; omega,
          show H+j+(H*m+H*m) = H*(1+(m:Int)+m)+j by simp [Int.mul_add]; omega,
          show H+j+H*m = H*(1+(m:Int))+j by simp [Int.mul_add]; omega]
      exact ⟨by simpa using (read 1).trans (by rw [onRay 1 (by omega) (by omega)]),
        (read _).trans (by rw [onRay _ (by omega) (by omega)]),
        (read _).trans (by rw [beyond _ (by omega)]),
        (read _).trans (by rw [beyond _ (by omega)]), fun _ h => by cases h⟩
    · rintro ⟨_, rfl, t, X, Y, seen⟩
      apply Classical.byContradiction
      intro none
      have never : ¬Occurs G e a := by
        rintro ⟨t, x, h⟩
        exact none ⟨t, x, (Event.pattern_holds l _ x).1 h⟩
      let u := t % g
      have hu : u < g := Nat.mod_lt _ r.delay
      have hdu : H + 2*↑(R*u) ≤ H*m := by
        have := Nat.mul_le_mul_left R (show u ≤ g-1 by omega)
        simp only [CA.Transfer.height] at lo
        omega
      apply exclude (vertical_radius F) (initial_strip (W := W) hH φ (iter G.step (t/g) a)) u hdu
        ⟨m, rfl⟩ ne (X - (times (t/g) v).1) (Y - (times (t/g) v).2)
      rw [← quiet G e a never (t/g), ← r.between, Nat.div_add_mod]
      intro z hz
      show iter F.step t _ (X - (times (t/g) v).1 + z.1 + (times (t/g) v).1)
        (Y - (times (t/g) v).2 + z.2.1 + (times (t/g) v).2) = z.2.2
      rw [← seen z hz, show X - (times (t/g) v).1 + z.1 + (times (t/g) v).1 = X + z.1 by omega,
        show Y - (times (t/g) v).2 + z.2.1 + (times (t/g) v).2 = Y + z.2.1 by omega]

/-! ### Part 2. An encoding of Rule 54 that transfers neither 0101 nor 1001 -/

/-- **Dependence on the encoding for the wider notion.** -/
theorem not_transferred {F : Automaton β} (universal : Universal F) :
    ∃ (W H : Int) (g : Nat) (v : Int × Int) (φ : Bool → Int → Int → β),
      Runs F lines54 W H g v φ ∧
      ∀ P : Pattern β → Prop,
        ¬TransfersUnder F (fun a => encRect W H φ (columns a)) rule54 (Present word0101) P ∧
        ¬TransfersUnder F (fun a => encRect W H φ (columns a)) rule54 (Present word1001) P := by
  obtain ⟨W, H, g, v, φ, r⟩ := universal.coded codedSt halfStep
  have move (j : Nat) : encRect W H (fun b => φ (.inl b)) (columns (X (j+1)))
      = shift v (iter F.step g (encRect W H (fun b => φ (.inl b)) (columns (X j)))) := by
    have e := r.sim (letters (columns (X j)))
    rw [half_row] at e
    exact e.symm
  refine ⟨W, H, g*2, times 2 v, fun b => φ (.inl b),
    ⟨r.width, r.height, Nat.mul_pos r.delay (by decide), ?_, ?_⟩, fun P => ⟨?_, ?_⟩⟩
  · intro s t h
    exact Sum.inl.inj (r.inj _ _ h)
  · intro c
    have e := r.rounds 2 (letters c)
    show shift (times 2 v) (iter F.step (g*2) (encRect W H φ (letters c)))
      = encRect W H φ (letters (lines54.step c))
    rw [e]
    exact congrArg (encRect W H φ) (two_steps c)
  · apply obstruction F (fun a => encRect W H (fun b => φ (.inl b)) (columns a)) rule54
      (Present word0101) (a := X 1) (b := X 0) (move 0)
    · exact ⟨0, present0101⟩
    · rintro ⟨t, h⟩
      rw [orbit_row] at h
      exact absent0101 _ (by omega) h
  · apply obstruction F (fun a => encRect W H (fun b => φ (.inl b)) (columns a)) rule54
      (Present word1001) (a := X 2) (b := X 1) (move 1)
    · refine ⟨3, ?_⟩
      show Present word1001 (iter rule54 3 (X 2))
      rw [orbit_row]
      obtain ⟨x, h⟩ := present1001
      exact ⟨x, fun p hp => by rw [← h p hp]; exact X_congr rfl rfl⟩
    · rintro ⟨t, h⟩
      rw [orbit_row] at h
      exact absent1001 _ (by omega) h

#print axioms transfer_pattern
#print axioms not_transferred

end CA.Wide
