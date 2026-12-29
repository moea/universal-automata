import AlarmTarget

/-! Unrestricted spatial pattern occurrence in intrinsically universal
automata. Neither the time of the match nor its spatial phase is prescribed.
A bound on the host offsets controls propagation at intermediate ticks. -/
namespace CA.Weak.Alarm

variable {β : Type}

def Periodic (w : Int) (a : Config β) : Prop :=
  ∀ x y i j, x % w = i % w → y % w = j % w → a x y = a i j

def Outside (a b : Config β) : Prop :=
  ∃ n : Nat, ∀ x y : Int, x < -(n : Int) ∨ n < x ∨ y < -(n : Int) ∨ n < y → a x y = b x y

/-- A single block table and a single finite nonempty pattern work for
every instance. Only the entries on [0,w)² of the table are read by enc. -/
def Recognises {α : Type} (blank : α) (start : Instance → Int → α) (r : Rule) : Prop :=
  ∃ (w : Int) (φ : α → Int → Int → Bool) (l : List (Int × Int × Bool)),
    0 < w ∧ l ≠ [] ∧ Periodic w (enc w φ (fun _ _ => blank)) ∧
    (∀ z, Outside (enc w φ (seed blank (start z))) (enc w φ (fun _ _ => blank))) ∧
    ∀ z, z.halts ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ l,
      iter r.ca.step t (enc w φ (seed blank (start z))) (X+p.1) (Y+p.2.1) = p.2.2

/-- All the sites of a square, with the lower indices at the origin. -/
def pattern (N : Nat) (H : Config β) : List (Int × Int × β) :=
  (List.range N).flatMap fun i : Nat => (List.range N).map fun j : Nat => ((i : Int), (j : Int), H i j)

private def Square (N : Nat) (a : Config β) (X Y : Int) (H : Config β) : Prop :=
  ∀ i j : Int, 0 ≤ i → i < N → 0 ≤ j → j < N → a (X+i) (Y+j) = H i j

private theorem pattern_iff {N : Nat} {a H : Config β} {X Y : Int} :
    (∀ p ∈ pattern N H, a (X+p.1) (Y+p.2.1) = p.2.2) ↔ Square N a X Y H := by
  simp only [pattern, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range]
  constructor
  · intro h i j hi hi' hj hj'
    simpa only [Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj] using
      h i.toNat (by omega) j.toNat (by omega)
  · exact fun h i hi j hj => h i j (by omega) (by omega) (by omega) (by omega)

private theorem nonempty {N : Nat} (h : 0 < N) (H : Config β) : pattern N H ≠ [] := by
  have m : (0, 0, H 0 0) ∈ pattern N H := List.mem_flatMap.mpr
    ⟨0, List.mem_range.mpr h, List.mem_map.mpr ⟨0, List.mem_range.mpr h, rfl⟩⟩
  intro e
  simp [e] at m

/-- R bounds the sup norms of all offsets, including nonsymmetric neighbourhoods. -/
def Bounds (F : Automaton β) (R : Nat) : Prop :=
  ∀ p ∈ F.nbhd, p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R

theorem radius_bound (F : Automaton β) : Bounds F (Route.radius F.nbhd) := by
  intro p hp
  have := Route.radius_bound F.nbhd p hp
  have := Route.radius_pos F.nbhd
  omega

/-- After removing margins of Rg, the square contains two rows for each
residue modulo w. At least one of the two avoids the tape strip. -/
def side (w : Int) (g R : Nat) := 2*(R*g) + 2*w.toNat

/-- The observer for a specified simulation. The cost parameters determine
the square size, and the block table determines its periodic exterior. -/
def SquareAt {α : Type} (blank : α) (start : Instance → Int → α)
    (F : Automaton β) (R : Nat) (w : Int) (g : Nat)
    (φ : α → Int → Int → β) (H : Config β) : Prop :=
    let B := enc w φ (fun _ _ => blank)
    0 < w ∧ 0 < g ∧ Periodic w B ∧ Periodic w H ∧
    (∀ z, Outside (enc w φ (seed blank (start z))) B) ∧
    ∀ z, z.halts ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ pattern (side w g R) H,
      iter F.step t (enc w φ (seed blank (start z))) (X+p.1) (Y+p.2.1) = p.2.2

/-- One choice of costs, block table and alarm plane works for all inputs. -/
def SquareRecognises {α : Type} (blank : α) (start : Instance → Int → α)
    (F : Automaton β) (R : Nat) : Prop :=
  ∃ w g φ H, SquareAt blank start F R w g φ H

theorem SquareRecognises.binary {α : Type} {blank : α} {start : Instance → Int → α}
    {r : Rule} {R : Nat} (h : SquareRecognises blank start r.ca R) :
    Recognises blank start r := by
  obtain ⟨w, g, φ, H, hw, _, pb, _, support, iff⟩ := h
  exact ⟨w, φ, pattern (side w g R) H, hw, nonempty (by unfold side; omega) H, pb, support, iff⟩

variable {w : Int} {g R : Nat} {F : Automaton β}

private theorem periodic_enc {α : Type} (φ : α → Int → Int → β) (v : α) :
    Periodic w (enc w φ (fun _ _ => v)) := by
  intro x y i j hx hy
  simp only [enc, hx, hy]

private theorem add_mod {x i : Int} (h : x % w = i % w) (a : Int) :
    (x+a) % w = (i+a) % w := by
  rw [← Int.emod_add_emod x, h, Int.emod_add_emod]

private theorem periodic_iter {a : Config β} (p : Periodic w a) (F : Automaton β) (t : Nat) :
    Periodic w (iter F.step t a) := by
  induction t with
  | zero => exact p
  | succ t ih =>
    rw [iter_add]
    intro x y i j hx hy
    apply congrArg F.rule
    funext k
    exact ih _ _ _ _ (add_mod hx _) (add_mod hy _)

private def shift (X Y : Int) (a : Config β) : Config β := fun i j => a (X+i) (Y+j)

private theorem shift_iter (F : Automaton β) (X Y : Int) (a : Config β) (t : Nat) :
    iter F.step t (shift X Y a) = shift X Y (iter F.step t a) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iter_add, iter_add _ t 1 a, ih]
    funext x y
    simp only [iter, shift, Automaton.step, Int.add_assoc]

/-- A match at any phase forces a match on a smaller square d ticks later. -/
private theorem cone {a H : Config β} {N : Nat} {X Y : Int}
    (m : Square N a X Y H) (bound : Bounds F R) (d : Nat) :
    ∀ i j : Int, (R*d : Nat) ≤ i → i+(R*d : Nat) < N → (R*d : Nat) ≤ j → j+(R*d : Nat) < N →
      iter F.step d a (X+i) (Y+j) = iter F.step d H i j := by
  induction d with
  | zero => intro i j hi hi' hj hj'; exact m i j (by omega) (by omega) (by omega) (by omega)
  | succ d ih =>
    rw [iter_add, iter_add _ d 1 H, Nat.mul_succ]
    intro i j hi hi' hj hj'
    apply congrArg F.rule
    funext k
    obtain ⟨hx, hy⟩ := bound _ (List.get_mem F.nbhd k)
    simp only [Int.add_assoc]
    apply ih <;> omega

private theorem representative (hw : 0 < w) (g : Nat) (x : Int) :
    ∃ a : Int, g ≤ a ∧ a < g + w ∧ a % w = x % w := by
  refine ⟨(x-g)%w + g, ?_, ?_, ?_⟩
  · have := Int.emod_nonneg (x-g) (show w ≠ 0 by omega)
    omega
  · have := Int.emod_lt_of_pos (x-g) hw
    omega
  · rw [Int.emod_add_emod, Int.sub_add_cancel]

/-- One of two vertically adjacent copies of a residue lies outside the
disturbed strip, regardless of the unknown vertical offset. -/
private theorem outside_strip (hw : 0 < w) (g : Nat) (y Y : Int) :
    ∃ b : Int, g ≤ b ∧ b < g + 2*w ∧ b % w = y % w ∧ (Y+b < 0 ∨ w ≤ Y+b) := by
  obtain ⟨b, hb, hb', e⟩ := representative hw g y
  by_cases h : Y+b < 0 ∨ w ≤ Y+b
  · exact ⟨b, hb, by omega, e, h⟩
  · exact ⟨b+w, by omega, by omega, by rw [Int.add_emod_right, e], by omega⟩

private theorem round_up (hg : 0 < g) (t : Nat) :
    ∃ d k : Nat, d ≤ g ∧ t+d = g*k := by
  refine ⟨g - t%g, t/g+1, ?_, ?_⟩
  · omega
  · rw [Nat.mul_succ]
    have := Nat.div_add_mod t g
    have := Nat.mod_lt t hg
    omega

/-- If a match is present, advancing to the next sampled time forces the
entire periodic alarm phase to equal a shift of the periodic exterior. -/
private theorem coincidence (bound : Bounds F R) (hw : 0 < w) {B H a : Config β}
    (pb : Periodic w B) (ph : Periodic w H)
    {d : Nat} (hd : d ≤ g) {X Y : Int}
    (match₀ : Square (side w g R) a X Y H)
    (strip : ∀ x y, y < 0 ∨ w ≤ y → iter F.step d a x y = B x y) :
    iter F.step d H = shift X Y B := by
  funext i j
  obtain ⟨x, hx, hx', ex⟩ := representative hw (R*g) i
  obtain ⟨y, hy, hy', ey, outside⟩ := outside_strip hw (R*g) j Y
  have := Nat.mul_le_mul_left R hd
  have e := cone match₀ bound d x y (by omega) (by unfold side; omega)
    (by omega) (by unfold side; omega)
  have ex' : (X+x)%w = (X+i)%w := by rw [← Int.add_emod_emod X x, ex, Int.add_emod_emod]
  have ey' : (Y+y)%w = (Y+j)%w := by rw [← Int.add_emod_emod Y y, ey, Int.add_emod_emod]
  rw [← periodic_iter ph F d _ _ _ _ ex ey, ← e, strip _ _ outside, pb _ _ _ _ ex' ey']
  rfl

private theorem incompatible {B H : Config β}
    (fixed : iter F.step g B = B)
    (returns : iter F.step (g+g) H = H) (changes : iter F.step g H ≠ H)
    {d : Nat} (hd : d ≤ g) {X Y : Int}
    (e : iter F.step d H = shift X Y B) : False := by
  have p : iter F.step g (iter F.step d H) = iter F.step d H := by
    rw [e, shift_iter, fixed]
  have q := congrArg (iter F.step (g-d)) p
  rw [← iter_add, ← iter_add, ← iter_add, show d+(g+(g-d)) = g+g by omega,
      show d+(g-d) = g by omega, returns] at q
  exact changes q.symm

/-- The negative direction needs the strip invariant only at multiples
of g. Intermediate times and arbitrary translates are both covered. -/
private theorem exclude (bound : Bounds F R) (hw : 0 < w) (hg : 0 < g) {B H a : Config β}
    (pb : Periodic w B) (ph : Periodic w H)
    (fixed : iter F.step g B = B)
    (returns : iter F.step (g+g) H = H) (changes : iter F.step g H ≠ H)
    (strip : ∀ (k : Nat) (x y : Int), y < 0 ∨ w ≤ y → iter F.step (g*k) a x y = B x y)
    {t : Nat} {X Y : Int} (m : Square (side w g R) (iter F.step t a) X Y H) : False := by
  obtain ⟨d, k, hd, e⟩ := round_up hg t
  apply incompatible fixed returns changes hd (X := X) (Y := Y)
  apply coincidence bound hw pb ph hd m
  rw [← iter_add, e]
  exact strip k

variable {α : Type}

private theorem sampled {A : Automaton α} {φ : α → Int → Int → β}
    (sim : ∀ a, iter F.step g (enc w φ a) = enc w φ (A.step a))
    (a : Config α) (n : Nat) :
    iter F.step (g*n) (enc w φ a) = enc w φ (iter A.step n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, iter_add, ih, sim, iter_add A.step]
    rfl

private theorem distinct {φ : α → Int → Int → β} (inj : BlockInjective w φ)
    {u v : α} (ne : u ≠ v) :
    enc w φ (fun _ _ => u) ≠ enc w φ (fun _ _ => v) := by
  intro e
  apply ne
  apply inj
  intro x y hx hx' hy hy'
  simpa only [enc, Int.emod_eq_of_lt hx hx', Int.emod_eq_of_lt hy hy'] using
    congrFun (congrFun e x) y

private theorem far (hw : 0 < w) {y : Int} (h : y < 0 ∨ w ≤ y) : y / w ≠ 0 := by
  rcases h with h | h
  · have := Int.ediv_lt_of_lt_mul hw (b := 0) (a := y) (by simpa)
    omega
  · have := Int.le_ediv_of_mul_le hw (a := 1) (b := y) (by simpa)
    omega

private theorem exterior (hw : 0 < w) (φ : α → Int → Int → β)
    {a : Int → α} {blank : α} {n : Nat}
    (support : ∀ x, x < -(n:Int) ∨ (n:Int) < x → a x = blank) :
    Outside (enc w φ (seed blank a)) (enc w φ (fun _ _ => blank)) := by
  let N := ((n : Int)+1)*w
  have hn : N = (n:Int)*w + w := by simp [N, Int.add_mul]
  have bound : w ≤ N := by
    have := Int.mul_nonneg (show 0 ≤ (n : Int) by omega) (show 0 ≤ w by omega)
    omega
  refine ⟨N.toNat, ?_⟩
  intro x y h
  have e : seed blank a (x/w) (y/w) = blank := by
    unfold seed
    split
    next hy =>
      apply support
      rcases h with h | h | h | h
      · left
        apply Int.ediv_lt_of_lt_mul hw
        rw [Int.neg_mul]
        omega
      · have p := Int.le_ediv_of_mul_le hw (a := (n:Int)+1) (b := x) (by change N ≤ x; omega)
        omega
      · exact False.elim (far hw (y := y) (by omega) hy)
      · exact False.elim (far hw (y := y) (by omega) hy)
    · rfl
  simp only [enc, e]

/-- An aligned alarm square in the target yields a full host pattern.
A target square of the same side is more than sufficient. -/
private theorem expand (hw : 0 < w) (φ : α → Int → Int → β)
    {a : Config α} {v : α} {X : Int} {N : Nat}
    (s : ∀ i j : Int, 0 ≤ i → i < N → 0 ≤ j → j < N → a (X+i) j = v) :
    Square N (enc w φ a) (w*X) 0 (enc w φ (fun _ _ => v)) := by
  intro i j hi hi' hj hj'
  have e := s (i/w) (j/w) (Int.ediv_nonneg hi (by omega))
    (by have := Int.ediv_le_self w hi; omega) (Int.ediv_nonneg hj (by omega))
    (by have := Int.ediv_le_self w hj; omega)
  simp only [enc, Int.zero_add, Int.mul_add_ediv_left X i (show w ≠ 0 by omega), e]
  rw [Int.add_comm (w*X), Int.add_mul_emod_self_left]

open Target

/-- Use the very block code witnessing the simulation. Ordinary symbols
supply the input table, and the first alarm colour supplies the square. -/
theorem transferSquareAt {f : α → α → α → α} {blank : α} {trigger : α → Bool}
    {start : Instance → Int → α}
    (quiet : f blank blank blank = blank) (safe : trigger blank = false)
    (support : ∀ z, ∃ n : Nat, ∀ x, x < -(n:Int) ∨ (n:Int) < x → start z x = blank)
    (stop : ∀ z : Instance, z.halts ↔
      ∃ t x, trigger (iter (row f) t (start z) x) = true)
    (once : ∀ z t x, trigger (iter (row f) t (start z) x) = true →
      ∀ k y, trigger (iter (row f) (t+k+1) (start z) y) = false)
    {φ : Cell α → Int → Int → β} (hw : 0 < w) (hg : 0 < g) (inj : BlockInjective w φ)
    (sim : ∀ a, iter F.step g (enc w φ a) = enc w φ ((machine f trigger).step a))
    (bound : Bounds F R) :
    SquareAt blank start F R w g (fun v => φ (.inl v)) (enc w φ (light false)) := by
  let ψ := fun v => φ (.inl v)
  let B := enc w φ (lift (fun _ _ => blank))
  let H := enc w φ (light false)
  have pb : Periodic w B := periodic_enc φ (.inl blank)
  have ph : Periodic w H := periodic_enc φ (.inr false)
  refine ⟨hw, hg, pb, ph, ?_, ?_⟩
  · intro z
    obtain ⟨_, bound⟩ := support z
    exact exterior hw ψ bound
  intro z
  let a := lift (seed blank (start z))
  have sample := sampled sim a
  constructor
  · intro halt
    obtain ⟨t, X, sq⟩ := square quiet safe (start z) ((stop z).mp halt) (once z) (side w g R)
    refine ⟨g*t, w*X, 0, pattern_iff.mpr ?_⟩
    change Square _ (iter F.step (g*t) (enc w φ a)) _ _ _
    rw [sample]
    exact expand hw φ sq
  · rintro ⟨t, X, Y, m⟩
    apply Classical.byContradiction
    intro nh
    have no : ∀ t x, trigger (iter (row f) t (start z) x) ≠ true :=
      fun t x e => nh ((stop z).mpr ⟨t, x, e⟩)
    have fixed : iter F.step g B = B := by
      unfold B
      rw [sim, quiescent quiet safe]
    have returns : iter F.step (g+g) H = H := by
      unfold H
      rw [iter_add, sim, Target.flip, sim, Target.flip]
      rfl
    have changes : iter F.step g H ≠ H := by
      unfold H
      rw [sim, Target.flip]
      exact distinct inj (u := Sum.inr true) (v := Sum.inr false) (by simp)
    apply exclude bound hw hg pb ph fixed returns changes (a := enc w φ a) _ (pattern_iff.mp m)
    intro k x y hy
    rw [sample]
    have e := confined quiet safe (start z) no k (x/w) (y/w) (far hw hy)
    change φ (iter (machine f trigger).step k (lift (seed blank (start z))) (x/w) (y/w))
      (x%w) (y%w) = φ (.inl blank) (x%w) (y%w)
    rw [e]

/-- Transfer a one-time row signal to an unrestricted, fixed-pattern
observer. The target alphabet is the given alphabet plus two alarm colours.
The host's starting block table uses just the ordinary symbols. -/
theorem transferSquare {f : α → α → α → α} {blank : α} {trigger : α → Bool}
    {start : Instance → Int → α}
    (c : Coded α) (quiet : f blank blank blank = blank) (safe : trigger blank = false)
    (support : ∀ z, ∃ n : Nat, ∀ x, x < -(n:Int) ∨ (n:Int) < x → start z x = blank)
    (stop : ∀ z : Instance, z.halts ↔
      ∃ t x, trigger (iter (row f) t (start z) x) = true)
    (once : ∀ z t x, trigger (iter (row f) t (start z) x) = true →
      ∀ k y, trigger (iter (row f) (t+k+1) (start z) y) = false)
    (h : IntrinsicallyUniversal F) (bound : Bounds F R) :
    SquareRecognises blank start F R := by
  have runs := (alphabet c).runs (localRule f trigger)
  obtain ⟨w, g, φ, hw, hg, inj, sim⟩ := Sim.trans (h _ _) runs.sim
  exact ⟨w, g, _, _, transferSquareAt quiet safe support stop once hw hg inj sim bound⟩

/-- Specialization to binary von Neumann rules and a fixed finite list. -/
theorem transfer {f : α → α → α → α} {blank : α} {trigger : α → Bool}
    {start : Instance → Int → α}
    (c : Coded α) (quiet : f blank blank blank = blank) (safe : trigger blank = false)
    (support : ∀ z, ∃ n : Nat, ∀ x, x < -(n:Int) ∨ (n:Int) < x → start z x = blank)
    (stop : ∀ z : Instance, z.halts ↔
      ∃ t x, trigger (iter (row f) t (start z) x) = true)
    (once : ∀ z t x, trigger (iter (row f) t (start z) x) = true →
      ∀ k y, trigger (iter (row f) (t+k+1) (start z) y) = false)
    {r : Rule} (h : IntrinsicallyUniversal r.ca) : Recognises blank start r :=
  (transferSquare c quiet safe support stop once h (radius_bound _)).binary

end CA.Weak.Alarm
