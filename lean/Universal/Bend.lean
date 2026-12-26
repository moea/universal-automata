/-
Section 8 of the paper: in a rule with birth in case 2a and with 3 live neighbours, and death in case 2a, wires of a still pattern are straight and endless,
and (if also B0 and B1 are off) separate pieces never influence one another.
-/
import Universal.Rules
namespace CA

theorem Rule.step_eq (r : Rule) (c : Config Bool) (a b : Int) :
    r.ca.step c a b = r.next (c a b) (c a (b - 1)) (c (a + 1) b) (c a (b + 1)) (c (a - 1) b) := by
  show r.next (c (a + 0) (b + 0)) (c (a + 0) (b + -1)) (c (a + 1) (b + 0)) (c (a + 0) (b + 1)) (c (a + -1) (b + 0)) = _
  simp only [Int.add_zero, Int.sub_eq_add_neg]

/-- The set K of the paper: live cells, and holes (dead cells with four live neighbours). -/
def Solid (c : Config Bool) (a b : Int) : Prop :=
  c a b = true ∨ (c a (b - 1) = true ∧ c (a + 1) b = true ∧ c a (b + 1) = true ∧ c (a - 1) b = true)

/-- The three table entries used. -/
structure Corner (r : Rule) : Prop where
  b2a : r.born 2 = true
  b3 : r.born 4 = true
  s2a : r.surv 2 = false

section local_facts
variable {r : Rule} {c : Config Bool} (hr : Corner r) (still : r.ca.step c = c)
include hr still

/-- Corners fill in: a cell with a solid neighbour in its row and one in its column is solid. s and t are 1 or -1. -/
theorem fill (a b s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h : Solid c (a + s) b) (v : Solid c a (b + t)) : Solid c a b := by
  have e := congrFun (congrFun still a) b
  rw [r.step_eq] at e
  obtain ⟨b2a, b3, s2a⟩ := hr
  unfold Solid at *
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    simp only [Int.sub_eq_add_neg, Int.add_neg_cancel_right, Int.neg_add_cancel_right] at * <;>
    cases h0 : c a b <;> cases h1 : c a (b + -1) <;> cases h2 : c (a + 1) b <;> cases h3 : c a (b + 1) <;> cases h4 : c (a + -1) b <;>
    simp_all [Rule.next, cls]

/-- Corners wear away: a solid cell cannot be the corner of a solid square whose four outer neighbours along the two sides are not solid. -/
theorem noCorner (a b s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h0 : Solid c a b) (h1 : Solid c (a - s) b) (h2 : Solid c a (b - t))
    (n1 : ¬ Solid c (a + s) b) (n2 : ¬ Solid c (a + s) (b - t)) (n3 : ¬ Solid c a (b + t)) (n4 : ¬ Solid c (a - s) (b + t)) : False := by
  have e := congrFun (congrFun still a) b
  rw [r.step_eq] at e
  obtain ⟨b2a, b3, s2a⟩ := hr
  unfold Solid at *
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    simp only [Int.sub_eq_add_neg, Int.neg_neg, Int.add_neg_cancel_right, Int.neg_add_cancel_right] at * <;>
    cases k0 : c a b <;> cases k1 : c a (b + -1) <;> cases k2 : c (a + 1) b <;> cases k3 : c a (b + 1) <;> cases k4 : c (a + -1) b <;>
    simp_all [Rule.next, cls]
end local_facts

/-- The geometric heart, on a quarter plane: a region that fills its corners and has no convex corner, and contains the first 2 × 2 square, contains two whole rows or two whole columns. -/
theorem quarter (Y : Nat → Nat → Prop)
    (f1 : ∀ n m, Y (n + 1) m → Y n (m + 1) → Y (n + 1) (m + 1))
    (f2 : ∀ n m, Y n m → Y (n + 1) (m + 1) → Y (n + 1) m)
    (f3 : ∀ n m, Y n m → Y (n + 1) (m + 1) → Y n (m + 1))
    (nc : ∀ n m, Y (n + 1) (m + 1) → Y n (m + 1) → Y (n + 1) m → ¬ Y (n + 2) (m + 1) → ¬ Y (n + 2) m → ¬ Y (n + 1) (m + 2) → ¬ Y n (m + 2) → False)
    (h00 : Y 0 0) (h10 : Y 1 0) (h01 : Y 0 1) (h11 : Y 1 1) :
    (∀ n, Y n 0 ∧ Y n 1) ∨ (∀ m, Y 0 m ∧ Y 1 m) := by
  apply Classical.byContradiction
  intro hno
  rw [not_or] at hno
  obtain ⟨hH, hV⟩ := hno
  -- a row that is not whole stops somewhere
  have stop : ∀ P : Nat → Prop, P 0 → P 1 → ¬ (∀ n, P n) → ∃ N, (∀ n, n ≤ N + 1 → P n) ∧ ¬ P (N + 2) := by
    intro P p0 p1 hn
    apply Classical.byContradiction
    intro hc
    apply hn
    have all : ∀ N, ∀ n, n ≤ N + 1 → P n := by
      intro N
      induction N with
      | zero => intro n hn; match n, hn with
        | 0, _ => exact p0
        | 1, _ => exact p1
      | succ N ih => intro n hn
                     by_cases h : n ≤ N + 1
                     · exact ih n h
                     · have : n = N + 2 := by omega
                       subst this
                       exact Classical.byContradiction fun q => hc ⟨N, ih, q⟩
    intro n; exact all n n (by omega)
  obtain ⟨N, hN, hN'⟩ := stop (fun n => Y n 0 ∧ Y n 1) ⟨h00, h01⟩ ⟨h10, h11⟩ hH
  obtain ⟨M, hM, hM'⟩ := stop (fun m => Y 0 m ∧ Y 1 m) ⟨h00, h10⟩ ⟨h01, h11⟩ hV
  have rect : ∀ m, m ≤ M + 1 → ∀ n, n ≤ N + 1 → Y n m := by
    intro m
    induction m with
    | zero => intro _ n hn; exact (hN n hn).1
    | succ m ih => intro hm n
                   induction n with
                   | zero => intro _; exact (hM (m + 1) hm).1
                   | succ n jh => intro hn; exact f1 n m (ih (by omega) (n + 1) hn) (jh (by omega))
  have right : ∀ m, m ≤ M + 1 → ¬ Y (N + 2) m := by
    intro m
    induction m with
    | zero => intro _ h; exact hN' ⟨h, f1 (N + 1) 0 h (rect 1 (by omega) (N + 1) (by omega))⟩
    | succ m ih => intro hm h; exact ih (by omega) (f2 (N + 1) m (rect m (by omega) (N + 1) (by omega)) h)
  have below : ∀ n, n ≤ N + 1 → ¬ Y n (M + 2) := by
    intro n
    induction n with
    | zero => intro _ h; exact hM' ⟨h, f1 0 (M + 1) (rect (M + 1) (by omega) 1 (by omega)) h⟩
    | succ n ih => intro hn h; exact ih (by omega) (f3 n (M + 1) (rect (M + 1) (by omega) n (by omega)) h)
  exact nc N M (rect _ (by omega) _ (by omega)) (rect _ (by omega) _ (by omega)) (rect _ (by omega) _ (by omega))
    (right _ (by omega)) (right _ (by omega)) (below _ (by omega)) (below _ (by omega))

section global_facts
variable {r : Rule} {c : Config Bool} (hr : Corner r) (still : r.ca.step c = c)
include hr still

/-- One quadrant, seen from the corner (x, y) of a solid square, in the directions s and t. -/
theorem quadrant (x y s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h00 : Solid c x y) (h10 : Solid c (x + s) y) (h01 : Solid c x (y + t)) (h11 : Solid c (x + s) (y + t)) :
    (∀ n : Nat, Solid c (x + s * n) y ∧ Solid c (x + s * n) (y + t)) ∨ (∀ m : Nat, Solid c x (y + t * m) ∧ Solid c (x + s) (y + t * m)) := by
  have hs' : -s = 1 ∨ -s = -1 := by omega
  have ht' : -t = 1 ∨ -t = -1 := by omega
  have ex : ∀ n : Nat, x + s * ((n + 1 : Nat) : Int) = x + s * n + s := by intro n; rw [Int.natCast_add, Int.mul_add]; simp [Int.add_assoc]
  have ey : ∀ n : Nat, y + t * ((n + 1 : Nat) : Int) = y + t * n + t := by intro n; rw [Int.natCast_add, Int.mul_add]; simp [Int.add_assoc]
  have q := quarter (fun n m => Solid c (x + s * n) (y + t * m)) ?_ ?_ ?_ ?_ (by simpa using h00) (by simpa using h10) (by simpa using h01) (by simpa using h11)
  · simpa using q
  · intro n m h v
    simp only [ex, ey] at *
    exact fill hr still _ _ (-s) (-t) hs' ht' (by simpa [Int.add_neg_cancel_right] using v) (by simpa [Int.add_neg_cancel_right] using h)
  · intro n m h v
    simp only [ex, ey] at *
    exact fill hr still _ _ (-s) t hs' ht (by simpa [Int.add_neg_cancel_right] using h) v
  · intro n m h v
    simp only [ex, ey] at *
    exact fill hr still _ _ s (-t) hs ht' v (by simpa [Int.add_neg_cancel_right] using h)
  · intro n m a1 a2 a3 b1 b2 b3 b4
    have ex2 : x + s * ((n + 2 : Nat) : Int) = x + s * n + s + s := by rw [ex (n + 1), ex n]
    have ey2 : y + t * ((m + 2 : Nat) : Int) = y + t * m + t + t := by rw [ey (m + 1), ey m]
    simp only [ex2, ey2] at b1 b2 b3 b4
    simp only [ex, ey] at a1 a2 a3 b1 b3
    exact noCorner hr still _ _ s t hs ht a1 (by simpa using a2) (by simpa using a3) b1 (by simpa using b2) b3 (by simpa using b4)

/-- A solid 2 × 2 square lies in two whole solid rows or in two whole solid columns. -/
theorem square_extends (x y : Int) (h00 : Solid c x y) (h10 : Solid c (x + 1) y) (h01 : Solid c x (y + 1)) (h11 : Solid c (x + 1) (y + 1)) :
    (∀ i, Solid c i y ∧ Solid c i (y + 1)) ∨ (∀ j, Solid c x j ∧ Solid c (x + 1) j) := by
  have pp := quadrant hr still x y 1 1 (by omega) (by omega) h00 h10 h01 h11
  have mp := quadrant hr still (x + 1) y (-1) 1 (by omega) (by omega) h10 (by simpa [Int.add_neg_cancel_right] using h00) h11 (by simpa [Int.add_neg_cancel_right] using h01)
  have pm := quadrant hr still x (y + 1) 1 (-1) (by omega) (by omega) h01 h11 (by simpa [Int.add_neg_cancel_right] using h00) (by simpa [Int.add_neg_cancel_right] using h10)
  have mm := quadrant hr still (x + 1) (y + 1) (-1) (-1) (by omega) (by omega) h11 (by simpa [Int.add_neg_cancel_right] using h01) (by simpa [Int.add_neg_cancel_right] using h10) (by simpa [Int.add_neg_cancel_right] using h00)
  simp only [Int.add_neg_cancel_right] at mp pm mm
  have rowsOf : (∀ n : Nat, Solid c (x + 1 * n) y ∧ Solid c (x + 1 * n) (y + 1)) → (∀ n : Nat, Solid c (x + 1 + -1 * n) y ∧ Solid c (x + 1 + -1 * n) (y + 1)) →
      ∀ i, Solid c i y ∧ Solid c i (y + 1) := by
    intro p m i
    by_cases h : x ≤ i
    · have := p (i - x).toNat; rwa [show x + 1 * (((i - x).toNat : Nat) : Int) = i by omega] at this
    · have := m (x + 1 - i).toNat; rwa [show x + 1 + -1 * (((x + 1 - i).toNat : Nat) : Int) = i by omega] at this
  have colsOf : (∀ n : Nat, Solid c x (y + 1 * n) ∧ Solid c (x + 1) (y + 1 * n)) → (∀ n : Nat, Solid c x (y + 1 + -1 * n) ∧ Solid c (x + 1) (y + 1 + -1 * n)) →
      ∀ j, Solid c x j ∧ Solid c (x + 1) j := by
    intro p m j
    by_cases h : y ≤ j
    · have := p (j - y).toNat; rwa [show y + 1 * (((j - y).toNat : Nat) : Int) = j by omega] at this
    · have := m (y + 1 - j).toNat; rwa [show y + 1 + -1 * (((y + 1 - j).toNat : Nat) : Int) = j by omega] at this
  have sw : ∀ {P Q : Nat → Prop}, (∀ n, P n ∧ Q n) → ∀ n, Q n ∧ P n := fun h n => ⟨(h n).2, (h n).1⟩
  rcases pp with a | a
  · rcases mp with b | b
    · exact Or.inl (rowsOf a b)
    · rcases mm with d | d
      · exact Or.inl (rowsOf a (sw d))
      · exact Or.inr (colsOf (sw b) (sw d))
  · rcases pm with b | b
    · rcases mm with d | d
      · exact Or.inl (rowsOf (sw b) (sw d))
      · exact Or.inr (colsOf a (sw d))
    · exact Or.inr (colsOf a b)

/-- If a row is solid and a neighbouring row has one solid cell, that row is solid too. -/
theorem next_row (y t : Int) (ht : t = 1 ∨ t = -1) (full : ∀ i, Solid c i y) (i₀ : Int) (h : Solid c i₀ (y + t)) : ∀ i, Solid c i (y + t) := by
  have ht' : -t = 1 ∨ -t = -1 := by omega
  have up : ∀ n : Nat, Solid c (i₀ + n) (y + t) := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih => exact fill hr still _ _ (-1) (-t) (by omega) ht' (by rwa [show i₀ + ((n + 1 : Nat) : Int) + -1 = i₀ + n by omega]) (by simpa [Int.add_neg_cancel_right] using full _)
  have down : ∀ n : Nat, Solid c (i₀ - n) (y + t) := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih => exact fill hr still _ _ 1 (-t) (by omega) ht' (by rwa [show i₀ - ((n + 1 : Nat) : Int) + 1 = i₀ - n by omega]) (by simpa [Int.add_neg_cancel_right] using full _)
  intro i
  by_cases k : i₀ ≤ i
  · have := up (i - i₀).toNat; rwa [show i₀ + (((i - i₀).toNat : Nat) : Int) = i by omega] at this
  · have := down (i₀ - i).toNat; rwa [show i₀ - (((i₀ - i).toNat : Nat) : Int) = i by omega] at this

theorem next_col (x s : Int) (hs : s = 1 ∨ s = -1) (full : ∀ j, Solid c x j) (j₀ : Int) (h : Solid c (x + s) j₀) : ∀ j, Solid c (x + s) j := by
  have hs' : -s = 1 ∨ -s = -1 := by omega
  have up : ∀ n : Nat, Solid c (x + s) (j₀ + n) := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih => exact fill hr still _ _ (-s) (-1) hs' (by omega) (by simpa [Int.add_neg_cancel_right] using full _) (by rwa [show j₀ + ((n + 1 : Nat) : Int) + -1 = j₀ + n by omega])
  have down : ∀ n : Nat, Solid c (x + s) (j₀ - n) := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih => exact fill hr still _ _ (-s) 1 hs' (by omega) (by simpa [Int.add_neg_cancel_right] using full _) (by rwa [show j₀ - ((n + 1 : Nat) : Int) + 1 = j₀ - n by omega])
  intro j
  by_cases k : j₀ ≤ j
  · have := up (j - j₀).toNat; rwa [show j₀ + (((j - j₀).toNat : Nat) : Int) = j by omega] at this
  · have := down (j₀ - j).toNat; rwa [show j₀ - (((j₀ - j).toNat : Nat) : Int) = j by omega] at this
end global_facts

/-- The connected piece of K that contains (x, y): cells reached from it by steps between neighbours, inside K. -/
inductive Piece (c : Config Bool) (x y : Int) : Int → Int → Prop
  | start : Solid c x y → Piece c x y x y
  | hstep {a b : Int} (s : Int) : s = 1 ∨ s = -1 → Piece c x y a b → Solid c (a + s) b → Piece c x y (a + s) b
  | vstep {a b : Int} (t : Int) : t = 1 ∨ t = -1 → Piece c x y a b → Solid c a (b + t) → Piece c x y a (b + t)

/-- **Wires cannot bend, branch or end.** In a still pattern, a piece that contains a 2 × 2 square consists of whole rows, or consists of whole columns:
an endless straight band, a half-plane or the whole plane. -/
theorem wires_are_straight {r : Rule} {c : Config Bool} (hr : Corner r) (still : r.ca.step c = c) (x y : Int)
    (h00 : Solid c x y) (h10 : Solid c (x + 1) y) (h01 : Solid c x (y + 1)) (h11 : Solid c (x + 1) (y + 1)) :
    (∀ a b, Piece c x y a b → ∀ i, Piece c x y i b) ∨ (∀ a b, Piece c x y a b → ∀ j, Piece c x y a j) := by
  -- a solid row that meets the piece belongs to it
  have rowIn : ∀ a b, Piece c x y a b → (∀ i, Solid c i b) → ∀ i, Piece c x y i b := by
    intro a b p full i
    have up : ∀ n : Nat, Piece c x y (a + n) b := by
      intro n
      induction n with
      | zero => simpa using p
      | succ n ih => have := Piece.hstep 1 (Or.inl rfl) ih (full _); rwa [show a + (n : Int) + 1 = a + ((n + 1 : Nat) : Int) by omega] at this
    have down : ∀ n : Nat, Piece c x y (a - n) b := by
      intro n
      induction n with
      | zero => simpa using p
      | succ n ih => have := Piece.hstep (-1) (Or.inr rfl) ih (full _); rwa [show a - (n : Int) + -1 = a - ((n + 1 : Nat) : Int) by omega] at this
    by_cases k : a ≤ i
    · have := up (i - a).toNat; rwa [show a + (((i - a).toNat : Nat) : Int) = i by omega] at this
    · have := down (a - i).toNat; rwa [show a - (((a - i).toNat : Nat) : Int) = i by omega] at this
  have colIn : ∀ a b, Piece c x y a b → (∀ j, Solid c a j) → ∀ j, Piece c x y a j := by
    intro a b p full j
    have up : ∀ n : Nat, Piece c x y a (b + n) := by
      intro n
      induction n with
      | zero => simpa using p
      | succ n ih => have := Piece.vstep 1 (Or.inl rfl) ih (full _); rwa [show b + (n : Int) + 1 = b + ((n + 1 : Nat) : Int) by omega] at this
    have down : ∀ n : Nat, Piece c x y a (b - n) := by
      intro n
      induction n with
      | zero => simpa using p
      | succ n ih => have := Piece.vstep (-1) (Or.inr rfl) ih (full _); rwa [show b - (n : Int) + -1 = b - ((n + 1 : Nat) : Int) by omega] at this
    by_cases k : b ≤ j
    · have := up (j - b).toNat; rwa [show b + (((j - b).toNat : Nat) : Int) = j by omega] at this
    · have := down (b - j).toNat; rwa [show b - (((b - j).toNat : Nat) : Int) = j by omega] at this
  rcases square_extends hr still x y h00 h10 h01 h11 with rows | cols
  · left
    have full : ∀ a b, Piece c x y a b → ∀ i, Solid c i b := by
      intro a b p
      induction p with
      | start _ => exact fun i => (rows i).1
      | hstep s hs _ _ ih => exact ih
      | vstep t ht _ h ih => exact next_row hr still _ t ht ih _ h
    exact fun a b p => rowIn a b p (full a b p)
  · right
    have full : ∀ a b, Piece c x y a b → ∀ j, Solid c a j := by
      intro a b p
      induction p with
      | start _ => exact fun j => (cols j).1
      | hstep s hs _ h ih => exact next_col hr still _ s hs ih _ h
      | vstep t ht _ _ ih => exact ih
    exact fun a b p => colIn a b p (full a b p)

/-- Nothing is ever born outside K: if d lies inside K, so do all its later states. -/
theorem stays_inside {r : Rule} {c d : Config Bool} (hr : Corner r) (b0 : r.born 0 = false) (b1 : r.born 1 = false) (still : r.ca.step c = c)
    (hd : ∀ a b, d a b = true → Solid c a b) : ∀ n a b, iter r.ca.step n d a b = true → Solid c a b := by
  have one : ∀ d : Config Bool, (∀ a b, d a b = true → Solid c a b) → ∀ a b, r.ca.step d a b = true → Solid c a b := by
    intro d hd a b h
    apply Classical.byContradiction
    intro ns
    have f := fun s t hs ht p q => ns (fill hr still a b s t hs ht p q)
    have f1 := f 1 1 (Or.inl rfl) (Or.inl rfl)
    have f2 := f 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have f3 := f (-1) 1 (Or.inr rfl) (Or.inl rfl)
    have f4 := f (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    have d0 : d a b = false := by cases k : d a b with
      | false => rfl
      | true => exact absurd (hd a b k) ns
    have c0 : c a b = false := by cases k : c a b with
      | false => rfl
      | true => exact absurd (Or.inl k) ns
    have e := congrFun (congrFun still a) b
    rw [r.step_eq, c0] at e
    rw [r.step_eq, d0] at h
    simp only [Int.sub_eq_add_neg] at e h
    have live : ∀ s t : Int, (s = 0 ∧ (t = 1 ∨ t = -1)) ∨ (t = 0 ∧ (s = 1 ∨ s = -1)) → Solid c (a + s) (b + t) → c (a + s) (b + t) = true := by
      intro s t hst k
      rcases k with k | ⟨k1, k2, k3, k4⟩
      · exact k
      · rcases hst with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp [Int.add_neg_cancel_right, Int.neg_add_cancel_right, Int.sub_eq_add_neg, c0] at k1 k2 k3 k4
    have l1 := live 0 (-1) (by omega); have l2 := live 1 0 (by omega); have l3 := live 0 1 (by omega); have l4 := live (-1) 0 (by omega)
    have s1 := hd a (b + -1); have s2 := hd (a + 1) b; have s3 := hd a (b + 1); have s4 := hd (a + -1) b
    have t1 : c a (b + -1) = true → Solid c a (b + -1) := Or.inl
    have t2 : c (a + 1) b = true → Solid c (a + 1) b := Or.inl
    have t3 : c a (b + 1) = true → Solid c a (b + 1) := Or.inl
    have t4 : c (a + -1) b = true → Solid c (a + -1) b := Or.inl
    simp only [Int.add_zero] at l1 l2 l3 l4
    generalize Solid c a (b + -1) = S1 at *
    generalize Solid c (a + 1) b = S2 at *
    generalize Solid c a (b + 1) = S3 at *
    generalize Solid c (a + -1) b = S4 at *
    cases k1 : d a (b + -1) <;> cases k2 : d (a + 1) b <;> cases k3 : d a (b + 1) <;> cases k4 : d (a + -1) b <;>
      cases m1 : c a (b + -1) <;> cases m2 : c (a + 1) b <;> cases m3 : c a (b + 1) <;> cases m4 : c (a + -1) b <;>
      simp_all [Rule.next, cls]
  intro n
  induction n generalizing d with
  | zero => exact hd
  | succ n ih => exact ih (one d hd)

/-- **Separate pieces do not influence one another.** If two starting states inside K agree on a piece, they agree on it forever. -/
theorem pieces_independent {r : Rule} {c d d' : Config Bool} (hr : Corner r) (b0 : r.born 0 = false) (b1 : r.born 1 = false) (still : r.ca.step c = c)
    (hd : ∀ a b, d a b = true → Solid c a b) (hd' : ∀ a b, d' a b = true → Solid c a b) (x y : Int)
    (agree : ∀ a b, Piece c x y a b → d a b = d' a b) : ∀ n a b, Piece c x y a b → iter r.ca.step n d a b = iter r.ca.step n d' a b := by
  intro n
  induction n generalizing d d' with
  | zero => exact agree
  | succ n ih =>
    refine ih (stays_inside hr b0 b1 still hd 1) (stays_inside hr b0 b1 still hd' 1) ?_
    intro a b p
    have same : ∀ u v, (Solid c u v → Piece c x y u v) → d u v = d' u v := by
      intro u v q
      by_cases k : Solid c u v
      · exact agree u v (q k)
      · have e : ∀ f : Config Bool, (∀ a b, f a b = true → Solid c a b) → f u v = false := by
          intro f hf
          cases z : f u v with
          | false => rfl
          | true => exact absurd (hf u v z) k
        rw [e d hd, e d' hd']
    rw [r.step_eq, r.step_eq, agree a b p]
    simp only [Int.sub_eq_add_neg]
    rw [same a (b + -1) (Piece.vstep (-1) (Or.inr rfl) p), same (a + 1) b (Piece.hstep 1 (Or.inl rfl) p), same a (b + 1) (Piece.vstep 1 (Or.inl rfl) p), same (a + -1) b (Piece.hstep (-1) (Or.inr rfl) p)]

/-- The twelve rules of Theorem B satisfy the hypotheses of wires_are_straight (part 1) and pieces_independent (part 2).
The first four carry Banks' signal on wires of every width from three on, the next four only on wires four or more cells wide, and the last four carry the two-phase signal. -/
theorem twelve_rules : ∀ n ∈ [3764, 3772, 3828, 3836, 3252, 3260, 3316, 3324, 3732, 3740, 3796, 3804],
    Corner (Rule.ofNat n) ∧ (Rule.ofNat n).born 0 = false ∧ (Rule.ofNat n).born 1 = false := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩

#print axioms wires_are_straight
#print axioms pieces_independent
#print axioms twelve_rules
end CA
