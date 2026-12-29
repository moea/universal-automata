import Universal.Radius

/-!
Three cross steps simulate any rule of Manhattan radius at most three
with q + q³ + q⁵ states. North is the negative y direction.
The first two records are (W, E, N+S) and (WW, EE, SS, W+NN, NW+E).
All sums are modulo the alphabet size, including for non-prime alphabets.
-/
namespace CA.Radius42
variable {q : Nat}

theorem cancelR (a b : Fin q) : a + b - b = a := by
  apply Fin.ext
  simp only [Fin.sub_def, Fin.add_def, Nat.add_mod_mod]
  rw [show q - b.val + (a.val + b.val) = a.val + q by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt a.isLt]

theorem cancelL (a b : Fin q) : a + b - a = b := by
  have h : a + b = b + a := by rw [Fin.add_def, Fin.add_def, Nat.add_comm]
  rw [h, cancelR]

abbrev Triple (q : Nat) := Fin q × Fin q × Fin q
abbrev Five (q : Nat) := Fin q × Fin q × Fin q × Fin q × Fin q
abbrev State (q : Nat) := Fin q ⊕ (Triple q ⊕ Five q)

def alphabet (q : Nat) : Coded (State q) :=
  let a := Coded.fin q
  let t := a.prod (a.prod a)
  a.sum (t.sum (a.prod (a.prod t)))

theorem size (q : Nat) : (alphabet q).m = q + q^3 + q^5 := by
  simp only [alphabet, Coded.fin, Coded.sum, Coded.prod, Nat.pow_succ,
    Nat.pow_zero, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc]

example : (alphabet 2).m = 42 := by decide

def one (w e n s : Fin q) : Triple q := (w, e, n + s)

/-- The west entry at the east neighbour gives the original centre.
Subtract it from the north and south sums to get NN and SS. -/
def two (o w e n s : Triple q) : Five q :=
  let centre := e.1
  let nn := n.2.2 - centre
  let ss := s.2.2 - centre
  (w.1, e.2.1, ss, o.1 + nn, n.1 + o.2.1)

def record (c : Config (Fin q)) (x y : Int) : Five q :=
  (c (x-2) y, c (x+2) y, c x (y+2), c (x-1) y + c x (y-2), c (x-1) (y-1) + c (x+1) y)

/-- The first three fields of each record give 15 sites directly. In the
last two fields the digit denotes the field number and the letter the
record's position. Cancel a known summand to recover each remaining site. -/
def decode (o w e n s : Five q) (p : Int × Int) : Fin q :=
  let (ww, ee, ss, o4, o5) := o
  let (www, east, wss, w4, w5) := w
  let (west, eee, ess, e4, e5) := e
  let (wwn, een, south, n4, n5) := n
  let (wws, ees, sss, s4, s5) := s
  let wnn := w4 - ww
  let nn := o4 - west
  let centre := w5 - wwn
  let ne := n5 - wnn
  let nw := o5 - east
  let se := s5 - west
  let north := e5 - ee
  match p with
  | (-3, 0) => www
  | (-2, -1) => wwn
  | (-2, 0) => ww
  | (-2, 1) => wws
  | (-1, -2) => wnn
  | (-1, -1) => nw
  | (-1, 0) => west
  | (-1, 1) => s4 - north
  | (-1, 2) => wss
  | (0, -3) => n4 - nw
  | (0, -2) => nn
  | (0, -1) => north
  | (0, 0) => centre
  | (0, 1) => south
  | (0, 2) => ss
  | (0, 3) => sss
  | (1, -2) => e4 - centre
  | (1, -1) => ne
  | (1, 0) => east
  | (1, 1) => se
  | (1, 2) => ess
  | (2, -1) => een
  | (2, 0) => ee
  | (2, 1) => ees
  | (3, 0) => eee
  | _ => centre

theorem decode_record (c : Config (Fin q)) (x y : Int) (p : Int × Int)
    (h : p.1.natAbs + p.2.natAbs ≤ 3) :
    decode (record c x y) (record c (x-1) y) (record c (x+1) y)
      (record c x (y-1)) (record c x (y+1)) p = c (x+p.1) (y+p.2) := by
  rcases p with ⟨i, j⟩
  dsimp at h ⊢
  have cases7 (z : Int) (hz : z.natAbs ≤ 3) :
      z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
  rcases cases7 i (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases cases7 j (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | contradiction | simp [decode, record, Int.sub_eq_add_neg, Int.add_assoc, cancelR, cancelL]

def update (B : Automaton (Fin q)) (o w e n s : State q) : State q :=
  match o, w, e, n, s with
  | .inl _, .inl a, .inl b, .inl c, .inl d =>
      .inr (.inl (one a b c d))
  | .inr (.inl u), .inr (.inl a), .inr (.inl b), .inr (.inl c), .inr (.inl d) =>
      .inr (.inr (two u a b c d))
  | .inr (.inr u), .inr (.inr a), .inr (.inr b), .inr (.inr c), .inr (.inr d) =>
      .inl (B.rule fun i => decode u a b c d (B.nbhd.get i))
  | _, _, _, _, _ => o

/-- The three phases may share states. On a cross of first records, the
two copies of the original centre agree, and the sum at the west neighbour
equals the sum of the west fields at the north and south neighbours. -/
theorem runs_of_phases {S : Type} (B : Automaton (Fin q))
    (small : ∀ p ∈ B.nbhd, p.1.natAbs + p.2.natAbs ≤ 3)
    (f : S → S → S → S → S → S)
    (raw : Fin q → S) (put : Triple q → S) (store : Five q → S)
    (inj : ∀ x y, raw x = raw y → x = y)
    (first : ∀ o w e n s, f (raw o) (raw w) (raw e) (raw n) (raw s) = put (one w e n s))
    (second : ∀ o w e n s : Triple q, w.2.1 = e.1 → w.2.2 = n.1 + s.1 →
      f (put o) (put w) (put e) (put n) (put s) = store (two o w e n s))
    (third : ∀ o w e n s, f (store o) (store w) (store e) (store n) (store s) =
      raw (B.rule fun i => decode o w e n s (B.nbhd.get i))) :
    Runs (VN f).step B.step 1 3 := by
  apply Runs.cellwise raw inj 3 (by decide)
  intro c
  let a : Config S := fun x y => raw (c x y)
  let b : Config S := fun x y =>
    put (one (c (x-1) y) (c (x+1) y) (c x (y-1)) (c x (y+1)))
  let d : Config S := fun x y => store (record c x y)
  have step1 : (VN f).step a = b := by
    funext x y
    rw [VN_step]
    exact first _ _ _ _ _
  have step2 : (VN f).step b = d := by
    funext x y
    simp only [VN_step, b]
    rw [second _ _ _ _ _ (by simp [one]) (by rfl)]
    simp [d, one, two, record, Int.sub_eq_add_neg, Int.add_assoc, cancelR, cancelL]
  have step3 : (VN f).step d = fun x y => raw (B.step c x y) := by
    funext x y
    rw [VN_step]
    simp only [d, third, Automaton.step]
    congr 2
    funext i
    exact decode_record c x y (B.nbhd.get i) (small _ (List.get_mem _ _))
  change (VN f).step ((VN f).step ((VN f).step a)) = _
  rw [step1, step2, step3]

theorem simulation (B : Automaton (Fin q))
    (small : ∀ p ∈ B.nbhd, p.1.natAbs + p.2.natAbs ≤ 3) :
    Runs (VN (update B)).step B.step 1 3 :=
  runs_of_phases B small (update B) Sum.inl (fun t => .inr (.inl t)) (fun t => .inr (.inr t))
    (fun _ _ => Sum.inl.inj) (by intros; rfl) (by intros; rfl) (by intros; rfl)

/-- Number the disjoint phase alphabets to obtain a cross rule on
`q + q^3 + q^5` states. The neighbourhood list may repeat offsets. -/
theorem bound (B : Automaton (Fin q))
    (small : ∀ p ∈ B.nbhd, p.1.natAbs + p.2.natAbs ≤ 3) :
    let S := Fin (q + q^3 + q^5)
    ∃ f : S → S → S → S → S → S, Runs (VN f).step B.step 1 3 := by
  rw [← size]
  let a := alphabet q
  exact ⟨a.lift (update B), (a.runs _).trans (simulation B small)⟩

/-- For binary targets, the three phases use 2 + 8 + 32 states. -/
theorem binary (B : Automaton (Fin 2))
    (small : ∀ p ∈ B.nbhd, p.1.natAbs + p.2.natAbs ≤ 3) :
    ∃ f : Fin 42 → Fin 42 → Fin 42 → Fin 42 → Fin 42 → Fin 42,
      Runs (VN f).step B.step 1 3 := bound B small

#print axioms bound
#print axioms binary
end CA.Radius42
