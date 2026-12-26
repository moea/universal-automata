/-
From the von Neumann neighbourhood to every finite neighbourhood: an automaton that looks k + 1 cells far is simulated by one that looks k cells far and takes two steps.
Result: the street automaton with crossings is intrinsically universal.
-/
import Universal.Plane
namespace CA

/-- Simulates, for global maps -/
def Sim {S T : Type} (A : Config S → Config S) (B : Config T → Config T) : Prop :=
  ∃ (W : Int) (G : Nat) (φ : T → Int → Int → S), 0 < W ∧ 0 < G ∧ BlockInjective W φ ∧ ∀ c : Config T, iter A G (enc W φ c) = enc W φ (B c)

theorem Sim.trans {S T U : Type} {A : Config S → Config S} {B : Config T → Config T} {C : Config U → Config U} (h₁ : Sim A B) (h₂ : Sim B C) : Sim A C := by
  obtain ⟨W₁, G₁, φ₁, hW₁, hG₁, inj₁, sim₁⟩ := h₁
  obtain ⟨W₂, G₂, φ₂, hW₂, hG₂, inj₂, sim₂⟩ := h₂
  let φ : U → Int → Int → S := fun u i j => φ₁ (φ₂ u (i / W₁) (j / W₁)) (i % W₁) (j % W₁)
  have henc : ∀ c, enc W₁ φ₁ (enc W₂ φ₂ c) = enc (W₁ * W₂) φ c := by
    intro c; funext x y
    simp only [enc, φ, ediv_block _ _ _ hW₁, emod_block, emod_ediv_block _ _ _ hW₁]
  have hsim : ∀ n d, iter A (G₁ * n) (enc W₁ φ₁ d) = enc W₁ φ₁ (iter B n d) := by
    intro n
    induction n with
    | zero => intro d; rfl
    | succ n ih => intro d; rw [Nat.mul_succ, Nat.add_comm, iter_add, sim₁, ih]; rfl
  refine ⟨W₁ * W₂, G₁ * G₂, φ, Int.mul_pos hW₁ hW₂, Nat.mul_pos hG₁ hG₂, ?_, ?_⟩
  · intro s t h
    apply inj₂; intro i j hi hi' hj hj'
    apply inj₁; intro i' j' hk hk' hl hl'
    have key : ∀ a b : Int, 0 ≤ a → a < W₂ → 0 ≤ b → b < W₁ →
        0 ≤ b + W₁ * a ∧ b + W₁ * a < W₁ * W₂ ∧ (b + W₁ * a) / W₁ = a ∧ (b + W₁ * a) % W₁ = b := by
      intro a b ha ha' hb hb'
      have m0 : 0 ≤ W₁ * a := Int.mul_nonneg (Int.le_of_lt hW₁) ha
      have m1 : W₁ * (a + 1) ≤ W₁ * W₂ := Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hW₁)
      rw [Int.mul_add, Int.mul_one] at m1
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt hW₁), Int.ediv_eq_zero_of_lt hb hb']; omega
      · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hb hb']
    obtain ⟨p1, p2, p3, p4⟩ := key i i' hi hi' hk hk'
    obtain ⟨q1, q2, q3, q4⟩ := key j j' hj hj' hl hl'
    have := h _ _ p1 p2 q1 q2
    simpa only [φ, p3, p4, q3, q4] using this
  · intro c
    rw [← henc, hsim, sim₂, henc]

/-- one cell for one cell -/
theorem Sim.cellwise {S T : Type} {A : Config S → Config S} {B : Config T → Config T} (φ : T → S) (inj : ∀ s t, φ s = φ t → s = t) (G : Nat) (hG : 0 < G)
    (h : ∀ c : Config T, iter A G (fun x y => φ (c x y)) = fun x y => φ (B c x y)) : Sim A B := by
  refine ⟨1, G, fun t _ _ => φ t, by omega, hG, fun s t e => inj s t (e 0 0 (by omega) (by omega) (by omega) (by omega)), fun c => ?_⟩
  have e : ∀ c : Config T, CA.enc 1 (fun t _ _ => φ t) c = fun x y => φ (c x y) := by
    intro c; funext x y
    show φ (c (x / 1) (y / 1)) = _
    rw [Int.ediv_one, Int.ediv_one]
  rw [e, e]
  exact h c

/-- a set of states written as numbers below m -/
structure Coded (S : Type) where
  m : Nat
  enc : S → Fin m
  dec : Fin m → S
  dec_enc : ∀ s, dec (enc s) = s

def Coded.fin (n : Nat) : Coded (Fin n) := ⟨n, id, id, fun _ => rfl⟩

def Coded.sum {S T : Type} (a : Coded S) (b : Coded T) : Coded (S ⊕ T) where
  m := a.m + b.m
  enc
    | .inl s => ⟨(a.enc s).val, by have := (a.enc s).isLt; omega⟩
    | .inr t => ⟨a.m + (b.enc t).val, by have := (b.enc t).isLt; omega⟩
  dec i := if h : i.val < a.m then .inl (a.dec ⟨i.val, h⟩) else .inr (b.dec ⟨i.val - a.m, by have := i.isLt; omega⟩)
  dec_enc s := by
    cases s with
    | inl s => simp [(a.enc s).isLt, a.dec_enc]
    | inr t => simp [b.dec_enc]

def Coded.prod {S T : Type} (a : Coded S) (b : Coded T) : Coded (S × T) where
  m := a.m * b.m
  enc s := ⟨(a.enc s.1).val + a.m * (b.enc s.2).val, by
    have h1 := (a.enc s.1).isLt
    have h2 := Nat.mul_le_mul_left a.m (show (b.enc s.2).val + 1 ≤ b.m from (b.enc s.2).isLt)
    rw [Nat.mul_add, Nat.mul_one] at h2; omega⟩
  dec i := (a.dec ⟨i.val % a.m, Nat.mod_lt _ (Nat.pos_of_lt_mul_right (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))⟩, b.dec ⟨i.val / a.m, Nat.div_lt_of_lt_mul i.isLt⟩)
  dec_enc s := by
    have h1 := (a.enc s.1).isLt
    have e1 : ((a.enc s.1).val + a.m * (b.enc s.2).val) % a.m = (a.enc s.1).val := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    have e2 : ((a.enc s.1).val + a.m * (b.enc s.2).val) / a.m = (b.enc s.2).val := by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h1, Nat.zero_add]
    simp only [e1, e2, a.dec_enc, b.dec_enc]

/-- the global map of a rule that sees the plane from its own cell -/
def look {S : Type} (g : (Int → Int → S) → S) (c : Config S) : Config S := fun x y => g fun i j => c (x + i) (y + j)

/-- g looks at most k cells far -/
def Near {S : Type} (k : Nat) (g : (Int → Int → S) → S) : Prop :=
  ∀ u v : Int → Int → S, (∀ i j : Int, i.natAbs + j.natAbs ≤ k → u i j = v i j) → g u = g v

/-- five cells: own, west, east, north, south -/
abbrev Five (S : Type) := S × S × S × S × S

def toS {S : Type} (s : S) : S ⊕ Five S → S
  | .inl a => a
  | .inr _ => s
def toFive {S : Type} (q : Five S) : S ⊕ Five S → Five S
  | .inl _ => q
  | .inr a => a

/-- cell (i, j), read from a cell that is one step nearer -/
def readFar {S : Type} (w : Int → Int → Five S) (i j : Int) : S :=
  if i < 0 then (w (i + 1) j).2.1 else if 0 < i then (w (i - 1) j).2.2.1 else if j < 0 then (w i (j + 1)).2.2.2.1 else if 0 < j then (w i (j - 1)).2.2.2.2 else (w i j).1

/-- first step: collect the five cells; second step: apply g -/
def twoStep {S : Type} (g : (Int → Int → S) → S) (u : Int → Int → S ⊕ Five S) : S ⊕ Five S :=
  match u 0 0 with
  | .inl s => .inr (s, toS s (u (-1) 0), toS s (u 1 0), toS s (u 0 (-1)), toS s (u 0 1))
  | .inr q => .inl (g (readFar fun i j => toFive q (u i j)))

theorem twoStep_near {S : Type} (g : (Int → Int → S) → S) (k : Nat) (hk : 1 ≤ k) (hg : Near (k + 1) g) : Near k (twoStep g) := by
  intro u v h
  have h0 := h 0 0 (by omega)
  simp only [twoStep, ← h0, ← h (-1) 0 (by omega), ← h 1 0 (by omega), ← h 0 (-1) (by omega), ← h 0 1 (by omega)]
  cases u 0 0 with
  | inl s => rfl
  | inr q =>
    simp only
    congr 1
    apply hg
    intro i j hij
    simp only [readFar]
    split
    · rw [h (i + 1) j (by omega)]
    · split
      · rw [h (i - 1) j (by omega)]
      · split
        · rw [h i (j + 1) (by omega)]
        · split
          · rw [h i (j - 1) (by omega)]
          · rw [h i j (by omega)]

theorem twoStep_sim {S : Type} (g : (Int → Int → S) → S) : Sim (look (twoStep g)) (look g) := by
  refine Sim.cellwise (fun s => Sum.inl s) (fun s t e => Sum.inl.inj e) 2 (by omega) fun c => ?_
  funext x y
  show look (twoStep g) (look (twoStep g) fun x y => Sum.inl (c x y)) x y = _
  have first : (look (twoStep g) fun x y => Sum.inl (c x y)) = fun x y => Sum.inr (c x y, c (x + -1) y, c (x + 1) y, c x (y + -1), c x (y + 1)) := by
    funext x y; simp only [look, twoStep, toS, Int.add_zero]
  rw [first]
  simp only [look, twoStep, toFive]
  congr 1
  congr 1
  funext i j
  simp only [readFar]
  split
  · congr 1; omega
  · split
    · congr 1; omega
    · split
      · congr 1; omega
      · split
        · congr 1; omega
        · rfl

/-- one step far is the von Neumann neighbourhood -/
theorem street_near_one {S : Type} (a : Coded S) (g : (Int → Int → S) → S) (hg : Near 1 g) : Sim (Street Full.out).step (look g) := by
  by_cases h0 : a.m = 0
  · have no : S → False := fun s => by have := (a.enc s).isLt; omega
    exact ⟨1, 1, fun s => (no s).elim, by omega, by omega, fun s => (no s).elim, fun c => (no (c 0 0)).elim⟩
  · let f : Fin a.m → Fin a.m → Fin a.m → Fin a.m → Fin a.m → Fin a.m := fun o w e u d =>
      a.enc (g fun i j => a.dec (if i < 0 then w else if 0 < i then e else if j < 0 then u else if 0 < j then d else o))
    have s1 : Sim (Street Full.out).step (VN f).step := street_simulates_vn (Nat.pos_of_ne_zero h0) f
    refine s1.trans (Sim.cellwise a.enc (fun s t e => by rw [← a.dec_enc s, e, a.dec_enc]) 1 (by omega) fun c => ?_)
    funext x y
    show (VN f).step (fun x y => a.enc (c x y)) x y = _
    rw [VN_step]
    simp only [f, look]
    congr 1
    apply hg
    intro i j hij
    split
    · rw [a.dec_enc]; congr 1 <;> omega
    · split
      · rw [a.dec_enc]; congr 1 <;> omega
      · split
        · rw [a.dec_enc]; congr 1 <;> omega
        · split
          · rw [a.dec_enc]; congr 1 <;> omega
          · rw [a.dec_enc]; congr 1 <;> omega

theorem street_near : ∀ (k : Nat) {S : Type} (_ : Coded S) (g : (Int → Int → S) → S), Near (k + 1) g → Sim (Street Full.out).step (look g) := by
  intro k
  induction k with
  | zero => intro S a g hg; exact street_near_one a g hg
  | succ k ih =>
    intro S a g hg
    exact (ih (a.sum (a.prod (a.prod (a.prod (a.prod a))))) (twoStep g) (twoStep_near g (k + 1) (by omega) hg)).trans (twoStep_sim g)

theorem far_bound (l : List (Int × Int)) : ∃ k : Nat, ∀ p ∈ l, p.1.natAbs + p.2.natAbs ≤ k + 1 := by
  induction l with
  | nil => exact ⟨0, fun p h => by cases h⟩
  | cons q l ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + q.1.natAbs + q.2.natAbs, fun p h => ?_⟩
    rcases List.mem_cons.1 h with h | h
    · subst h; omega
    · have := hk p h; omega

/-- **The street automaton with crossings is intrinsically universal**, in the sense of Definition 1. -/
theorem street_universal : IntrinsicallyUniversal (Street Full.out) := by
  intro n B
  obtain ⟨k, hk⟩ := far_bound B.nbhd
  exact street_near k (Coded.fin n) (fun u => B.rule fun i => u (B.nbhd.get i).1 (B.nbhd.get i).2) fun u v h =>
    congrArg B.rule (funext fun i => h _ _ (hk _ (List.get_mem _ _)))

#print axioms street_universal
end CA
