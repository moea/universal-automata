import GridDecision

namespace CA.Short

/-! Sixteen classes with a common orbit bound. All identities hold on the
whole plane, with no condition on the initial configuration. -/

private def pruning : List Nat :=
  [64, 192, 704, 448, 960, 1984, 128, 640, 384, 896, 1920, 3968]

def reps : List Nat := pruning ++ [1, 65, 96, 3520]

def rules : List Nat := reps ++ reps.map Weak.exchange

/-- Read the bits in the order used in the paper, low bit first. -/
def wolfram (n : Nat) : Nat :=
  [0, 6, 1, 3, 7, 9, 2, 4, 5, 8, 10, 11].foldr
    (fun i a => 2 * a + (n.testBit i).toNat) 0

set_option maxHeartbeats 0 in
theorem numbering : rules.map wolfram =
    [2, 18, 50, 530, 562, 1586, 16, 48, 528, 560, 1584, 3632, 1, 3, 258, 3602,
     3839, 3711, 3703, 3647, 3639, 3635, 3967, 3959, 3903, 3895, 3891, 3890,
     2047, 1791, 3837, 3642] ∧ rules.Nodup ∧ rules.length = 32 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem dual : ∀ n ∈ reps, Rule.ofNat (Weak.exchange n) = (Rule.ofNat n).exch := by
  suffices ∀ n ∈ reps, ∀ i : Fin 6,
      (Rule.ofNat (Weak.exchange n)).born i = (Rule.ofNat n).exch.born i ∧
      (Rule.ofNat (Weak.exchange n)).surv i = (Rule.ofNat n).exch.surv i by
    intro n hn
    exact congr (congrArg Rule.mk (funext fun i => (this n hn i).1))
      (funext fun i => (this n hn i).2)
  decide +kernel

private abbrev F (n : Nat) := (Rule.ofNat n).ca.step

/- The first twelve representatives only delete live sites. A survivor
can lose any subset of its neighbours provided it keeps at least one
or the rule admits survival in isolation. -/
private def enough (n : Nat) (u r d l : Bool) :=
  u = true ∨ r = true ∨ d = true ∨ l = true ∨ (Rule.ofNat n).surv 0 = true

private instance (n : Nat) (u r d l : Bool) : Decidable (enough n u r d l) := by
  unfold enough
  infer_instance

set_option maxHeartbeats 0 in
private theorem deletes : ∀ n ∈ pruning, ∀ a u r d l : Bool,
    (Rule.ofNat n).next a u r d l = true → a = true ∧ enough n u r d l := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
private theorem closed : ∀ n ∈ pruning, ∀ u r d l U R D L : Bool,
    (Rule.ofNat n).next true u r d l = true →
    (U = true → u = true) → (R = true → r = true) →
    (D = true → d = true) → (L = true → l = true) →
    enough n U R D L → (Rule.ofNat n).next true U R D L = true := by
  decide +kernel

private def supported (n : Nat) (c : Config Bool) (x y : Int) :=
  enough n (c x (y-1)) (c (x+1) y) (c x (y+1)) (c (x-1) y)

variable {n : Nat}

private theorem previous (hn : n ∈ pruning) (c : Config Bool) (x y : Int)
    (h : F n c x y = true) : c x y = true ∧ supported n c x y := by
  rw [F, Rule.step_eq] at h
  exact deletes n hn _ _ _ _ _ h

private theorem keep (hn : n ∈ pruning) (c : Config Bool) (x y : Int)
    (h : F n c x y = true) (s : supported n (F n c) x y) :
    F n (F n c) x y = true := by
  have old := (previous hn c x y h).1
  have live := h
  unfold F at live
  rw [F, Rule.step_eq, old] at h
  rw [F, Rule.step_eq, live]
  exact closed n hn _ _ _ _ _ _ _ _ h
    (fun p => (previous hn c _ _ p).1) (fun p => (previous hn c _ _ p).1)
    (fun p => (previous hn c _ _ p).1) (fun p => (previous hn c _ _ p).1) s

/-- Two adjacent survivors support one another in every later step. -/
private theorem stable (hn : n ∈ pruning) (c : Config Bool) : iter (F n) 3 c = iter (F n) 2 c := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [iter]
  refine ⟨fun h => (previous hn _ _ _ h).1, fun h => keep hn _ _ _ h ?_⟩
  obtain ⟨a,s⟩ := previous hn _ _ _ h
  have k := keep hn c
  unfold supported enough at k s ⊢
  grind

/-- The first six representatives and Wolfram 3632 stabilise in one step. -/
theorem idempotent (hn : n ∈ [64, 192, 704, 448, 960, 1984, 3968]) (c : Config Bool) :
    iter (Rule.ofNat n).ca.step 2 c = iter (Rule.ofNat n).ca.step 1 c := by
  have hsub : ∀ n ∈ [64, 192, 704, 448, 960, 1984, 3968],
      n ∈ pruning ∧ ((Rule.ofNat n).surv 0 = true ∨ n = 3968) := by decide +kernel
  obtain ⟨hp, hs⟩ := hsub n hn
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [iter]
  refine ⟨fun h => (previous hp _ _ _ h).1, fun h => keep hp _ _ _ h ?_⟩
  rcases hs with s | rfl
  · exact .inr (.inr (.inr (.inr s)))
  have survive : ∀ a u r d l : Bool, (Rule.ofNat 3968).next a u r d l = true ↔
      a = true ∧ (u = true ∨ r = true ∨ d = true ∨ l = true) := by decide +kernel
  simp only [supported, enough, F, Rule.step_eq] at h ⊢
  grind

/- For the four remaining rules we unroll the three steps at a single
site. The local truth tables simplify the resulting Boolean constraints
on the 25 sites in the radius-three diamond. The two NOR rules (Wolfram
1 and 3) use the closed and open cross respectively. -/
private theorem orbit1 (c : Config Bool) : iter (F 1) 3 c = iter (F 1) 1 c := by
  have law : ∀ a u r d l : Bool, (Rule.ofNat 1).next a u r d l = true ↔
      a = false ∧ u = false ∧ d = false ∧ r = false ∧ l = false := by decide +kernel
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [iter, F, Rule.step_eq]
  grind (splits := 100)

private theorem orbit65 (c : Config Bool) : iter (F 65) 3 c = iter (F 65) 1 c := by
  have law : ∀ a u r d l : Bool, (Rule.ofNat 65).next a u r d l = true ↔
      u = false ∧ d = false ∧ r = false ∧ l = false := by decide +kernel
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [iter, F, Rule.step_eq]
  grind (splits := 100)

/-- Wolfram 258 births at four live neighbours and preserves isolated sites. -/
private theorem orbit96 (c : Config Bool) : iter (F 96) 3 c = iter (F 96) 2 c := by
  have law : ∀ a u r d l : Bool, (Rule.ofNat 96).next a u r d l = true ↔
      (a = true ∧ u = false ∧ d = false ∧ r = false ∧ l = false) ∨
        (a = false ∧ u = true ∧ d = true ∧ r = true ∧ l = true) := by decide +kernel
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [iter, F, Rule.step_eq]
  grind (splits := 100)

/-- Wolfram 3602 deletes precisely the live centres with just an opposite pair. -/
private theorem orbit3520 (c : Config Bool) : iter (F 3520) 3 c = iter (F 3520) 2 c := by
  have law : ∀ a u r d l : Bool, (Rule.ofNat 3520).next a u r d l = true ↔
      a = true ∧ ¬((u = true ∧ d = true ∧ r = false ∧ l = false) ∨
        (r = true ∧ l = true ∧ u = false ∧ d = false)) := by decide +kernel
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [iter, F, Rule.step_eq]
  grind (splits := 100)

private theorem rep_orbit (hn : n ∈ reps) (c : Config Bool) :
    iter (F n) 4 c = iter (F n) 2 c := by
  have twice (p : iter (F n) 3 c = iter (F n) 2 c) : iter (F n) 4 c = iter (F n) 2 c :=
    (congrArg (F n) p).trans p
  rcases List.mem_append.mp hn with h | h
  · exact twice (stable h c)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact orbit1 (F 1 c)
  · exact orbit65 (F 65 c)
  · exact twice (orbit96 c)
  · exact twice (orbit3520 c)

/-- Every orbit has preperiod at most two and period dividing two. -/
theorem orbit {r : Nat} (hr : r ∈ rules) (c : Config Bool) :
    iter (Rule.ofNat r).ca.step 4 c = iter (Rule.ofNat r).ca.step 2 c := by
  rcases List.mem_append.mp hr with h | h
  · exact rep_orbit h c
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
  have inv : neg (neg c) = c := by funext x y; simp [neg]
  rw [dual n hn, ← inv, Rule.iter_exch, Rule.iter_exch]
  exact congrArg neg (rep_orbit hn (neg c))

end CA.Short
