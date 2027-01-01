/-
Two further classes with short orbits.

The pattern occurrence supplement lists sixteen classes whose global map
satisfies F⁴ = F². The same identity holds for B4/S012a2o3 and for
B012a2o3/S (Wolfram numbers 1842 and 205, Lean numbers 2016 and 31) and
for their colour exchanges 3633 and 463. Neither class is on that list.

In the first rule a cell flips exactly when all four neighbours are live.
In the second a cell is live next exactly when it is dead and has a dead
neighbour.
-/
import Universal.Bend
namespace CA.ShortOrbits

/-- All four neighbours are live. -/
def sur (c : Config Bool) (x y : Int) : Bool :=
  c x (y-1) && c (x+1) y && c x (y+1) && c (x-1) y

/-! ### B4/S012a2o3: flip the surrounded cells -/

def flip (c : Config Bool) : Config Bool := fun x y => c x y ^^ sur c x y

theorem step_flip (c : Config Bool) : (Rule.ofNat 2016).ca.step c = flip c := by
  funext x y
  rw [Rule.step_eq]
  unfold flip sur
  generalize c x y = a
  generalize c x (y-1) = u
  generalize c (x+1) y = r
  generalize c x (y+1) = d
  generalize c (x-1) y = l
  revert a u r d l
  decide

/-- The values at the four neighbours of each neighbour, brought back to the centre. -/
private theorem back (c : Config Bool) (x y : Int) :
    c x (y-1+1) = c x y ∧ c (x+1-1) y = c x y ∧ c x (y+1-1) = c x y ∧ c (x-1+1) y = c x y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> omega

/-- A neighbour of a surrounded cell sees it. -/
private theorem seen {c : Config Bool} {x y : Int} :
    (sur c x (y-1) = true → c x y = true) ∧ (sur c (x+1) y = true → c x y = true) ∧
    (sur c x (y+1) = true → c x y = true) ∧ (sur c (x-1) y = true → c x y = true) := by
  obtain ⟨b1, b2, b3, b4⟩ := back c x y
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [sur, Bool.and_eq_true] at h
  · rw [← b1]; exact h.1.2
  · rw [← b2]; exact h.2
  · rw [← b3]; exact h.1.1.1
  · rw [← b4]; exact h.1.1.2

/-- A dead cell that is not surrounded stays dead and not surrounded. -/
theorem dead_stays {c : Config Bool} {x y : Int} (hz : c x y = false) (hs : sur c x y = false) :
    flip c x y = false ∧ sur (flip c) x y = false := by
  refine ⟨by simp [flip, hz, hs], ?_⟩
  cases h : sur (flip c) x y with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨s1, s2, s3, s4⟩ := @seen c x y
    simp only [sur, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    -- a dead neighbour that becomes live was surrounded, so it saw a live centre
    have live (n m : Int) (t : flip c n m = true) (see : sur c n m = true → c x y = true) :
        c n m = true := by
      cases e : c n m with
      | true => rfl
      | false =>
        have : sur c n m = true := by simpa [flip, e] using t
        rw [hz] at see
        exact absurd (see this) (by decide)
    have a1 := live _ _ h1 s1
    have a2 := live _ _ h2 s2
    have a3 := live _ _ h3 s3
    have a4 := live _ _ h4 s4
    simp [sur, a1, a2, a3, a4] at hs

/-- A dead surrounded cell becomes live and is still surrounded. -/
theorem hole_fills {c : Config Bool} {x y : Int} (hz : c x y = false) (hs : sur c x y = true) :
    flip c x y = true ∧ sur (flip c) x y = true := by
  refine ⟨by simp [flip, hz, hs], ?_⟩
  obtain ⟨s1, s2, s3, s4⟩ := @seen c x y
  have keep (n m : Int) (t : c n m = true) (see : sur c n m = true → c x y = true) :
      flip c n m = true := by
    cases e : sur c n m with
    | false => simp [flip, t, e]
    | true => rw [hz] at see; exact absurd (see e) (by decide)
  simp only [sur, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
  simp [sur, keep _ _ h1 s1, keep _ _ h2 s2, keep _ _ h3 s3, keep _ _ h4 s4]

/-- A cell live after two steps was live before them. -/
theorem live_twice {c : Config Bool} {x y : Int} (h : flip (flip c) x y = true) : c x y = true := by
  cases hz : c x y with
  | true => rfl
  | false =>
    exfalso
    cases hs : sur c x y with
    | false =>
      obtain ⟨a, b⟩ := dead_stays hz hs
      have := (dead_stays a b).1
      rw [this] at h; exact absurd h (by decide)
    | true =>
      obtain ⟨a, b⟩ := hole_fills hz hs
      have two : flip (flip c) x y = (flip c x y ^^ sur (flip c) x y) := rfl
      rw [two, a, b] at h
      exact absurd h (by decide)

/-- The surrounded set two steps later lies inside the present one. -/
theorem sur_twice {c : Config Bool} {x y : Int} (h : sur (flip (flip c)) x y = true) :
    sur c x y = true := by
  simp only [sur, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨live_twice h.1.1.1, live_twice h.1.1.2⟩, live_twice h.1.2⟩, live_twice h.2⟩

/-- Two adjacent surrounded cells die, and the first is then dead and not surrounded. -/
private theorem pair_dies {c : Config Bool} {x y n m : Int} (hs : sur c x y = true)
    (hn : sur c n m = true) (see : sur c n m = true → c x y = true)
    (near : sur (flip c) x y = true → flip c n m = true)
    (nlive : c n m = true) :
    flip c x y = false ∧ sur (flip c) x y = false := by
  have hz := see hn
  refine ⟨by simp [flip, hz, hs], ?_⟩
  cases e : sur (flip c) x y with
  | false => rfl
  | true =>
    have := near e
    simp [flip, nlive, hn] at this

/-- After two steps no two adjacent cells are both surrounded. -/
theorem no_pairs (c : Config Bool) (x y : Int) (h : sur (flip (flip c)) x y = true) :
    sur (flip (flip c)) x (y-1) = false ∧ sur (flip (flip c)) (x+1) y = false ∧
    sur (flip (flip c)) x (y+1) = false ∧ sur (flip (flip c)) (x-1) y = false := by
  have h0 := sur_twice h
  have nb := h0
  simp only [sur, Bool.and_eq_true] at nb
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := nb
  obtain ⟨s1, s2, s3, s4⟩ := @seen c x y
  obtain ⟨t1, t2, t3, t4⟩ := @seen (flip (flip c)) x y
  have dn := h
  simp only [sur, Bool.and_eq_true] at dn
  have one (n m : Int) (nlive : c n m = true) (see : sur c n m = true → c x y = true)
      (near : sur (flip c) x y = true → flip c n m = true)
      (back : sur (flip (flip c)) n m = true → flip (flip c) x y = true) :
      sur (flip (flip c)) n m = false := by
    cases e : sur (flip (flip c)) n m with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨a, b⟩ := pair_dies h0 (sur_twice e) see near nlive
      have := (dead_stays a b).1
      rw [this] at back
      exact absurd (back e) (by decide)
  have f := fun (q : sur (flip c) x y = true) => by
    simp only [sur, Bool.and_eq_true] at q; exact q
  exact ⟨one _ _ n1 s1 (fun q => (f q).1.1.1) t1, one _ _ n2 s2 (fun q => (f q).1.1.2) t2,
    one _ _ n3 s3 (fun q => (f q).1.2) t3, one _ _ n4 s4 (fun q => (f q).2) t4⟩

/-- From the second step on the surrounded set is constant. -/
theorem sur_stable (c : Config Bool) (x y : Int) :
    sur (flip (flip (flip c))) x y = sur (flip (flip c)) x y := by
  cases h : sur (flip (flip c)) x y with
  | true =>
    cases hz : flip (flip c) x y with
    | false => exact (hole_fills hz h).2
    | true =>
      obtain ⟨p1, p2, p3, p4⟩ := no_pairs c x y h
      have nb := h
      simp only [sur, Bool.and_eq_true] at nb
      obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := nb
      have keep (n m : Int) (live : flip (flip c) n m = true)
          (free : sur (flip (flip c)) n m = false) : flip (flip (flip c)) n m = true := by
        show (flip (flip c) n m ^^ sur (flip (flip c)) n m) = true
        rw [live, free]; rfl
      show (flip (flip (flip c)) x (y-1) && flip (flip (flip c)) (x+1) y &&
        flip (flip (flip c)) x (y+1) && flip (flip (flip c)) (x-1) y) = true
      rw [keep _ _ n1 p1, keep _ _ n2 p2, keep _ _ n3 p3, keep _ _ n4 p4]; rfl
  | false =>
    cases g : sur (flip (flip (flip c))) x y with
    | false => rfl
    | true =>
      exfalso
      have s1 : sur (flip c) x y = true := sur_twice g
      cases hz : flip c x y with
      | false => rw [(hole_fills hz s1).2] at h; exact absurd h (by decide)
      | true =>
        have dz : flip (flip c) x y = false := by
          show (flip c x y ^^ sur (flip c) x y) = false
          rw [hz, s1]; rfl
        rw [(dead_stays dz h).2] at g
        exact absurd g (by decide)

theorem flip_four (c : Config Bool) : flip (flip (flip (flip c))) = flip (flip c) := by
  funext x y
  show ((flip (flip c) x y ^^ sur (flip (flip c)) x y) ^^ sur (flip (flip (flip c))) x y)
    = flip (flip c) x y
  rw [sur_stable]
  cases flip (flip c) x y <;> cases sur (flip (flip c)) x y <;> rfl

/-- **B4/S012a2o3 has preperiod at most two and period dividing two.** -/
theorem orbit_1842 (c : Config Bool) :
    iter (Rule.ofNat 2016).ca.step 4 c = iter (Rule.ofNat 2016).ca.step 2 c := by
  simp only [iter, step_flip]
  exact flip_four c

/-! ### B012a2o3/S: the dead cells with a dead neighbour -/

def turn (c : Config Bool) : Config Bool := fun x y => !c x y && !sur c x y

theorem step_turn (c : Config Bool) : (Rule.ofNat 31).ca.step c = turn c := by
  funext x y
  rw [Rule.step_eq]
  unfold turn sur
  generalize c x y = a
  generalize c x (y-1) = u
  generalize c (x+1) y = r
  generalize c x (y+1) = d
  generalize c (x-1) y = l
  revert a u r d l
  decide

/-- All four neighbours are dead. -/
def lone (c : Config Bool) (x y : Int) : Bool :=
  !c x (y-1) && !c (x+1) y && !c x (y+1) && !c (x-1) y

/-- A live cell of an image has a live neighbour. -/
theorem image_no_lone (c : Config Bool) (x y : Int) (h : turn c x y = true) :
    lone (turn c) x y = false := by
  obtain ⟨s1, s2, s3, s4⟩ := @seen c x y
  have hz : c x y = false := by
    cases e : c x y with
    | false => rfl
    | true => simp [turn, e] at h
  have hs : sur c x y = false := by
    cases e : sur c x y with
    | false => rfl
    | true => simp [turn, e] at h
  -- a dead neighbour is not surrounded, since it sees the dead centre
  have wake (n m : Int) (dead : c n m = false) (see : sur c n m = true → c x y = true) :
      turn c n m = true := by
    cases e : sur c n m with
    | false => simp [turn, dead, e]
    | true => rw [hz] at see; exact absurd (see e) (by decide)
  simp only [sur, Bool.and_eq_false_iff] at hs
  rcases hs with ((a | a) | a) | a
  · simp [lone, wake _ _ a s1]
  · simp [lone, wake _ _ a s2]
  · simp [lone, wake _ _ a s3]
  · simp [lone, wake _ _ a s4]

/-- If no live cell of e is alone, then every dead cell of its image has a dead neighbour. -/
theorem image_no_hole (e : Config Bool) (free : ∀ x y, e x y = true → lone e x y = false)
    (x y : Int) (h : turn e x y = false) : sur (turn e) x y = false := by
  -- a live neighbour in e is dead afterwards
  have off (n m : Int) (live : e n m = true) : turn e n m = false := by
    show (!e n m && !sur e n m) = false
    rw [live]; rfl
  have dead (n m : Int) (live : e n m = true) (rest : Bool → Bool) :
      (rest (turn e n m)) = rest false := by rw [off n m live]
  cases ez : e x y with
  | true =>
    have lo := free x y ez
    simp only [lone, Bool.and_eq_false_iff, Bool.not_eq_false'] at lo
    show (turn e x (y-1) && turn e (x+1) y && turn e x (y+1) && turn e (x-1) y) = false
    rcases lo with ((a | a) | a) | a
    · rw [off _ _ a]; rfl
    · rw [off _ _ a]; simp
    · rw [off _ _ a]; simp
    · rw [off _ _ a]; simp
  | false =>
    have es : sur e x y = true := by
      cases q : sur e x y with
      | true => rfl
      | false =>
        have hh : (!e x y && !sur e x y) = false := h
        rw [ez, q] at hh
        exact absurd hh (by decide)
    simp only [sur, Bool.and_eq_true] at es
    show (turn e x (y-1) && turn e (x+1) y && turn e x (y+1) && turn e (x-1) y) = false
    rw [off _ _ es.1.1.1]; rfl

/-- After two steps a live cell has a live neighbour. -/
theorem twice_no_lone (c : Config Bool) (x y : Int) (h : turn (turn c) x y = true) :
    lone (turn (turn c)) x y = false := image_no_lone (turn c) x y h

/-- After two steps a dead cell has a dead neighbour. -/
theorem twice_no_hole (c : Config Bool) (x y : Int) (h : turn (turn c) x y = false) :
    sur (turn (turn c)) x y = false := image_no_hole (turn c) (image_no_lone c) x y h

/-- A plane without lone live cells and without surrounded dead cells has period two. -/
theorem turn_turn {d : Config Bool} (a : ∀ x y, d x y = false → sur d x y = false)
    (b : ∀ x y, d x y = true → lone d x y = false) : turn (turn d) = d := by
  have first : turn d = fun x y => !d x y := by
    funext x y
    cases e : d x y with
    | true => simp [turn, e]
    | false => simp [turn, e, a x y e]
  funext x y
  rw [first]
  cases e : d x y with
  | false => simp [turn, e]
  | true =>
    have := b x y e
    simp only [lone] at this
    simp [turn, sur, e, this]

/-- **B012a2o3/S has preperiod at most two and period dividing two.** -/
theorem orbit_205 (c : Config Bool) :
    iter (Rule.ofNat 31).ca.step 4 c = iter (Rule.ofNat 31).ca.step 2 c := by
  simp only [iter, step_turn]
  exact turn_turn (twice_no_hole c) (twice_no_lone c)

/-! ### Colour exchanges and numbering -/

theorem orbit_exch {r : Rule} (h : ∀ c, iter r.ca.step 4 c = iter r.ca.step 2 c) (c : Config Bool) :
    iter r.exch.ca.step 4 c = iter r.exch.ca.step 2 c := by
  have inv : neg (neg c) = c := by funext x y; simp [neg]
  rw [← inv, Rule.iter_exch, Rule.iter_exch]
  exact congrArg neg (h (neg c))

/-- Read the bits in the order used in the papers, low bit first. -/
def wolfram (n : Nat) : Nat :=
  [0, 6, 1, 3, 7, 9, 2, 4, 5, 8, 10, 11].foldr (fun i a => 2 * a + (n.testBit i).toNat) 0

theorem numbering : [2016, 31].map wolfram = [1842, 205] ∧
    [2016, 31].map (fun n => wolfram (Rule.ofNat n).exch.number) = [3633, 463] := by decide

/-- **Both classes.** -/
theorem orbit : ∀ n ∈ [2016, 31], ∀ c : Config Bool,
    (iter (Rule.ofNat n).ca.step 4 c = iter (Rule.ofNat n).ca.step 2 c) ∧
    (iter (Rule.ofNat n).exch.ca.step 4 c = iter (Rule.ofNat n).exch.ca.step 2 c) := by
  intro n hn c
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact ⟨orbit_1842 c, orbit_exch orbit_1842 c⟩
  · exact ⟨orbit_205 c, orbit_exch orbit_205 c⟩

#print axioms orbit_1842
#print axioms orbit_205
#print axioms orbit

end CA.ShortOrbits
