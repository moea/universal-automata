import Universal.Bend

/-! Rules with a quiescent zero and birth on one neighbour.

Bit 0 of a Lean key is B0 and bit 1 is B1. Bits 2 to 5 are B2a, B2o, B3
and B4. A rule is *spreading* if B0 is off and B1 is on, and *flooding* if
in addition every other birth entry is on. Survival entries are free.

* `shadow`: in a spreading rule the easternmost column moves east by one
  site per tick and keeps its contents.
* `cone`, `arrival`: in a flooding rule a site at taxicab distance `d ≥ 1`
  from the live sites is dead before tick `d` and live at tick `d`.
* `ever_live`: so every site is live at some tick unless the plane is dead.
* `two_step`, `thin`, `growth`: the whole orbit of the flooding rule without
  survival (key 62, Wolfram number 460) from tick 2 on. -/
namespace CA.Quiescent
open CA

def spreading (n : Nat) : Bool := !n.testBit 0 && n.testBit 1

def flooding (n : Nat) : Bool :=
  !n.testBit 0 && n.testBit 1 && n.testBit 2 && n.testBit 3 && n.testBit 4 && n.testBit 5

/-- Within taxicab distance `d` of a live site. -/
def Near (c : Config Bool) : Nat → Int → Int → Prop
  | 0,x,y => c x y = true
  | d+1,x,y => Near c d x y ∨ Near c d x (y-1) ∨ Near c d (x+1) y ∨ Near c d x (y+1) ∨
      Near c d (x-1) y

theorem near_mono (c : Config Bool) (d : Nat) (x y : Int) (h : Near c d x y) :
    Near c (d+1) x y := .inl h

theorem near_iff (c : Config Bool) (d : Nat) (x y : Int) :
    Near c d x y ↔ ∃ u v, c u v = true ∧ (x-u).natAbs+(y-v).natAbs ≤ d := by
  induction d generalizing x y with
  | zero =>
    constructor
    · intro h
      exact ⟨x,y,h,by omega⟩
    · rintro ⟨u,v,h,le⟩
      have ex : x = u := by omega
      have ey : y = v := by omega
      subst ex; subst ey
      exact h
  | succ d ih =>
    constructor
    · intro h
      rcases h with h | h | h | h | h <;> obtain ⟨u,v,live,le⟩ := (ih _ _).mp h <;>
        exact ⟨u,v,live,by omega⟩
    · rintro ⟨u,v,live,le⟩
      by_cases close : (x-u).natAbs+(y-v).natAbs ≤ d
      · exact .inl ((ih _ _).mpr ⟨u,v,live,close⟩)
      by_cases hx : x < u
      · exact .inr (.inr (.inl ((ih _ _).mpr ⟨u,v,live,by omega⟩)))
      by_cases hx' : u < x
      · exact .inr (.inr (.inr (.inr ((ih _ _).mpr ⟨u,v,live,by omega⟩))))
      by_cases hy : y < v
      · exact .inr (.inr (.inr (.inl ((ih _ _).mpr ⟨u,v,live,by omega⟩))))
      · exact .inr (.inl ((ih _ _).mpr ⟨u,v,live,by omega⟩))

variable {n : Nat}

theorem quiet (h : n.testBit 0 = false) :
    (Rule.ofNat n).next false false false false false = false := by
  simpa [Rule.next,Rule.ofNat,cls] using h

theorem spread (h : spreading n = true) (b : Bool) :
    (Rule.ofNat n).next false false false false b = b := by
  simp only [spreading,Bool.and_eq_true,Bool.not_eq_true'] at h
  cases b <;> simp [Rule.next,Rule.ofNat,cls,h.1,h.2]

theorem flood (h : flooding n = true) (a b u v : Bool) :
    (Rule.ofNat n).next false a b u v = (a || b || u || v) := by
  simp only [flooding,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := h
  cases a <;> cases b <;> cases u <;> cases v <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

/-- **The shadow.** Codd's unboundable propagation, in exact form. -/
theorem shadow (h : spreading n = true) (c : Config Bool) (X : Int)
    (dark : ∀ x y, X < x → c x y = false) (t : Nat) :
    (∀ x y, X+t < x → iter (Rule.ofNat n).ca.step t c x y = false) ∧
    ∀ y, iter (Rule.ofNat n).ca.step t c (X+t) y = c X y := by
  have h0 : n.testBit 0 = false := by
    simp only [spreading,Bool.and_eq_true,Bool.not_eq_true'] at h
    exact h.1
  induction t generalizing c X with
  | zero => exact ⟨fun x y o => dark x y (by omega),fun y => by simp [iter]⟩
  | succ t ih =>
    have dark' : ∀ x y, X+1 < x → (Rule.ofNat n).ca.step c x y = false := by
      intro x y o
      rw [Rule.step_eq,dark x y (by omega),dark x (y-1) (by omega),dark (x+1) y (by omega),
        dark x (y+1) (by omega),dark (x-1) y (by omega)]
      exact quiet h0
    have edge : ∀ y, (Rule.ofNat n).ca.step c (X+1) y = c X y := by
      intro y
      rw [Rule.step_eq,dark (X+1) y (by omega),dark (X+1) (y-1) (by omega),
        dark (X+1+1) y (by omega),dark (X+1) (y+1) (by omega),Int.add_sub_cancel]
      exact spread h _
    obtain ⟨a,b⟩ := ih ((Rule.ofNat n).ca.step c) (X+1) dark'
    constructor
    · intro x y o
      exact a x y (by omega)
    · intro y
      have e : X+((t+1 : Nat) : Int) = X+1+(t : Int) := by omega
      rw [e]
      exact (b y).trans (edge y)

theorem born_near (h : n.testBit 0 = false) (c : Config Bool) (x y : Int)
    (live : (Rule.ofNat n).ca.step c x y = true) : Near c 1 x y := by
  apply Classical.byContradiction
  intro no
  simp only [Near,not_or] at no
  obtain ⟨a,b,u,v,w⟩ := no
  rw [Rule.step_eq,Bool.eq_false_iff.mpr a,Bool.eq_false_iff.mpr b,Bool.eq_false_iff.mpr u,
    Bool.eq_false_iff.mpr v,Bool.eq_false_iff.mpr w,quiet h] at live
  contradiction

theorem near_step (h : n.testBit 0 = false) (c : Config Bool) (d : Nat) (x y : Int)
    (p : Near ((Rule.ofNat n).ca.step c) d x y) : Near c (d+1) x y := by
  induction d generalizing x y with
  | zero => exact born_near h c x y p
  | succ d ih =>
    rcases p with p | p | p | p | p
    · exact .inl (ih _ _ p)
    · exact .inr (.inl (ih _ _ p))
    · exact .inr (.inr (.inl (ih _ _ p)))
    · exact .inr (.inr (.inr (.inl (ih _ _ p))))
    · exact .inr (.inr (.inr (.inr (ih _ _ p))))

/-- **The cone.** With B0 off nothing is born at distance more than `t`. -/
theorem cone (h : n.testBit 0 = false) (c : Config Bool) (t : Nat) (x y : Int)
    (far : ¬ Near c t x y) : iter (Rule.ofNat n).ca.step t c x y = false := by
  induction t generalizing c with
  | zero => exact Bool.eq_false_iff.mpr far
  | succ t ih => exact ih _ fun p => far (near_step h c t x y p)

theorem front (h : flooding n = true) (c : Config Bool) (d : Nat) (x y : Int)
    (reach : Near c (d+1) x y) (far : ¬ Near c d x y) :
    Near ((Rule.ofNat n).ca.step c) d x y := by
  induction d generalizing x y with
  | zero =>
    have dead : c x y = false := Bool.eq_false_iff.mpr far
    change (Rule.ofNat n).ca.step c x y = true
    rw [Rule.step_eq,dead,flood h]
    rcases reach with r | r | r | r | r
    · exact absurd r far
    all_goals (change _ = true at r; simp [r])
  | succ d ih =>
    have out : ¬ Near c d x y := fun p => far (.inl p)
    rcases reach with r | r | r | r | r
    · exact absurd r far
    · exact .inr (.inl (ih _ _ r fun p => far (.inr (.inl p))))
    · exact .inr (.inr (.inl (ih _ _ r fun p => far (.inr (.inr (.inl p))))))
    · exact .inr (.inr (.inr (.inl (ih _ _ r fun p => far (.inr (.inr (.inr (.inl p))))))))
    · exact .inr (.inr (.inr (.inr (ih _ _ r fun p => far (.inr (.inr (.inr (.inr p))))))))

/-- **First arrival.** In a flooding rule a site at distance exactly `d+1`
from the live sites is live at tick `d+1`. -/
theorem arrival (h : flooding n = true) (c : Config Bool) (d : Nat) (x y : Int)
    (reach : Near c (d+1) x y) (far : ¬ Near c d x y) :
    iter (Rule.ofNat n).ca.step (d+1) c x y = true := by
  have h0 : n.testBit 0 = false := by
    simp only [flooding,Bool.and_eq_true,Bool.not_eq_true'] at h
    exact h.1.1.1.1.1
  induction d generalizing c with
  | zero => exact front h c 0 x y reach far
  | succ d ih =>
    exact ih ((Rule.ofNat n).ca.step c) (front h c (d+1) x y reach far)
      fun p => far (near_step h0 c d x y p)

/-- **The origin test is constant.** In a flooding rule every site that is
within some distance of a live site is live at some tick, at the latest
when the wave arrives. -/
theorem ever_live (h : flooding n = true) (c : Config Bool) (d : Nat) (x y : Int)
    (reach : Near c d x y) : ∃ t, t ≤ d ∧ iter (Rule.ofNat n).ca.step t c x y = true := by
  induction d with
  | zero => exact ⟨0,Nat.le_refl _,reach⟩
  | succ d ih =>
    by_cases close : Near c d x y
    · obtain ⟨t,le,live⟩ := ih close
      exact ⟨t,by omega,live⟩
    · exact ⟨d+1,Nat.le_refl _,arrival h c d x y reach close⟩

/-- The same on the live plane, for the exchanged rule. -/
theorem ever_dead (h : flooding n = true) (c : Config Bool) (d : Nat) (x y : Int)
    (reach : Near (neg c) d x y) :
    ∃ t, t ≤ d ∧ iter (Rule.ofNat n).exch.ca.step t c x y = false := by
  obtain ⟨t,le,live⟩ := ever_live h (neg c) d x y reach
  refine ⟨t,le,?_⟩
  have nn : neg (neg c) = c := by funext x y; simp [neg]
  have e := Rule.iter_exch (Rule.ofNat n) t (neg c)
  rw [nn] at e
  rw [e]
  simp [neg,live]

/-! ### The flooding rule without survival

Key 62 has every birth entry on except B0 and no survival entry. A live
site dies and a dead site with a live neighbour is born. -/

def any1 (c : Config Bool) (x y : Int) : Bool :=
  c x (y-1) || c (x+1) y || c x (y+1) || c (x-1) y

def all1 (c : Config Bool) (x y : Int) : Bool :=
  c x (y-1) && c (x+1) y && c x (y+1) && c (x-1) y

def any2 (c : Config Bool) (x y : Int) : Bool :=
  any1 c x (y-1) || any1 c (x+1) y || any1 c x (y+1) || any1 c (x-1) y

/-- No live site has four live neighbours. -/
def Thin (c : Config Bool) : Prop := ∀ x y, c x y = true → all1 c x y = false

theorem next62 : ∀ a b u v w : Bool,
    (Rule.ofNat 62).next a b u v w = (!a && (b || u || v || w)) := by decide

theorem one (c : Config Bool) (x y : Int) :
    (Rule.ofNat 62).ca.step c x y = (!c x y && any1 c x y) := by
  rw [Rule.step_eq]
  exact next62 _ _ _ _ _

theorem bool_two : ∀ p n e s w nn ne nw ee se ss sw ww : Bool,
    (!(!p && (n || e || s || w)) &&
      ((!n && (nn || ne || p || nw)) || (!e && (ne || ee || se || p)) ||
        (!s && (p || se || ss || sw)) || (!w && (nw || p || sw || ww)))) =
    (if p then !(n && e && s && w) else
      (!(n || e || s || w) &&
        ((nn || ne || p || nw) || (ne || ee || se || p) || (p || se || ss || sw) ||
          (nw || p || sw || ww)))) := by decide

/-- **Two ticks.** A live site stays live unless all four neighbours are
live. A dead site becomes live if no neighbour is live and a site at
distance two is. -/
theorem two_step (c : Config Bool) (x y : Int) :
    (Rule.ofNat 62).ca.step ((Rule.ofNat 62).ca.step c) x y =
      (if c x y then !all1 c x y else (!any1 c x y && any2 c x y)) := by
  rw [one ((Rule.ofNat 62).ca.step c) x y]
  simp only [any1,any2,all1,one,Int.add_sub_cancel,Int.sub_add_cancel]
  exact bool_two _ _ _ _ _ _ _ _ _ _ _ _ _

theorem dead_next (c : Config Bool) (x y : Int) (dead : c x y = false)
    (nb : any1 c x y = true) :
    (Rule.ofNat 62).ca.step ((Rule.ofNat 62).ca.step c) x y = false := by
  rw [two_step,dead,nb]
  rfl

/-- **After two ticks the plane is thin**, whatever the start. -/
theorem thin (c : Config Bool) :
    Thin ((Rule.ofNat 62).ca.step ((Rule.ofNat 62).ca.step c)) := by
  intro x y live
  rw [two_step] at live
  unfold all1
  cases p : c x y with
  | true =>
    rw [p] at live
    simp only [if_true,Bool.not_eq_true'] at live
    unfold all1 at live
    cases hn : c x (y-1) with
    | false =>
      rw [dead_next c x (y-1) hn (by simp [any1,p])]
      rfl
    | true =>
      cases he : c (x+1) y with
      | false =>
        rw [dead_next c (x+1) y he (by simp [any1,p])]
        simp
      | true =>
        cases hs : c x (y+1) with
        | false =>
          rw [dead_next c x (y+1) hs (by simp [any1,p])]
          simp
        | true =>
          cases hw : c (x-1) y with
          | false =>
            rw [dead_next c (x-1) y hw (by simp [any1,p])]
            simp
          | true => simp [hn,he,hs,hw] at live
  | false =>
    rw [p] at live
    simp only [Bool.false_eq_true,if_false,Bool.and_eq_true,Bool.not_eq_true'] at live
    obtain ⟨none,some⟩ := live
    have quiet : c x (y-1) = false ∧ c (x+1) y = false ∧ c x (y+1) = false ∧
        c (x-1) y = false := by
      unfold any1 at none
      simpa [Bool.or_eq_false_iff,and_assoc] using none
    unfold any2 at some
    cases an : any1 c x (y-1) with
    | true =>
      rw [dead_next c x (y-1) quiet.1 an]
      rfl
    | false =>
      cases ae : any1 c (x+1) y with
      | true =>
        rw [dead_next c (x+1) y quiet.2.1 ae]
        simp
      | false =>
        cases as : any1 c x (y+1) with
        | true =>
          rw [dead_next c x (y+1) quiet.2.2.1 as]
          simp
        | false =>
          cases aw : any1 c (x-1) y with
          | true =>
            rw [dead_next c (x-1) y quiet.2.2.2 aw]
            simp
          | false => simp [an,ae,as,aw] at some

/-- **Growth.** On a thin plane two ticks add exactly the sites at
distance two. Nothing is removed. -/
theorem growth (c : Config Bool) (t : Thin c) (x y : Int) :
    (Rule.ofNat 62).ca.step ((Rule.ofNat 62).ca.step c) x y =
      (c x y || (!any1 c x y && any2 c x y)) := by
  rw [two_step]
  cases p : c x y with
  | false => simp
  | true => simp [t x y p]

/-- **The orbit from tick 2 on**, for every start. -/
theorem orbit (c : Config Bool) (t : Nat) (x y : Int) :
    iter (Rule.ofNat 62).ca.step (t+4) c x y =
      (iter (Rule.ofNat 62).ca.step (t+2) c x y ||
        (!any1 (iter (Rule.ofNat 62).ca.step (t+2) c) x y &&
          any2 (iter (Rule.ofNat 62).ca.step (t+2) c) x y)) := by
  have a : iter (Rule.ofNat 62).ca.step (t+4) c =
      (Rule.ofNat 62).ca.step ((Rule.ofNat 62).ca.step (iter (Rule.ofNat 62).ca.step (t+2) c)) :=
    iter_add _ (t+2) 2 c
  have b : iter (Rule.ofNat 62).ca.step (t+2) c =
      (Rule.ofNat 62).ca.step ((Rule.ofNat 62).ca.step (iter (Rule.ofNat 62).ca.step t c)) :=
    iter_add _ t 2 c
  rw [a]
  apply growth
  rw [b]
  exact thin _

theorem flooding62 : flooding 62 = true := by decide

/-! ### The closed form -/

/-- At taxicab distance exactly `d` from the live sites. -/
def Exact (c : Config Bool) : Nat → Int → Int → Prop
  | 0,x,y => c x y = true
  | d+1,x,y => Near c (d+1) x y ∧ ¬ Near c d x y

theorem near_one (c : Config Bool) (x y : Int) :
    Near c 1 x y ↔ (c x y || any1 c x y) = true := by
  simp only [Near,any1,Bool.or_eq_true,or_assoc]

theorem bool_near : ∀ p cn ce cs cw an ae az aw : Bool,
    ((p || (cn || ce || cs || cw)) = true ∨ (cn || an) = true ∨ (ce || ae) = true ∨
      (cs || az) = true ∨ (cw || aw) = true) ↔
    (p || (cn || ce || cs || cw) || (an || ae || az || aw)) = true := by decide

theorem near_two (c : Config Bool) (x y : Int) :
    Near c 2 x y ↔ (c x y || any1 c x y || any2 c x y) = true := by
  change (Near c 1 x y ∨ Near c 1 x (y-1) ∨ Near c 1 (x+1) y ∨ Near c 1 x (y+1) ∨
    Near c 1 (x-1) y) ↔ _
  rw [near_one c x y,near_one c x (y-1),near_one c (x+1) y,near_one c x (y+1),
    near_one c (x-1) y]
  exact bool_near _ _ _ _ _ _ _ _ _

/-- Two ticks of the rule on a thin plane, as a statement about distance. -/
theorem grown (c : Config Bool) (t : Thin c) (x y : Int) :
    (Rule.ofNat 62).ca.step ((Rule.ofNat 62).ca.step c) x y = true ↔
      c x y = true ∨ Exact c 2 x y := by
  rw [growth c t]
  change _ ↔ _ ∨ (Near c 2 x y ∧ ¬ Near c 1 x y)
  rw [near_one,near_two]
  cases c x y <;> cases any1 c x y <;> cases any2 c x y <;> simp

theorem near_grown (c : Config Bool) (t : Thin c) (d : Nat) (x y : Int)
    (p : Near ((Rule.ofNat 62).ca.step ((Rule.ofNat 62).ca.step c)) d x y) :
    Near c (d+2) x y := by
  induction d generalizing x y with
  | zero =>
    rcases (grown c t x y).mp p with live | ⟨two,_⟩
    · exact near_mono c 1 x y (near_mono c 0 x y live)
    · exact two
  | succ d ih =>
    rcases p with p | p | p | p | p
    · exact .inl (ih _ _ p)
    · exact .inr (.inl (ih _ _ p))
    · exact .inr (.inr (.inl (ih _ _ p)))
    · exact .inr (.inr (.inr (.inl (ih _ _ p))))
    · exact .inr (.inr (.inr (.inr (ih _ _ p))))

theorem grown_two (c : Config Bool) (t : Thin c) (u v : Int) (two : Near c 2 u v) :
    Near ((Rule.ofNat 62).ca.step ((Rule.ofNat 62).ca.step c)) 1 u v := by
  by_cases one : Near c 1 u v
  · rcases one with l | l | l | l | l
    · exact .inl ((grown c t _ _).mpr (.inl l))
    · exact .inr (.inl ((grown c t _ _).mpr (.inl l)))
    · exact .inr (.inr (.inl ((grown c t _ _).mpr (.inl l))))
    · exact .inr (.inr (.inr (.inl ((grown c t _ _).mpr (.inl l)))))
    · exact .inr (.inr (.inr (.inr ((grown c t _ _).mpr (.inl l)))))
  · exact .inl ((grown c t u v).mpr (.inr ⟨two,one⟩))

theorem grown_near (c : Config Bool) (t : Thin c) (d : Nat) (x y : Int)
    (p : Near c (d+3) x y) :
    Near ((Rule.ofNat 62).ca.step ((Rule.ofNat 62).ca.step c)) (d+1) x y := by
  induction d generalizing x y with
  | zero =>
    by_cases two : Near c 2 x y
    · exact grown_two c t x y two
    rcases p with p | p | p | p | p
    · exact absurd p two
    · exact .inr (.inl ((grown c t _ _).mpr (.inr ⟨p,fun h => two (.inr (.inl h))⟩)))
    · exact .inr (.inr (.inl ((grown c t _ _).mpr (.inr ⟨p,fun h => two (.inr (.inr (.inl h)))⟩))))
    · exact .inr (.inr (.inr (.inl ((grown c t _ _).mpr
        (.inr ⟨p,fun h => two (.inr (.inr (.inr (.inl h))))⟩)))))
    · exact .inr (.inr (.inr (.inr ((grown c t _ _).mpr
        (.inr ⟨p,fun h => two (.inr (.inr (.inr (.inr h))))⟩)))))
  | succ d ih =>
    rcases p with p | p | p | p | p
    · exact .inl (ih _ _ p)
    · exact .inr (.inl (ih _ _ p))
    · exact .inr (.inr (.inl (ih _ _ p)))
    · exact .inr (.inr (.inr (.inl (ih _ _ p))))
    · exact .inr (.inr (.inr (.inr (ih _ _ p))))

/-- Distances to the grown plane are distances to the old one, less two. -/
theorem exact_grown (c : Config Bool) (t : Thin c) (j : Nat) (x y : Int) :
    Exact ((Rule.ofNat 62).ca.step ((Rule.ofNat 62).ca.step c)) (2*j+2) x y ↔
      Exact c (2*j+4) x y := by
  change (Near _ (2*j+2) x y ∧ ¬ Near _ (2*j+1) x y) ↔
    (Near c (2*j+4) x y ∧ ¬ Near c (2*j+3) x y)
  constructor
  · rintro ⟨a,b⟩
    exact ⟨near_grown c t (2*j+2) x y a,fun h => b (grown_near c t (2*j) x y h)⟩
  · rintro ⟨a,b⟩
    exact ⟨grown_near c t (2*j+1) x y a,fun h => b (near_grown c t (2*j+1) x y h)⟩

/-- **The closed form.** On a thin plane the sites live after `2k` ticks
are those at an even distance of at most `2k` from the live sites. By
`thin` this applies to every orbit from tick 2 on. -/
theorem closed (c : Config Bool) (t : Thin c) (k : Nat) (x y : Int) :
    iter (Rule.ofNat 62).ca.step (2*k) c x y = true ↔ ∃ j, j ≤ k ∧ Exact c (2*j) x y := by
  induction k generalizing c with
  | zero =>
    constructor
    · intro h
      exact ⟨0,Nat.le_refl _,h⟩
    · rintro ⟨j,le,h⟩
      have e : j = 0 := by omega
      subst e
      exact h
  | succ k ih =>
    have e : iter (Rule.ofNat 62).ca.step (2*(k+1)) c =
        iter (Rule.ofNat 62).ca.step (2*k)
          ((Rule.ofNat 62).ca.step ((Rule.ofNat 62).ca.step c)) := by
      rw [show 2*(k+1) = 2+2*k by omega,iter_add]
      rfl
    rw [e,ih _ (thin c)]
    constructor
    · rintro ⟨j,le,h⟩
      cases j with
      | zero =>
        rcases (grown c t x y).mp h with live | two
        · exact ⟨0,by omega,live⟩
        · exact ⟨1,by omega,two⟩
      | succ j =>
        exact ⟨j+2,by omega,(exact_grown c t j x y).mp h⟩
    · rintro ⟨j,le,h⟩
      match j, le, h with
      | 0,_,h => exact ⟨0,by omega,(grown c t x y).mpr (.inl h)⟩
      | 1,_,h => exact ⟨0,by omega,(grown c t x y).mpr (.inr h)⟩
      | j+2,le,h => exact ⟨j+1,by omega,(exact_grown c t j x y).mpr h⟩

#print axioms shadow
#print axioms cone
#print axioms arrival
#print axioms ever_live
#print axioms ever_dead
#print axioms two_step
#print axioms thin
#print axioms orbit
#print axioms closed
end CA.Quiescent
