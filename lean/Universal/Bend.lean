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

/-- The three table entries needed for the geometry. -/
structure Corner (r : Rule) : Prop where
  b2a : r.born 2 = true
  b3 : r.born 4 = true
  s2a : r.surv 2 = false

/-- Outside K the neighbours in K lie on one axis. A pair on that axis rules out B2o. -/
def Exterior (r : Rule) (up right down left : Prop) : Prop :=
  (¬up ∧ ¬down ∧ (right → left → r.born 3 = false)) ∨
  (¬right ∧ ¬left ∧ (up → down → r.born 3 = false))

section local_facts
variable {r : Rule} {c : Config Bool} (hr : Corner r) (still : r.ca.step c = c)
include hr still

theorem exterior {a b : Int} (out : ¬ Solid c a b) :
    Exterior r (Solid c a (b - 1)) (Solid c (a + 1) b) (Solid c a (b + 1)) (Solid c (a - 1) b) := by
  have dead : c a b = false := Bool.eq_false_iff.mpr fun h => out (.inl h)
  have e := congrFun (congrFun still a) b
  rw [r.step_eq, dead] at e
  -- A neighbour of a dead cell cannot be a hole.
  simp [Exterior, Solid, dead, Int.add_sub_cancel, Int.sub_add_cancel] at out ⊢
  cases hu : c a (b - 1) <;> cases hr' : c (a + 1) b <;>
    cases hd : c a (b + 1) <;> cases hl : c (a - 1) b <;>
    simp_all [Rule.next, cls, hr.b2a, hr.b3]

/-- Two neighbours at right angles force their common corner into K. -/
theorem fill (a b s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h : Solid c (a + s) b) (v : Solid c a (b + t)) : Solid c a b := by
  apply Classical.byContradiction
  intro out
  rcases exterior hr still out with ⟨u,d,_⟩ | ⟨ri,l,_⟩
  · rcases ht with rfl | rfl
    · exact d v
    · exact u (by simpa only [Int.sub_eq_add_neg] using v)
  · rcases hs with rfl | rfl
    · exact ri h
    · exact l (by simpa only [Int.sub_eq_add_neg] using h)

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

/-- The connected piece of K that contains (x, y): cells reached from it by steps between neighbours, inside K. -/
inductive Piece (c : Config Bool) (x y : Int) : Int → Int → Prop
  | start : Solid c x y → Piece c x y x y
  | hstep {a b : Int} (s : Int) : s = 1 ∨ s = -1 → Piece c x y a b → Solid c (a + s) b → Piece c x y (a + s) b
  | vstep {a b : Int} (t : Int) : t = 1 ∨ t = -1 → Piece c x y a b → Solid c a (b + t) → Piece c x y a (b + t)

namespace Piece

/-- The interval of P reached from u by unit steps. -/
inductive Interval (P : Int → Prop) (u : Int) : Int → Prop
  | start : P u → Interval P u u
  | step {i : Int} (s : Int) : s = 1 ∨ s = -1 → Interval P u i → P (i + s) → Interval P u (i + s)

/-- Propagate a property from the far end of an interval back to its starting point. -/
theorem Interval.back {P Q : Int → Prop} {u v : Int} (path : Interval P u v) (last : Q v)
    (pull : ∀ i s, s = 1 ∨ s = -1 → Interval P u i → Q (i + s) → Q i) : Q u := by
  induction path with
  | start _ => exact last
  | step s hs prev _ ih => exact ih (pull _ s hs prev last)

variable {r : Rule} {c : Config Bool} {x y a b : Int}
theorem solid (p : Piece c x y a b) : Solid c a b := by
  cases p <;> assumption

variable (hr : Corner r) (still : r.ca.step c = c)
include hr still

/-- The product of the two axial intervals is contained in the piece. -/
theorem grid (h : Interval (fun i => Solid c i y) x a) (v : Interval (Solid c x) y b) :
    Piece c x y a b := by
  induction h generalizing b with
  | start _ =>
    induction v with
    | start z => exact .start z
    | step t ht _ z ih => exact .vstep t ht ih z
  | @step i s hs _ z prev =>
    induction v with
    | start w => exact .hstep s hs (prev (.start w)) z
    | @step j t ht path w ih =>
      have left := (prev (.step t ht path w)).solid
      apply Piece.vstep t ht ih
      exact fill hr still _ _ (-s) (-t) (by omega) (by omega)
        (by simpa only [Int.add_neg_cancel_right] using left) (by simpa only [Int.add_neg_cancel_right] using ih.solid)

/-- Every connected piece of K is a rectangle, including unbounded ones. -/
theorem rectangle :
    Piece c x y a b ↔ Interval (fun i => Solid c i y) x a ∧ Interval (Solid c x) y b := by
  refine ⟨fun p => ?_, fun h => grid hr still h.1 h.2⟩
  induction p with
  | start h => exact ⟨.start h,.start h⟩
  | @hstep i j s hs _ z ih =>
    refine ⟨.step s hs ih.1 ?_,ih.2⟩
    -- Carry the new column back along the old one to the starting row.
    apply ih.2.back (Q := Solid c (i+s)) z
    intro k t ht path right
    have bottom := (grid hr still ih.1 path).solid
    exact fill hr still _ _ (-s) t (by omega) ht (by simpa only [Int.add_neg_cancel_right] using bottom) right
  | @vstep i j t ht _ z ih =>
    refine ⟨ih.1,.step t ht ih.2 ?_⟩
    apply ih.1.back (Q := fun k => Solid c k (j+t)) z
    intro k s hs path bottom
    have right := (grid hr still path ih.2).solid
    exact fill hr still _ _ s (-t) hs (by omega) bottom (by simpa only [Int.add_neg_cancel_right] using right)
end Piece

/-- A proper subset of the line containing two adjacent points has an end with
a neighbour on the inside. Otherwise the pair extends indefinitely both ways. -/
private theorem hasEnd {P : Int → Prop} {x : Int} (h0 : P x) (h1 : P (x+1))
    (missing : ¬ ∀ i, P i) : ∃ i s, (s = 1 ∨ s = -1) ∧ P i ∧ P (i-s) ∧ ¬ P (i+s) := by
  apply Classical.byContradiction
  intro no
  have extend (i s : Int) (hs : s = 1 ∨ s = -1) (p : P i) (q : P (i-s)) : P (i+s) :=
    Classical.byContradiction fun h => no ⟨i,s,hs,p,q,h⟩
  have ray (a s : Int) (hs : s = 1 ∨ s = -1) (p : P a) (q : P (a-s)) (n : Nat) :
      P (a+s*n) ∧ P (a+s*n-s) := by
    induction n with
    | zero => simpa using And.intro p q
    | succ n ih =>
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one, ← Int.add_assoc, Int.add_sub_cancel]
      exact ⟨extend _ s hs ih.1 ih.2, ih.1⟩
  apply missing
  intro i
  by_cases h : x < i
  · have p := (ray (x+1) 1 (by decide) h1 (by simpa using h0) (i-x-1).toNat).1
    rwa [show x+1+1*((i-x-1).toNat : Int) = i by omega] at p
  · have p := (ray x (-1) (by decide) h0 (by simpa using h1) (x-i).toNat).1
    rwa [show x+ -1*((x-i).toNat : Int) = i by omega] at p

/-- **Wires cannot bend, branch or end.** A rectangle at least two cells wide in
both directions cannot have a corner, so it consists of whole rows or whole columns. -/
theorem wires_are_straight {r : Rule} {c : Config Bool} (hr : Corner r) (still : r.ca.step c = c) (x y : Int)
    (h00 : Solid c x y) (h10 : Solid c (x + 1) y) (h01 : Solid c x (y + 1)) (_h11 : Solid c (x + 1) (y + 1)) :
    (∀ a b, Piece c x y a b → ∀ i, Piece c x y i b) ∨ (∀ a b, Piece c x y a b → ∀ j, Piece c x y a j) := by
  let X := Piece.Interval (fun i => Solid c i y) x
  let Y := Piece.Interval (Solid c x) y
  have rect (i j : Int) : Piece c x y i j ↔ X i ∧ Y j := Piece.rectangle hr still
  by_cases hx : ∀ i, X i
  · exact .inl fun a b p i => (rect i b).2 ⟨hx i, ((rect a b).1 p).2⟩
  by_cases hy : ∀ j, Y j
  · exact .inr fun a b p j => (rect a j).2 ⟨((rect a b).1 p).1, hy j⟩
  have x0 : X x := .start h00
  have y0 : Y y := .start h00
  obtain ⟨i,s,hs,xi,xin,xout⟩ := hasEnd x0 (.step 1 (by decide) x0 h10) hx
  obtain ⟨j,t,ht,yj,yin,yout⟩ := hasEnd y0 (.step 1 (by decide) y0 h01) hy
  have atXY {u v} (p : X u) (q : Y v) := (rect u v).2 ⟨p,q⟩
  have right {v} (q : Y v) : ¬Solid c (i+s) v :=
    fun h => xout ((rect _ _).1 (.hstep s hs (atXY xi q) h)).1
  have below {u} (p : X u) : ¬Solid c u (j+t) :=
    fun h => yout ((rect _ _).1 (.vstep t ht (atXY p yj) h)).2
  exact (noCorner hr still i j s t hs ht (atXY xi yj).solid (atXY xin yj).solid
    (atXY xi yin).solid (right yj) (right yin) (below xi) (below xin)).elim

/-- Any subset of the permitted neighbours still fails to give birth. -/
theorem Exterior.no_birth {r : Rule} {U R D L : Prop} (h : Exterior r U R D L)
    (b0 : r.born 0 = false) (b1 : r.born 1 = false) {u ri d l : Bool}
    (hu : u → U) (hr : ri → R) (hd : d → D) (hl : l → L) :
    r.next false u ri d l = false := by
  rcases h with ⟨nu,nd,pair⟩ | ⟨nr,nl,pair⟩
  · rw [Bool.eq_false_iff.mpr (fun e => nu (hu e)), Bool.eq_false_iff.mpr (fun e => nd (hd e))]
    cases ri <;> cases l <;> first | exact b0 | exact b1 | exact pair (hr rfl) (hl rfl)
  · rw [Bool.eq_false_iff.mpr (fun e => nr (hr e)), Bool.eq_false_iff.mpr (fun e => nl (hl e))]
    cases u <;> cases d <;> first | exact b0 | exact b1 | exact pair (hu rfl) (hd rfl)

/-- K contains the support of every later configuration. -/
theorem stays_inside {r : Rule} {c d : Config Bool} (hr : Corner r) (b0 : r.born 0 = false) (b1 : r.born 1 = false) (still : r.ca.step c = c)
    (hd : ∀ a b, d a b = true → Solid c a b) : ∀ n a b, iter r.ca.step n d a b = true → Solid c a b := by
  intro n
  induction n generalizing d with
  | zero => exact hd
  | succ n ih =>
    apply ih
    intro a b live
    apply Classical.byContradiction
    intro out
    have dead := Bool.eq_false_iff.mpr (fun e => out (hd a b e))
    rw [r.step_eq, dead, (exterior hr still out).no_birth b0 b1 (hd _ _) (hd _ _) (hd _ _) (hd _ _)] at live
    contradiction

/-- Once one step preserves support in K, every connected piece evolves independently.
Only this induction uses the geometry of the cross. -/
theorem independent_of_support {r : Rule} {c d d' : Config Bool}
    (preserve : ∀ {p : Config Bool}, (∀ a b, p a b = true → Solid c a b) →
      ∀ a b, r.ca.step p a b = true → Solid c a b)
    (hd : ∀ a b, d a b = true → Solid c a b) (hd' : ∀ a b, d' a b = true → Solid c a b) (x y : Int)
    (agree : ∀ a b, Piece c x y a b → d a b = d' a b) : ∀ n a b, Piece c x y a b → iter r.ca.step n d a b = iter r.ca.step n d' a b := by
  intro n
  induction n generalizing d d' with
  | zero => exact agree
  | succ n ih =>
    refine ih (preserve hd) (preserve hd') ?_
    intro a b p
    have same (u v : Int) (extend : Solid c u v → Piece c x y u v) : d u v = d' u v := by
      by_cases z : Solid c u v
      · exact agree _ _ (extend z)
      · rw [Bool.eq_false_iff.mpr (fun e => z (hd _ _ e)),
            Bool.eq_false_iff.mpr (fun e => z (hd' _ _ e))]
    rw [r.step_eq, r.step_eq, agree a b p]
    simp only [Int.sub_eq_add_neg]
    rw [same a (b + -1) (Piece.vstep (-1) (Or.inr rfl) p),
        same (a + 1) b (Piece.hstep 1 (Or.inl rfl) p),
        same a (b + 1) (Piece.vstep 1 (Or.inl rfl) p),
        same (a + -1) b (Piece.hstep (-1) (Or.inr rfl) p)]

/-- **Separate pieces do not influence one another.** If two starting states inside K agree on a piece, they agree on it forever. -/
theorem pieces_independent {r : Rule} {c d d' : Config Bool} (hr : Corner r) (b0 : r.born 0 = false) (b1 : r.born 1 = false) (still : r.ca.step c = c)
    (hd : ∀ a b, d a b = true → Solid c a b) (hd' : ∀ a b, d' a b = true → Solid c a b) (x y : Int)
    (agree : ∀ a b, Piece c x y a b → d a b = d' a b) : ∀ n a b, Piece c x y a b → iter r.ca.step n d a b = iter r.ca.step n d' a b := by
  exact independent_of_support (r := r) (fun hp => stays_inside hr b0 b1 still hp 1) hd hd' x y agree

/-- The twelve signal rules in Theorem 5 satisfy the hypotheses of wires_are_straight (part 1) and pieces_independent (part 2).
The first four carry Banks' signal on wires of every width from three on, the next four only on wires four or more cells wide, and the last four carry the two-phase signal. -/
theorem twelve_rules : ∀ n ∈ [3764, 3772, 3828, 3836, 3252, 3260, 3316, 3324, 3732, 3740, 3796, 3804],
    Corner (Rule.ofNat n) ∧ (Rule.ofNat n).born 0 = false ∧ (Rule.ofNat n).born 1 = false := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩

#print axioms Piece.rectangle
#print axioms wires_are_straight
#print axioms pieces_independent
#print axioms twelve_rules
end CA
