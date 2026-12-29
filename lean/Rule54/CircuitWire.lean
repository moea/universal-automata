import CircuitCoverage

/-! Packed coverage and readout checks for the 25 still-wire simulations. -/
namespace CA.Weak.CircuitOccurrence.Wire
open PackedMasks

def checkBlock (T : Tower) (m : PackedMasks) (r : Rule) (on : Nat → Bool) (w : Row) :=
  scan T.b r (T.seams w) (fun t s =>
      m.covers T.b 0 T.rest s &&
      T.b.cell s T.px (T.b.H-1 : Nat) == (T.v ^^ (on t && (w 0 != 0))))
    (T.L+2) 0 (T.start w)

def checkCap (T : Tower) (m : PackedMasks) (r : Rule) (w : Row) :=
  scan T.b r (T.capSeams w) (fun _ s =>
      m.covers T.b 0 (T.cap false) s &&
      T.b.cell s T.px (T.b.H-1 : Nat) == false)
    (T.L+2) 0 (T.capStart w)

/-- A cap only needs replaying once per choice of seams and input. -/
theorem sameCap {T : Tower} {m : PackedMasks} {r : Rule} {w p : Row}
    (h : checkCap T m r p = true) (e : T.capSeams w = T.capSeams p) (i : w 0 = p 0) :
    checkCap T m r w = true := by
  unfold checkCap Tower.capStart
  rw [e,i]
  exact h

def checkGuards (T : Tower) (g : List (Nat × Nat × Bool)) :=
  g.all fun h => decide (h.1 < T.b.W ∧ h.2.1 < T.b.H) &&
    let test := fun w => T.b.cell (T.start w) h.1 h.2.1 == h.2.2
    (rowsOver T.first T.K).all test && (rowsOver T.later T.K).all test

theorem verified {T : Tower} {g : List (Nat × Nat × Bool)}
    {m : PackedMasks} {r : Rule} {on : Nat → Bool}
    (hb : T.b.ok = true) (early : T.d < T.G) (ready : on T.d = true)
    (full : m.possible 0 false = T.b.full)
    (guards : checkGuards T g = true)
    (caps : (rowsOver T.first T.K).all (checkCap T m r) = true)
    (blocks : (rowsOver T.first T.K).all (checkBlock T m r on) = true)
    (later : (rowsOver T.later T.K).all (checkBlock T m r on) = true) :
    Checks T g (m.view (chart T g)) r on := by
  simp only [checkGuards, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at guards
  have b (w) (hw : allowed T w) (n) (hn : n < T.L+2) := by
    have h : checkBlock T m r on w = true := by
      rcases hw with hw|hw
      · exact List.all_eq_true.mp blocks w hw
      · exact List.all_eq_true.mp later w hw
    exact Bool.and_eq_true_iff.mp (checked h n hn)
  have a (w) (hw : first T w) (n) (hn : n < T.L+2) :=
    Bool.and_eq_true_iff.mp (checked (List.all_eq_true.mp caps w hw) n hn)
  refine ⟨early, ready, fun h hh => (guards h hh).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw h hh
    rcases hw with hw|hw
    · exact (guards h hh).2.1 w hw
    · exact (guards h hh).2.2 w hw
  · intro x y hx hy
    simp only [view, full, pos, chart]
    exact T.b.lt_full _ _ (by unfold CA.Shape.w; omega) (by omega)
  · intro n hn
    exact frame (draw := fun w => T.b.state r (T.seams w) (T.start w) n)
      hb rfl rfl (fun w hw => (b w hw n hn).1)
  · intro n hn
    exact frame (draw := fun w => T.b.state r (T.capSeams w) (T.capStart w) n)
      hb rfl rfl (fun w hw => (a w hw n hn).1)
  · exact fun n hn w hw => eq_of_beq (b w hw n hn).2
  · exact fun n hn w hw => eq_of_beq (a w hw n hn).2

#print axioms verified
end CA.Weak.CircuitOccurrence.Wire
