import RouteAudit

/-! No writer or receiver can generate a second maximal westbound packet
within a pop. This classification uses the actual fixture list. -/
namespace Detector
open Rule54Lean Encounters Manifest

def Small (es : List Located) := ∀ f ∈ es, light (incoming f)

theorem Small.append {a b} (l : Small a) (r : Small b) : Small (a++b) :=
  fun f h => (List.mem_append.mp h).elim (l f) (r f)

theorem Small.cons {f fs} (h : light (incoming f)) (r : Small fs) : Small (f::fs) := by
  intro e he
  rcases List.mem_cons.mp he with rfl|m
  · exact h
  · exact r e m

theorem empty : Small [] := by intro f h; cases h

theorem Small.plan {es} (h : Small es) {s i u n} : Audit u n s i es false := by
  induction es generalizing s i with
  | nil => exact .nil
  | cons f fs ih => exact .step (.small (h f (.head _))) (ih (fun e he => h e (.tail _ he)))

theorem reducing (l : Int) (a : Nat) (cs : List Nat) (ha : a < 1250) :
    Small (reducers l a cs) := by
  induction cs generalizing l a with
  | nil => exact empty
  | cons c cs ih =>
    rw [reducers]
    exact .cons (Or.inl (small_train ha)) (ih _ _ (by omega))

private theorem westSmall (a : Nat) (ms : List Mark) (ha : a < 1250) :
    Small (west a (run 1 (4*a)) ms) := by
  cases ms with
  | nil => exact empty
  | cons m ms =>
    rw [west]
    apply Small.cons
    · exact (.inl (short_masks (n:=a) (d:=0) (by omega) (by decide)).2.2.1)
    intro e he
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
    exact .inl (small_train ha)

private theorem eastSmall (a : Nat) (ms : List Mark) :
    Small (ms.map fun m => markAt m (passEast (width m.bit) a)) := by
  intro e he
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
  exact .inr ⟨B a,rfl⟩

private theorem returning (d h : Nat) (b x : Bool) (ms : List Mark) (v : List Located)
    (e : eastRet d h b x ms = some v) : Small v := by
  cases x with
  | true =>
    simp [eastRet] at e
    subst v
    exact eastSmall _ _
  | false =>
    cases eq : ms.reverse with
    | nil => simp [eastRet,eq] at e
    | cons m xs =>
      simp [eastRet,eq] at e
      subst v
      apply Small.cons _ (eastSmall _ _)
      right
      unfold normalize
      cases b <;> cases m.bit <;> exact ⟨_,rfl⟩

private theorem receivers (s : Strip) (d h : Nat) (b x f : Bool) :
    Small (receiverEvents s d h b x f) := by
  cases f
  · exact .cons (.inr ⟨B (if x then h else h+d+Native.weight b),rfl⟩) empty
  cases x
  · exact .cons (.inr ⟨B (q+2),rfl⟩) (.cons (.inr ⟨B 2,rfl⟩) empty)
  · exact .cons (.inr ⟨B 2,rfl⟩) empty

private theorem turning (d h : Nat) (i : Int) (b x : Bool) (hd : d ≤ 1231) :
    let a := if x then Native.base b+d else Native.base b
    let c := if b then 0 else 2
    Small [if b then locate i (passWest 18 a (B a)) else locate i (writerF false d h (if x then 1 else 0)),
        locate (i-1) (writerF b d h (c+if x then 1 else 0)),
        markAt (written i b) (writerF b d h (c+if x then 3 else 2))] := by
  dsimp only
  apply Small.cons
  · cases b <;> cases x
    · exact .inl (small_train (n:=1) (by decide))
    · exact .inl (small_train (n:=1+d) (by omega))
    · exact .inl (small_train (n:=4) (by decide))
    · exact .inl (small_train (n:=4+d) (by omega))
  apply Small.cons
  · cases b <;> cases x
    · exact .inl (show (hex "1").length ≤ 9996 by decide)
    · exact .inl (short_masks (n:=0) (by decide) hd).2.2.2
    · exact .inl (small_train (n:=4) (by decide))
    · exact .inl (small_train (n:=4+d) (by omega))
  apply Small.cons _ empty
  cases b <;> cases x <;> exact .inr ⟨_,rfl⟩

/-- The initial run of reductions is the only part needing a separate
bound. The debit depends on the program bit, independently of the branch. -/
def Split (s : Strip) (low a : Nat) (es : List Located) :=
  ∃ b rest, es = reducers s.left a (Stations.charges (low-Native.base b)) ++ rest ∧ Small rest

theorem Split.small {s low a es} (h : Split s low a es) (ha : a < 1250) : Small es := by
  obtain ⟨b,rest,rfl,safe⟩ := h
  exact (reducing _ _ _ ha).append safe

private theorem letter {s : Strip} {d low a : Nat} {b x f : Bool} {es}
    (hd : d ≤ 1231) (eq : letterEvents s d low a b x f = some es) : Split s low a es := by
  let h := if f then 2 else 6
  let cs := Stations.charges (low-Native.base b)
  let m := if x then h else h+d+Native.weight b
  have ret : Small (if f then [] else west (1241-m) (run 1 (4*(1241-m))) (Encounters.advance s cs b x f).data) := by
    split
    · exact empty
    · exact westSmall _ _ (by omega)
  cases e : eastRet d h b x s.data with
  | none =>
    unfold h at e
    simp [letterEvents,e] at eq
  | some v =>
    have back := returning _ _ _ _ _ _ e
    have safe := (((turning d h (maskSlot s.left cs) b x hd).append back).append
      (receivers s d h b x f)).append ret
    unfold h at e
    simp only [letterEvents,e] at eq; cases eq
    refine ⟨b,_,?_,safe⟩
    simp only [List.append_assoc,h,cs,m]

private theorem split_exec {s : Strip} {d low a : Nat} {w : List Bool} {out es}
    (budget : d + Native.wordWeight w ≤ 1231)
    (eq : execute s d low a w = some (out,es)) : Split s low a es := by
  induction w generalizing s d low a es with
  | nil =>
    let x := decide (a-(low-Native.base true) ≠ Native.base true)
    cases e : letterEvents s d low a true x true with
    | none => unfold x at e; simp only [execute,e] at eq; cases eq
    | some v =>
      have ok := letter (by omega) e
      unfold x at e
      simp only [execute,e] at eq; cases eq
      exact ok
  | cons b w ih =>
    let x := decide (a-(low-Native.base b) ≠ Native.base b)
    let cs := Stations.charges (low-Native.base b)
    let d' := d+Native.weight b
    let low' := 1241-(6+d')
    let a' := if x then 1241-6 else low'
    let s' := Encounters.advance s cs b x false
    rw [Native.wordWeight] at budget
    cases e : letterEvents s d low a b x false with
    | none => unfold x at e; simp only [execute,e] at eq; cases eq
    | some v =>
      obtain ⟨z,tail,cut,ok⟩ := letter (by omega) e
      change (do
        let front ← letterEvents s d low a b x false
        let (t,rest) ← execute s' d' low' a' w
        pure (t,front++rest)) = some (out,es) at eq
      cases r : execute s' d' low' a' w with
      | none => simp [e,r] at eq
      | some pair =>
        obtain ⟨t,rest⟩ := pair
        simp [e,r] at eq
        obtain ⟨rfl,rfl⟩ := eq
        have h := ih (by dsimp [d']; omega) r
        have small := h.small (by dsimp [a',low']; split <;> omega)
        exact ⟨z,tail++rest,by rw [cut,List.append_assoc],ok.append small⟩

theorem first_debit {s : Strip} {b : Bool} {w : List Bool} {out es}
    (weight : Native.wordWeight w+10=1233)
    (eq : execute s 8 1242 (Native.plusFlag 1242 8 b) w = some (out,es)) :
    ∃ tail, es = locate s.left (subtractFixture 3 (Native.plusFlag 1242 8 b)) :: tail ∧ Small tail := by
  obtain ⟨c,r,cut,ok⟩ := split_exec (by omega) eq
  have red : ∃ cs, Stations.charges (1242-Native.base c) = 3::cs := by
    cases c <;> exact ⟨_,rfl⟩
  obtain ⟨cs,hcs⟩ := red
  rw [cut,hcs,reducers,List.cons_append]
  exact ⟨_,rfl,(reducing _ _ _ (by cases b <;> decide)).append ok⟩
end Detector
