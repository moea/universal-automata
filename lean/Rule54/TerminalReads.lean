import TerminalRoute

/-! The exceptional collision among the collisions of one read. It belongs
to a one of the appendant whose debit is 12, when the read removes a one. -/
namespace Detector.Terminal
open Rule54 Rule54Lean Manifest Encounters

/-- Ones of debit 12, for the bits of an appendant without its last bit. -/
def marks : Nat → List Bool → Nat
  | _, [] => 0
  | d, b::w => (if b = true ∧ d = 12 then 1 else 0) + marks (d+Native.weight b) w

open Classical in
noncomputable def strikes (es : List Located) : Nat := es.countP fun f => decide (f.fixture = high)

private theorem strikes_append (a b : List Located) : strikes (a++b) = strikes a + strikes b :=
  List.countP_append ..

private theorem strikes_none {es : List Located} (h : ∀ f ∈ es, f.fixture ≠ high) : strikes es = 0 := by
  classical
  exact List.countP_eq_zero.mpr fun f hf => by simpa using h f hf

private theorem strikes_cons (f : Located) (es : List Located) :
    strikes (f::es) = (open Classical in if f.fixture = high then 1 else 0) + strikes es := by
  classical
  unfold strikes
  rw [List.countP_cons]
  by_cases h : f.fixture = high <;> simp [h] <;> omega

private theorem by_time {f : Fixture} (h : f.ticks ≠ 2048) : f ≠ high := by
  rintro rfl; exact h high_ticks

private theorem crossing (k n : Nat) (w : Word) : passWest k n w ≠ high :=
  by_time (by show time ≠ 2048; decide)
private theorem returning (k n : Nat) : passEast k n ≠ high :=
  by_time (by show time ≠ 2048; decide)

private theorem by_entry {f : Fixture} (h : (f.before.getLast?.map Prod.fst) ≠ some 352) : f ≠ high := by
  rintro rfl; rw [high_before] at h; exact h rfl

private theorem by_station {f : Fixture} (i : Nat)
    (h : ((f.before.head?.map Prod.snd).bind fun w => w[i]?) ≠ (term true 18)[i]?) : f ≠ high := by
  rintro rfl; rw [high_before] at h; exact h rfl

/-- Among the collisions that write a bit. -/
theorem writing_high (b : Bool) (d h i : Nat) :
    writerF b d h i = high ↔ b = true ∧ i = 1 ∧ h = 6 ∧ d = 12 := by
  constructor
  · intro e
    cases b with
    | false =>
      exfalso
      match i with
      | 0 => exact by_station 2 (by
          show ((hex "c7ee1"++T 2)[2]?) ≠ _; decide) e
      | 1 => exact by_station 2 (by
          show ((hex "c7ee1"++T 2)[2]?) ≠ _; decide) e
      | 2 => exact by_station 0 (by
          show ((term false (h+d))[0]?) ≠ _
          simp [term,hex]; decide) e
      | 3 => exact by_station 0 (by
          show ((term false (h+d))[0]?) ≠ _
          simp [term,hex]; decide) e
      | 4 | 5 | 6 | 7 => exact by_entry (by
          show some (-(16*((h+d:Nat):Int)+64)) ≠ _
          intro z; have := Option.some.inj z; omega) e
      | n+8 => exact by_time (by show (0:Nat) ≠ 2048; decide) e
    | true =>
      refine ⟨rfl,?_⟩
      have before := congrArg Fixture.before e
      rw [high_before] at before
      match i with
      | 0 =>
        have z : [((0:Int),term true (h+d)),(16*((h+d:Nat):Int)+64,B 4)] = _ := before
        simp only [List.cons.injEq,Prod.mk.injEq,and_true,true_and] at z
        exact absurd (congrArg List.length z.2.2) (by decide)
      | 1 =>
        have z : [((0:Int),term true (h+d)),(16*((h+d:Nat):Int)+64,B (4+d))] = _ := before
        simp only [List.cons.injEq,Prod.mk.injEq,and_true,true_and] at z
        have l := congrArg List.length z.2.2
        rw [show 4+d = 3+d+1 by omega,Reduction.trainLength,show 16 = 15+1 from rfl,
          Reduction.trainLength] at l
        exact ⟨rfl,by omega,by omega⟩
      | 2 | 3 | 4 | 5 => exact (by_entry (by
          show some (-(16*((h+d:Nat):Int)+64)) ≠ _
          intro z; have := Option.some.inj z; omega) e).elim
      | n+6 => exact (by_time (by show (0:Nat) ≠ 2048; decide) e).elim
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl

private theorem letter {s : Strip} {d low a : Nat} {b x f : Bool} {es}
    (eq : letterEvents s d low a b x f = some es) :
    strikes es = if f = false ∧ x = true ∧ b = true ∧ d = 12 then 1 else 0 := by
  let cs := Stations.charges (low-Native.base b)
  let h := if f then 2 else 6
  let m := if x then h else h+d+Native.weight b
  cases e : eastRet d h b x s.data with
  | none => unfold h at e; simp [letterEvents,e] at eq
  | some v =>
    unfold h at e
    simp only [letterEvents,e] at eq
    cases eq
    simp only [strikes_append]
    have red (l : Int) (a : Nat) (cs : List Nat) : strikes (reducers l a cs) = 0 := by
      refine strikes_none ?_
      induction cs generalizing l a with
      | nil => intro g hg; cases hg
      | cons c cs ih =>
        intro g hg
        rcases List.mem_cons.mp hg with rfl | k
        · exact by_time (by show (if c==5 then 64 else 32) ≠ 2048; split <;> decide)
        · exact ih _ _ g k
    have back : strikes v = 0 := by
      refine strikes_none ?_
      cases x with
      | true =>
        simp [eastRet] at e
        subst v
        intro g hg
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
        exact returning _ _
      | false =>
        cases r : s.data.reverse with
        | nil => simp [eastRet,r] at e
        | cons k ks =>
          simp [eastRet,r] at e
          subst v
          intro g hg
          rcases List.mem_cons.mp hg with rfl | q
          · intro z
            have z' := (writing_high _ _ _ _).mp z
            have i := z'.2.1
            rw [if_pos z'.1] at i
            omega
          · obtain ⟨k,_,rfl⟩ := List.mem_map.mp q
            exact returning _ _
    have rcv : strikes (receiverEvents s d (if f then 2 else 6) b x f) = 0 := by
      refine strikes_none ?_
      intro g hg
      cases f <;> cases x <;>
        simp only [receiverEvents,Bool.false_eq_true,if_false,if_true,List.mem_cons,
          List.not_mem_nil,or_false] at hg
      · subst g; exact by_time (by show time ≠ 2048; decide)
      · subst g; exact by_time (by show time ≠ 2048; decide)
      · rcases hg with rfl | rfl <;> exact by_time (by show time ≠ 2048; decide)
      · subst g; exact by_time (by show time ≠ 2048; decide)
    have pass (n : Nat) (raw : Word) (ms : List Mark) : strikes (west n raw ms) = 0 := by
      refine strikes_none ?_
      cases ms with
      | nil => intro g hg; cases hg
      | cons k ks =>
        intro g hg
        rcases List.mem_cons.mp hg with rfl | q
        · exact crossing _ _ _
        · obtain ⟨k,_,rfl⟩ := List.mem_map.mp q
          exact crossing _ _ _
    have last (c : Prop) [Decidable c] (l : List Located) (z : strikes l = 0) :
        strikes (if c then [] else l) = 0 := by split <;> first | exact z | rfl
    rw [red,back,rcv,last _ _ (pass _ _ _),strikes_cons,strikes_cons,strikes_cons]
    have one (n : Nat) : ¬(if b then locate (maskSlot s.left cs) (passWest 18 n (B n)) else
        locate (maskSlot s.left cs) (writerF false d (if f then 2 else 6)
          (if x then 1 else 0))).fixture = high := by
      split
      · exact crossing _ _ _
      · intro z; exact Bool.noConfusion ((writing_high _ _ _ _).mp z).1
    have three : ¬(markAt (written (maskSlot s.left cs) b) (writerF b d (if f then 2 else 6)
        ((if b then 0 else 2)+if x then 3 else 2))).fixture = high := by
      intro z
      have i := ((writing_high _ _ _ _).mp z).2.1
      cases b <;> cases x <;> simp at i
    have two : (locate (maskSlot s.left cs-1) (writerF b d (if f then 2 else 6)
        ((if b then 0 else 2)+if x then 1 else 0))).fixture = high ↔
        (f = false ∧ x = true ∧ b = true ∧ d = 12) := by
      refine (writing_high _ _ _ _).trans ?_
      cases b <;> cases x <;> cases f <;> simp
    rw [if_neg (one _),if_neg three]
    unfold cs at two
    simp only [two,strikes,List.countP_nil,Nat.zero_add,Nat.add_zero]

theorem execute_strikes (s : Strip) (d low : Nat) (x : Bool) (w : List Bool) (hd : 8 ≤ d)
    (budget : 1241 = d+Native.wordWeight w+10) (entry : low=1242 ∨ low+6+d=1241)
    (out : Strip) (es : List Located)
    (he : execute s d low (Native.plusFlag low d x) w = some (out,es)) :
    strikes es = if x then marks d w else 0 := by
  induction w generalizing s d low out es with
  | nil =>
    simp [Native.wordWeight] at budget
    have ha := accepts low d true x (by simp [Native.base]; omega) (by omega)
    simp only [execute,ha] at he
    cases e : letterEvents s d low (Native.plusFlag low d x) true x true with
    | none => simp [e] at he
    | some v =>
      simp [e] at he
      rw [← he.2,letter e]
      simp [marks]
  | cons b w ih =>
    let d' := d+Native.weight b
    let lo' := 1241-(6+d')
    let s' := Encounters.advance s (Stations.charges (low-Native.base b)) b x false
    have cost : 1 ≤ Native.weight b := by cases b <;> decide
    have hb : 1241 = d'+Native.wordWeight w+10 := by
      simp [Native.wordWeight,d'] at budget ⊢; omega
    have hl : Native.base b ≤ low := by
      cases b <;> simp [Native.base] <;> simp [d',Native.weight] at hb <;> omega
    have ha := accepts low d b x hl (by omega)
    have hv : (if x then 1241-6 else lo') = Native.plusFlag lo' d' x := by
      cases x <;> simp [Native.plusFlag] <;> omega
    simp only [execute,ha] at he
    change (do
      let v ← letterEvents s d low (Native.plusFlag low d x) b x false
      let (t,rest) ← execute s' d' lo' (if x then 1241-6 else lo') w
      pure (t,v++rest)) = some (out,es) at he
    rw [hv] at he
    cases e : letterEvents s d low (Native.plusFlag low d x) b x false with
    | none => simp [e] at he
    | some v =>
      cases r : execute s' d' lo' (Native.plusFlag lo' d' x) w with
      | none => simp [e,r] at he
      | some z =>
        obtain ⟨t,rest⟩ := z
        simp [e,r] at he
        rw [← he.2,strikes_append,letter e,
          ih s' d' lo' (by omega) hb (.inr (by omega)) t rest r,marks]
        cases x <;> simp [d']

theorem visit_strikes (p : Nat) (s t : Strip) (es : List Located) (a : Mark) (tail : List Mark)
    (data : s.data = a::tail) (run : visit p s = some (t,es)) :
    strikes es = if a.bit then marks 8 (program p).dropLast else 0 := by
  obtain ⟨w,hw⟩ := Weighted.appendant_ends SourceMachine.codedRules (Weighted.phaseLetter p)
  have peq : program p = w++[true] := hw
  have wg := Weighted.appendant_weight SourceMachine.codedRules (Weighted.phaseLetter p)
  rw [hw] at wg
  have budget : Native.wordWeight w+10 = 1233 := by
    rw [Native.weight_formula]; simp [List.count_append] at wg; omega
  rw [visit,peq,List.dropLast_concat] at run
  rw [peq,List.dropLast_concat]
  cases tail with
  | nil => simp [pop,data] at run
  | cons m ms =>
    simp only [pop,data,List.isEmpty_cons,Bool.false_eq_true,if_false] at run
    cases e : execute {s with data := m::ms} 8 1242 (Native.plusFlag 1242 8 a.bit) w with
    | none => simp [e] at run
    | some z =>
      obtain ⟨u,v⟩ := z
      simp [e] at run
      rw [← run.2]
      change strikes ((_::west _ _ (m::ms))++v) = _
      rw [strikes_append,execute_strikes _ 8 1242 a.bit w (by decide) (by omega) (.inl rfl) u v e,
        strikes_none,Nat.zero_add]
      intro f hf
      rcases List.mem_cons.mp hf with rfl | h
      · exact by_time (by show time ≠ 2048; decide)
      rcases List.mem_cons.mp h with rfl | h
      · exact crossing _ _ _
      · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
        exact crossing _ _ _

end Detector.Terminal
