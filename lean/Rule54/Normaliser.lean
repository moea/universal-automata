import Rule54Lean.Store

/-! A slot invariant for the proposed one-cell observer.
Uses the pinned Rule54Lean definitions from the census build.

The theorem 'scheduled' classifies every encounter in a successful finite
schedule at slots greater than one. Amplitude ranges, collision interiors,
and the passage from the schedule to the physical orbit are separate. -/
namespace Census.Normaliser
open Rule54Lean Encounters Manifest

def Aligned (ms : List Mark) := ∀ m ∈ ms, 0 < m.slot → m.bumped = false

def LastSmall (ms : List Mark) := ∀ m rest, ms.reverse = m :: rest → m.slot ≤ 1

structure Good (s : Strip) : Prop where
  left : s.left ≤ 0
  aligned : Aligned s.data
  last : LastSmall s.data

theorem initial (bits : List Bool) : Good (start bits) := by
  refine ⟨by exact Int.le_refl _, ?_, ?_⟩
  · change Aligned (seedMarks bits)
    induction bits with
    | nil => simp [Aligned, seedMarks]
    | cons b bs ih =>
      intro m hm
      rcases List.mem_cons.mp hm with rfl | h
      · exact fun _ => rfl
      · exact ih m h
  · change LastSmall (seedMarks bits)
    induction bits with
    | nil => simp [LastSmall,seedMarks]
    | cons b bs ih =>
      intro m rest e
      rw [seedMarks,List.reverse_cons] at e
      cases h : (seedMarks bs).reverse with
      | nil =>
        have : bs = [] := by
          cases bs with
          | nil => rfl
          | cons => simp [seedMarks] at h
        subst bs
        simp [seedMarks] at e
        obtain ⟨rfl,_⟩ := e
        exact Int.le_refl _
      | cons a tail =>
        rw [h,List.cons_append] at e
        cases e
        exact ih _ _ h

theorem Good.tail {s : Strip} (hs : Good s) {a ms} (h : s.data = a :: ms) :
    Good {s with data := ms} := by
  refine ⟨hs.left,fun m hm => hs.aligned m (h ▸ List.mem_cons_of_mem _ hm),?_⟩
  intro m rest e
  change ms.reverse = m :: rest at e
  apply hs.last m (rest ++ [a])
  rw [h,List.reverse_cons,e,List.cons_append]

theorem Good.advance {s : Strip} (hs : Good s) (cs : List Nat) (b x f : Bool) :
    Good (Encounters.advance s cs b x f) := by
  have h : maskSlot s.left cs ≤ 0 := by have := hs.left; unfold maskSlot; omega
  refine ⟨by change maskSlot s.left cs - 2 ≤ 0; omega,?_,?_⟩
  · intro m hm pos
    rcases List.mem_append.mp hm with hm | hm
    · exact hs.aligned m hm pos
    cases x <;> simp at hm
    subst m
    simp only [written] at pos
    omega
  · cases x
    · simpa [Encounters.advance] using hs.last
    · intro m rest e
      simp [Encounters.advance] at e
      obtain ⟨rfl,_⟩ := e
      change maskSlot s.left cs ≤ 1
      omega

/-- Transport fixture families only. This omits any normalisation by a writer. -/
inductive Transport : Fixture → Prop where
  | west (b n w) : w ∈ [B n,run 1 (4*n),R n] → Transport (passWest (width b) n w)
  | east (b n) : Transport (passEast (width b) n)
  | head (b) : Transport (readHead (width b))
  | passive (n) : Transport (Manifest.passive n)
  | active : Transport Manifest.active
  | overflow : Transport Manifest.overflow

def Safe (e : Located) := 1 < e.slot → e.offset = 0 ∧ Transport e.fixture
def Checked (es : List Located) := ∀ e ∈ es, Safe e

theorem cat {xs ys} (hx : Checked xs) (hy : Checked ys) : Checked (xs ++ ys) :=
  fun e he => (List.mem_append.mp he).elim (hx e) (hy e)

theorem add {e es} (h : Safe e) (hs : Checked es) : Checked (e::es) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|hm
  · exact h
  · exact hs _ hm

theorem nil : Checked [] := by simp [Checked]

theorem localOnly {i f} (hi : i ≤ 0) : Safe (locate i f) := by
  intro h; rw [located_slot] at h; omega

theorem fixed (i) {f} (h : Transport f) : Safe (locate i f) :=
  fun _ => ⟨located_offset ..,h⟩

theorem record {ms m f} (h : Aligned ms) (mem : m ∈ ms) (t : Transport f) :
    Safe (markAt m f) := by
  intro p
  rw [marked_slot] at p
  exact ⟨by rw [marked_offset,h m mem (by omega)]; rfl,t⟩

theorem westward {ms} (h : Aligned ms) (n : Nat) (w : Word)
    (hw : w ∈ [B n,run 1 (4*n),R n]) : Checked (west n w ms) := by
  cases ms with
  | nil => exact nil
  | cons a ms =>
    apply add (record h (.head _) (.west _ _ _ hw))
    intro e mem
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mem
    exact record h (.tail _ hm) (.west _ _ _ (.head _))

theorem eastward {ms} (h : Aligned ms) (n : Nat) :
    Checked (ms.map fun a => markAt a (passEast (width a.bit) n)) := by
  intro e mem
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mem
  exact record h hm (.east _ _)

theorem normaliser {s m rest} (hs : Good s) (rev : s.data.reverse = m :: rest)
    (d h : Nat) (b : Bool) : (normalize d h b m).slot ≤ 1 := by
  rw [normalize,marked_slot]
  exact hs.last m rest rev

theorem eastReturn {s d h b x es} (hs : Good s) (e : eastRet d h b x s.data = some es) :
    Checked es := by
  have rev : Aligned s.data.reverse := fun m hm => hs.aligned m (List.mem_reverse.mp hm)
  cases x with
  | true =>
    simp [eastRet] at e
    subst es
    exact eastward rev _
  | false =>
    cases hv : s.data.reverse with
    | nil => simp [eastRet,hv] at e
    | cons m ms =>
      simp [eastRet,hv] at e
      subst es
      rw [hv] at rev
      exact add (fun p => (Int.not_lt_of_ge (normaliser hs hv d h b) p).elim)
        (eastward (ms:=ms) (fun a ha => rev a (.tail _ ha)) _)

theorem reductions (cs : List Nat) (i : Int) (a : Nat) (hi : i ≤ 0) :
    Checked (reducers i a cs) := by
  induction cs generalizing i a with
  | nil => exact nil
  | cons c cs ih => exact add (localOnly hi) (ih _ _ (by omega))

theorem receivers (s d h b x f) : Checked (receiverEvents s d h b x f) := by
  cases f
  · exact add (fixed _ (.passive _)) nil
  cases x
  · exact add (fixed _ .overflow) (add (fixed _ .active) nil)
  · exact add (fixed _ .active) nil

theorem letter {s d low a b x f es} (hs : Good s)
    (eq : letterEvents s d low a b x f = some es) : Checked es := by
  let cs := Stations.charges (low - Native.base b)
  let i := maskSlot s.left cs
  let h := if f then 2 else 6
  let m := if x then h else h+d+Native.weight b
  have hi : i ≤ 0 := by have := hs.left; unfold i maskSlot; omega
  have post : Checked (if f then [] else
      west (1241-m) (run 1 (4*(1241-m))) (advance s cs b x f).data) := by
    split
    · exact nil
    · exact westward (hs.advance cs b x f).aligned _ _ (by simp)
  cases ev : eastRet d h b x s.data with
  | none => unfold h at ev; simp [letterEvents,ev] at eq
  | some v =>
    have back := eastReturn hs ev
    unfold h at ev
    simp only [letterEvents,ev] at eq
    cases eq
    apply cat _ post
    apply cat _ (receivers s d h b x f)
    apply cat _ back
    apply cat (reductions _ _ _ hs.left)
    apply add
    · split <;> exact localOnly hi
    apply add (localOnly (show i-1 ≤ 0 by omega))
    apply add _ nil
    intro p
    rw [marked_slot] at p
    change 1 < i at p
    omega

theorem execute_ok {s d low a w out es} (hs : Good s)
    (eq : execute s d low a w = some (out,es)) : Good out ∧ Checked es := by
  induction w generalizing s d low a es with
  | nil =>
    let x := decide (a-(low-Native.base true) ≠ Native.base true)
    cases e : letterEvents s d low a true x true with
    | none => unfold x at e; simp only [execute,e] at eq; cases eq
    | some v =>
      have cert := letter hs e
      unfold x at e
      simp only [execute,e] at eq
      cases eq
      exact ⟨hs.advance ..,cert⟩
  | cons b w ih =>
    let x := decide (a-(low-Native.base b) ≠ Native.base b)
    let cs := Stations.charges (low-Native.base b)
    let d' := d+Native.weight b
    let low' := 1241-(6+d')
    let a' := if x then 1241-6 else low'
    let s' := advance s cs b x false
    cases e : letterEvents s d low a b x false with
    | none => unfold x at e; simp only [execute,e] at eq; cases eq
    | some v =>
      change (do
        let front ← letterEvents s d low a b x false
        let (t,rest) ← execute s' d' low' a' w
        pure (t,front++rest)) = _ at eq
      cases r : execute s' d' low' a' w with
      | none => simp [e,r] at eq
      | some pair =>
        obtain ⟨t,rest⟩ := pair
        simp [e,r] at eq
        obtain ⟨rfl,rfl⟩ := eq
        obtain ⟨ok,tail⟩ := ih (hs.advance cs b x false) r
        exact ⟨ok,cat (letter hs e) tail⟩

theorem pop_ok {s w out es} (hs : Good s) (h : pop s w = some (out,es)) :
    Good out ∧ Checked es := by
  cases hq : s.data with
  | nil => simp [pop,hq] at h
  | cons a ms =>
    have tail := hs.tail hq
    have head := record hs.aligned (m:=a) (by rw [hq]; simp) (.head a.bit)
    let amp := Native.plusFlag 1242 8 a.bit
    have west := westward tail.aligned amp (R amp) (by simp)
    cases ms with
    | nil => simp [pop,hq] at h
    | cons m ms =>
      unfold amp at west
      cases e : execute {s with data := m :: ms} 8 1242 (Native.plusFlag 1242 8 a.bit) w with
      | none => simp [pop,hq,e] at h
      | some pair =>
        obtain ⟨t,v⟩ := pair
        simp [pop,hq,e] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨ok,cert⟩ := execute_ok tail e
        exact ⟨ok,add head (cat west cert)⟩

theorem schedule_ok {s p n out es} (hs : Good s) (eq : schedule p s n = some (out,es)) :
    Good out ∧ Checked es := by
  induction n generalizing s p es with
  | zero => cases eq; exact ⟨hs,nil⟩
  | succ n ih =>
    cases e : visit p s with
    | none => simp [schedule,e] at eq
    | some pair =>
      obtain ⟨t,v⟩ := pair
      obtain ⟨ht,front⟩ := pop_ok hs (show pop s (program p).dropLast = some (t,v) from e)
      cases r : schedule (Weighted.next p) t n with
      | none => simp [schedule,e,r] at eq
      | some pair =>
        obtain ⟨u,w⟩ := pair
        simp [schedule,e,r] at eq
        obtain ⟨rfl,rfl⟩ := eq
        obtain ⟨ok,tail⟩ := ih ht r
        exact ⟨ok,cat front tail⟩

theorem scheduled {bits n out es} (h : schedule 0 (start bits) n = some (out,es)) :
    Good out ∧ ∀ e ∈ es, 1 < e.slot → e.offset = 0 ∧ Transport e.fixture :=
  schedule_ok (initial bits) h

/-- Include the startup encounter and obtain a schedule of any desired
length for each upstream seed. -/
theorem all_prefixes (x : SourceMachine.State) (t : SourceMachine.Tape) (n : Nat) :
    let w := Stations.seed x t
    ∃ out es, schedule 0 (start w) n = some (out,es) ∧ Good out ∧
      ∀ e ∈ firstRead w :: es, 1 < e.slot → e.offset = 0 ∧ Transport e.fixture := by
  obtain ⟨out,es,run,_⟩ := from_input x t n
  obtain ⟨ok,trace⟩ := scheduled run
  exact ⟨out,es,run,ok,add (fixed _ .active) trace⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem phase98 :
    (SourceMachine.codedRules 98).val = [99] ∧
    (Stations.phaseWord 98).take 2 = [false,false] ∧
    Stations.charges (1242 - Native.base false) = List.replicate 412 3 ++ [5] ∧
    (Stations.charges (1242 - Native.base false)).length = 413 := by
  decide +kernel

end Census.Normaliser
