/-
Source-independent transfer of unrestricted occurrence.

Part 1 is a criterion for an arbitrary planar host: if a plane repeats
vertically with period w outside a horizontal strip, then at every later
step four equally spaced samples in one column cannot read a, a, b, b
with a ≠ b, provided the spacing is a multiple of w and covers the strip
together with its growth.

Part 2 applies it. For any one-dimensional cellular automaton G and any
local event e we define a planar automaton that runs G on one row and
raises a column alarm below every site where e has occurred. Any host
that block-simulates this automaton turns "e occurs somewhere in the orbit
of the row" into unrestricted occurrence of one four-site pattern.
Intrinsically universal hosts simulate it for every G and e.
-/
import Universal.Radius
namespace CA.Transfer

/-! ### Part 1. A periodic exterior forces equal samples -/

variable {β : Type}

/-- Only the vertical component of each neighbourhood offset matters. -/
def VerticalBound (F : Automaton β) (R : Nat) : Prop :=
  ∀ p ∈ F.nbhd, p.2.natAbs ≤ R

theorem vertical_radius (F : Automaton β) : VerticalBound F (Route.radius F.nbhd) := by
  intro p hp
  have := Route.radius_bound F.nbhd p hp
  have := Route.radius_pos F.nbhd
  omega

/-- Outside the rows 0 ≤ y < h every column repeats with period w. -/
def StripPeriodic (w h : Int) (c : Config β) : Prop :=
  ∀ x y z : Int, (y < 0 ∨ h ≤ y) → (z < 0 ∨ h ≤ z) → y % w = z % w → c x y = c x z

/-- The strip grows by at most R rows per step on either side.
Outside it the vertical residue still determines every column. -/
theorem outside {F : Automaton β} {R : Nat} (bound : VerticalBound F R) {w h : Int}
    {c : Config β} (base : StripPeriodic w h c) (u : Nat) (x y z : Int)
    (hy : y < -↑(R*u) ∨ h + ↑(R*u) ≤ y) (hz : z < -↑(R*u) ∨ h + ↑(R*u) ≤ z)
    (same : y % w = z % w) :
    iter F.step u c x y = iter F.step u c x z := by
  induction u generalizing x y z with
  | zero => exact base x y z (by omega) (by omega) same
  | succ u ih =>
    rw [iter_add]
    rw [Nat.mul_succ] at hy hz
    apply congrArg F.rule
    funext k
    have h := bound _ (List.get_mem F.nbhd k)
    apply ih
    · omega
    · omega
    · rw [← Int.emod_add_emod y, same, Int.emod_add_emod]

/-- Four samples in one column at spacing D. -/
def stamps (D : Int) (a b : β) : List (Int × Int × β) :=
  [(0,0,a),(0,D,a),(0,D+D,b),(0,D+D+D,b)]

theorem stamps_distinct {D : Int} (hd : 0 < D) (a b : β) :
    ((stamps D a b).map fun p => (p.1, p.2.1)).Nodup := by
  simp [stamps]
  omega

/-- **Periodic exterior criterion.** No translate of a, a, b, b can occur
u steps after a plane that is periodic outside a strip of height h. -/
theorem exclude {F : Automaton β} {R : Nat} (bound : VerticalBound F R) {w h : Int}
    {c : Config β} (base : StripPeriodic w h c) (u : Nat)
    {D : Int} (hd : h + 2*↑(R*u) ≤ D) (dvd : w ∣ D)
    {a b : β} (ne : a ≠ b) (X Y : Int)
    (m : ∀ p ∈ stamps D a b, iter F.step u c (X+p.1) (Y+p.2.1) = p.2.2) :
    False := by
  let H := iter F.step u c X
  have h4 : H Y = a ∧ H (Y+D) = a ∧ H (Y+(D+D)) = b ∧ H (Y+(D+D+D)) = b := by
    simpa [H, stamps] using m
  let ok := fun i : Int => i < -↑(R*u) ∨ h + ↑(R*u) ≤ i
  have pair (i j : Int) (gap : D ≤ j-i) (v : β) (p : H i = v) (q : H j = v)
      (e : i % w = Y % w) (f : j % w = Y % w) :
      ∃ k, ok k ∧ H k = v ∧ k % w = Y % w := by
    by_cases r : ok i
    · exact ⟨i,r,p,e⟩
    · exact ⟨j,by unfold ok at *; omega,q,f⟩
  have rem (x : Int) : (x+D)%w = x%w := by
    rw [Int.add_emod, Int.emod_eq_zero_of_dvd dvd, Int.add_zero, Int.emod_emod]
  obtain ⟨i,hi,h₁,e₁⟩ := pair _ _ (by omega) a h4.1 h4.2.1 rfl (rem _)
  obtain ⟨j,hj,h₂,e₂⟩ := pair _ _ (by omega) b h4.2.2.1 h4.2.2.2
    (by simp only [← Int.add_assoc,rem]) (by simp only [← Int.add_assoc,rem])
  exact ne (h₁.symm.trans ((outside bound base u X i j hi hj (e₁.trans e₂.symm)).trans h₂))

/-! ### Part 2. Sources, events and the alarm automaton -/

/-- A one-dimensional cellular automaton: offsets and a local rule. -/
structure Line (S : Type) where
  nbhd : List Int
  rule : (Fin nbhd.length → S) → S

def Line.step {S : Type} (G : Line S) (a : Int → S) : Int → S :=
  fun x => G.rule fun i => a (x + G.nbhd.get i)

/-- A local event: a window of offsets and a test on its contents.
Every finite pattern, and every finite set of patterns, has this form. -/
structure Event (S : Type) where
  window : List Int
  test : (Fin window.length → S) → Bool

def Event.holds {S : Type} (e : Event S) (a : Int → S) (x : Int) : Bool :=
  e.test fun i => a (x + e.window.get i)

/-- The event holds at some site of some generation, including generation zero. -/
def Occurs {S : Type} (G : Line S) (e : Event S) (a : Int → S) : Prop :=
  ∃ (t : Nat) (x : Int), e.holds (iter G.step t a) x = true

/-- Source letters, a blank and an alarm. -/
abbrev Sym (S : Type) := S ⊕ Bool
def blank {S : Type} : Sym S := .inr false
def fire {S : Type} : Sym S := .inr true

def isFire {S : Type} : Sym S → Bool
  | .inr b => b
  | .inl _ => false

def isLetter {S : Type} : Sym S → Bool
  | .inl _ => true
  | .inr _ => false

def orElse {S : Type} (d : S) : Sym S → S
  | .inl s => s
  | .inr _ => d

def allB : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, p => p 0 && allB n fun i => p i.succ

theorem allB_true : ∀ (n : Nat) (p : Fin n → Bool), (∀ i, p i = true) → allB n p = true
  | 0, _, _ => rfl
  | n+1, p, h => by
    simp only [allB, h 0, Bool.true_and]
    exact allB_true n _ fun i => h i.succ

theorem allB_iff : ∀ (n : Nat) (p : Fin n → Bool), allB n p = true ↔ ∀ i, p i = true
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | n+1, p => by
    simp only [allB, Bool.and_eq_true, allB_iff n]
    constructor
    · rintro ⟨h0, hs⟩ i
      exact Fin.cases h0 hs i
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩

variable {S : Type}

/-- The event "this finite pattern is present": each listed offset shows its letter. -/
def Event.pattern [DecidableEq S] (l : List (Int × S)) : Event S where
  window := l.map Prod.fst
  test v := allB _ fun i => decide (v i = (l.get ⟨i.val, by simpa using i.isLt⟩).2)

theorem Event.pattern_holds [DecidableEq S] (l : List (Int × S)) (a : Int → S) (x : Int) :
    (Event.pattern l).holds a x = true ↔ ∀ p ∈ l, a (x + p.1) = p.2 := by
  unfold Event.holds Event.pattern
  simp only [allB_iff, decide_eq_true_eq]
  constructor
  · intro h p hp
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
    subst hi
    have := h ⟨i.val, by simp⟩
    simpa using this
  · intro h i
    have := h (l.get ⟨i.val, by simpa using i.isLt⟩) (List.get_mem _ _)
    simpa using this

/-- The north cell is a letter, the window above holds letters and they pass the test. -/
def triggered (e : Event S) (north : Sym S) (up : Fin e.window.length → Sym S) : Bool :=
  match north with
  | .inl s => allB _ (fun i => isLetter (up i)) && e.test fun i => orElse s (up i)
  | .inr _ => false

/-- The local rule. An alarm persists and moves south. A cell below a
letter row becomes an alarm when the event holds there. Letters whose
window holds letters follow G. Everything else becomes blank. -/
def core (G : Line S) (e : Event S) (own north : Sym S)
    (row : Fin G.nbhd.length → Sym S) (up : Fin e.window.length → Sym S) : Sym S :=
  if isFire own || isFire north || triggered e north up then fire else
  match own with
  | .inl s =>
    if allB _ (fun i => isLetter (row i)) then .inl (G.rule fun i => orElse s (row i)) else blank
  | .inr _ => blank

def offsets (G : Line S) (e : Event S) : List (Int × Int) :=
  (0,0) :: (0,-1) :: (G.nbhd.map (fun d => (d,0)) ++ e.window.map (fun d => (d,-1)))

/-- Read a neighbourhood vector at a named offset. -/
def look {T : Type} (d : T) : (l : List (Int × Int)) → (Fin l.length → T) → Int × Int → T
  | [], _, _ => d
  | q :: l, w, p => if p = q then w ⟨0, Nat.succ_pos _⟩ else look d l (fun i => w i.succ) p

theorem look_get {T : Type} (d : T) (g : Int × Int → T) :
    ∀ (l : List (Int × Int)) (p : Int × Int), p ∈ l → look d l (fun i => g (l.get i)) p = g p
  | [], _, h => by cases h
  | q :: l, p, h => by
    unfold look
    split
    · next e => rw [e]; rfl
    · next e =>
      rcases List.mem_cons.mp h with h | h
      · exact (e h).elim
      · exact look_get d g l p h

/-- The alarm automaton for a source and an event. -/
def alarm (G : Line S) (e : Event S) : Automaton (Sym S) :=
  ⟨offsets G e, fun w =>
    core G e (look blank _ w (0,0)) (look blank _ w (0,-1))
      (fun i => look blank _ w (G.nbhd.get i, 0))
      (fun i => look blank _ w (e.window.get i, -1))⟩

theorem alarm_step (G : Line S) (e : Event S) (c : Config (Sym S)) (x y : Int) :
    (alarm G e).step c x y =
      core G e (c x y) (c x (y-1)) (fun i => c (x + G.nbhd.get i) y)
        (fun i => c (x + e.window.get i) (y-1)) := by
  have rd (p : Int × Int) (hp : p ∈ offsets G e) :
      look blank (offsets G e)
        (fun i => c (x + ((offsets G e).get i).1) (y + ((offsets G e).get i).2)) p
        = c (x + p.1) (y + p.2) :=
    look_get blank (fun p => c (x + p.1) (y + p.2)) _ p hp
  have m0 : ((0:Int),(0:Int)) ∈ offsets G e := List.mem_cons_self
  have m1 : ((0:Int),(-1:Int)) ∈ offsets G e := List.mem_cons_of_mem _ List.mem_cons_self
  have m2 (i : Fin G.nbhd.length) : (G.nbhd.get i, (0:Int)) ∈ offsets G e :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)))
  have m3 (i : Fin e.window.length) : (e.window.get i, (-1:Int)) ∈ offsets G e :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)))
  show core G e
      (look blank (offsets G e)
        (fun i => c (x + ((offsets G e).get i).1) (y + ((offsets G e).get i).2)) (0,0))
      (look blank (offsets G e)
        (fun i => c (x + ((offsets G e).get i).1) (y + ((offsets G e).get i).2)) (0,-1))
      (fun i => look blank (offsets G e)
        (fun i => c (x + ((offsets G e).get i).1) (y + ((offsets G e).get i).2)) (G.nbhd.get i, 0))
      (fun i => look blank (offsets G e)
        (fun i => c (x + ((offsets G e).get i).1) (y + ((offsets G e).get i).2))
        (e.window.get i, -1)) = _
  rw [rd _ m0, rd _ m1]
  have r2 : (fun i : Fin G.nbhd.length => look blank (offsets G e)
        (fun i => c (x + ((offsets G e).get i).1) (y + ((offsets G e).get i).2))
        (G.nbhd.get i, 0)) = fun i => c (x + G.nbhd.get i) y := by
    funext i; rw [rd _ (m2 i)]; simp only [Int.add_zero]
  have r3 : (fun i : Fin e.window.length => look blank (offsets G e)
        (fun i => c (x + ((offsets G e).get i).1) (y + ((offsets G e).get i).2))
        (e.window.get i, -1)) = fun i => c (x + e.window.get i) (y-1) := by
    funext i; rw [rd _ (m3 i)]; rfl
  rw [r2, r3]
  simp only [Int.add_zero]
  rfl

/-! The five cases of the local rule that occur on the orbits below. -/

theorem core_own_fire (G : Line S) (e : Event S) (north : Sym S) (row up) :
    core G e fire north row up = fire := by
  simp [core, isFire, fire]

theorem core_north_fire (G : Line S) (e : Event S) (own : Sym S) (row up) :
    core G e own fire row up = fire := by
  simp [core, isFire, fire]

theorem core_blank (G : Line S) (e : Event S) (row up) :
    core G e blank blank row up = blank := by
  simp [core, isFire, blank, triggered]

theorem core_letter (G : Line S) (e : Event S) (s : S) (r : Fin G.nbhd.length → S) (up) :
    core G e (.inl s) blank (fun i => .inl (r i)) up = .inl (G.rule r) := by
  have all : allB _ (fun i : Fin G.nbhd.length => isLetter (Sum.inl (r i) : Sym S)) = true :=
    allB_true _ _ fun _ => rfl
  simp [core, isFire, blank, triggered, all, orElse]

theorem core_below (G : Line S) (e : Event S) (s : S) (row) (u : Fin e.window.length → S) :
    core G e blank (.inl s) row (fun i => .inl (u i)) = if e.test u then fire else blank := by
  have all : allB _ (fun i : Fin e.window.length => isLetter (Sum.inl (u i) : Sym S)) = true :=
    allB_true _ _ fun _ => rfl
  simp only [core, isFire, blank, triggered, all, orElse, Bool.false_or, Bool.true_and]

/-- The starting plane: the row on y = 0 and blanks elsewhere. -/
def initial (a : Int → S) : Config (Sym S) := fun x y => if y = 0 then .inl (a x) else blank

/-- The whole orbit. Row zero runs G forever. Rows above stay blank.
Below, the site (x, y) is an alarm exactly when the event held at x
at least y generations ago. -/
theorem orbit (G : Line S) (e : Event S) (a : Int → S) (t : Nat) :
    let c := iter (alarm G e).step t (initial a)
    (∀ x, c x 0 = .inl (iter G.step t a x)) ∧
    (∀ x y, y < 0 → c x y = blank) ∧
    (∀ x y, 0 < y → (∃ s : Nat, (s:Int) + y ≤ t ∧ e.holds (iter G.step s a) x = true) →
      c x y = fire) ∧
    (∀ x y, 0 < y → (¬∃ s : Nat, (s:Int) + y ≤ t ∧ e.holds (iter G.step s a) x = true) →
      c x y = blank) := by
  induction t with
  | zero =>
    refine ⟨fun x => rfl, fun x y hy => ?_, fun x y hy ⟨s, hs, _⟩ => ?_, fun x y hy _ => ?_⟩
    · have y0 : y ≠ 0 := by omega
      simp only [iter, initial, y0, ↓reduceIte]
    · omega
    · have y0 : y ≠ 0 := by omega
      simp only [iter, initial, y0, ↓reduceIte]
  | succ t ih =>
    obtain ⟨row0, above, lit, dark⟩ := ih
    dsimp only at row0 above lit dark ⊢
    rw [iter_add _ t 1]
    let c := iter (alarm G e).step t (initial a)
    change (∀ x, c x 0 = .inl (iter G.step t a x)) at row0
    change (∀ x y, y < 0 → c x y = blank) at above
    change (∀ x y, 0 < y → (∃ s : Nat, (s:Int) + y ≤ t ∧ e.holds (iter G.step s a) x = true) →
      c x y = fire) at lit
    change (∀ x y, 0 < y → (¬∃ s : Nat, (s:Int) + y ≤ t ∧ e.holds (iter G.step s a) x = true) →
      c x y = blank) at dark
    change (∀ x, (alarm G e).step c x 0 = .inl (iter G.step (t+1) a x)) ∧
      (∀ x y, y < 0 → (alarm G e).step c x y = blank) ∧
      (∀ x y, 0 < y → (∃ s : Nat, (s:Int) + y ≤ (t+1 : Nat) ∧
        e.holds (iter G.step s a) x = true) → (alarm G e).step c x y = fire) ∧
      (∀ x y, 0 < y → (¬∃ s : Nat, (s:Int) + y ≤ (t+1 : Nat) ∧
        e.holds (iter G.step s a) x = true) → (alarm G e).step c x y = blank)
    refine ⟨fun x => ?_, fun x y hy => ?_, fun x y hy hit => ?_, fun x y hy no => ?_⟩
    · rw [alarm_step, row0, above x (0-1) (by omega)]
      have r : (fun i : Fin G.nbhd.length => c (x + G.nbhd.get i) 0) =
          fun i => .inl (iter G.step t a (x + G.nbhd.get i)) := funext fun i => row0 _
      rw [r, core_letter, iter_add G.step t 1]
      rfl
    · rw [alarm_step, above x y hy, above x (y-1) (by omega), core_blank]
    · by_cases old : ∃ s : Nat, (s:Int) + y ≤ t ∧ e.holds (iter G.step s a) x = true
      · rw [alarm_step, lit x y hy old, core_own_fire]
      · by_cases one : y = 1
        · subst one
          obtain ⟨s, hs, hit⟩ := hit
          have st : s = t := by
            apply Classical.byContradiction
            intro ne
            exact old ⟨s, by omega, hit⟩
          subst st
          rw [alarm_step]
          simp only [Int.sub_self]
          rw [dark x 1 (by omega) old, row0]
          have r : (fun i : Fin e.window.length => c (x + e.window.get i) 0) =
              fun i => .inl (iter G.step s a (x + e.window.get i)) := funext fun i => row0 _
          rw [r, core_below]
          have : e.test (fun i => iter G.step s a (x + e.window.get i)) = true := hit
          rw [this]; rfl
        · obtain ⟨s, hs, hit⟩ := hit
          rw [alarm_step, lit x (y-1) (by omega) ⟨s, by omega, hit⟩, core_north_fire]
    · have old : ¬∃ s : Nat, (s:Int) + y ≤ t ∧ e.holds (iter G.step s a) x = true :=
        fun ⟨s, hs, hit⟩ => no ⟨s, by omega, hit⟩
      by_cases one : y = 1
      · subst one
        rw [alarm_step]
        simp only [Int.sub_self]
        rw [dark x 1 (by omega) old, row0]
        have r : (fun i : Fin e.window.length => c (x + e.window.get i) 0) =
            fun i => .inl (iter G.step t a (x + e.window.get i)) := funext fun i => row0 _
        rw [r, core_below]
        have : e.test (fun i => iter G.step t a (x + e.window.get i)) = false := by
          cases h : e.test (fun i => iter G.step t a (x + e.window.get i)) with
          | false => rfl
          | true => exact (no ⟨t, by omega, h⟩).elim
        rw [this]; rfl
      · have north : ¬∃ s : Nat, (s:Int) + (y-1) ≤ t ∧ e.holds (iter G.step s a) x = true :=
          fun ⟨s, hs, hit⟩ => no ⟨s, by omega, hit⟩
        rw [alarm_step, dark x y hy old, dark x (y-1) (by omega) north, core_blank]

/-- Until the event first holds, the plane is just the current row. -/
theorem quiet (G : Line S) (e : Event S) (a : Int → S) (never : ¬Occurs G e a) (t : Nat) :
    iter (alarm G e).step t (initial a) = initial (iter G.step t a) := by
  obtain ⟨row0, above, _, dark⟩ := orbit G e a t
  funext x y
  by_cases h0 : y = 0
  · subst h0; simp only [initial, ↓reduceIte]; exact row0 x
  · simp only [initial, h0, ↓reduceIte]
    by_cases neg : y < 0
    · exact above x y neg
    · exact dark x y (by omega) fun ⟨s, _, hit⟩ => never ⟨s, x, hit⟩

theorem least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, m < n → ¬P m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases e : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, pm⟩ := e
      exact ih m hm pm
    · exact ⟨n, hn, fun m hm pm => e ⟨m, hm, pm⟩⟩

/-- After the first occurrence in a column the alarm has a sharp lower end. -/
theorem ray (G : Line S) (e : Event S) (a : Int → S) (s : Nat) (x : Int)
    (hit : e.holds (iter G.step s a) x = true)
    (first : ∀ r, r < s → e.holds (iter G.step r a) x ≠ true) (m : Nat) :
    let c := iter (alarm G e).step (s + (m+1)) (initial a)
    (∀ y : Int, 0 < y → y ≤ (m:Int)+1 → c x y = fire) ∧
    (∀ y : Int, (m:Int)+1 < y → c x y = blank) := by
  obtain ⟨_, _, lit, dark⟩ := orbit G e a (s + (m+1))
  refine ⟨fun y hy le => lit x y hy ⟨s, by omega, hit⟩, fun y hy => dark x y (by omega) ?_⟩
  rintro ⟨r, hr, h⟩
  exact first r (by omega) h

/-! ### Block readout -/

theorem read_block {T : Type} {w : Int} (hw : 0 < w) (φ : T → Int → Int → β)
    {i j : Int} (hi : 0 ≤ i) (hi' : i < w) (hj : 0 ≤ j) (hj' : j < w)
    (c : Config T) (x k : Int) :
    enc w φ c (w*x+i) (w*k+j) = φ (c x k) i j := by
  simp only [enc, Int.mul_add_ediv_left _ _ (show w ≠ 0 by omega),
    Int.ediv_eq_zero_of_lt hi hi', Int.ediv_eq_zero_of_lt hj hj', Int.add_zero]
  rw [Int.add_comm (w*x), Int.add_comm (w*k), Int.add_mul_emod_self_left,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt hi hi', Int.emod_eq_of_lt hj hj']

theorem ediv_ne_zero {w : Int} (hw : 0 < w) (i : Int) (hi : i < 0 ∨ w ≤ i) : i / w ≠ 0 := by
  have := Int.emod_add_mul_ediv i w
  have := Int.emod_nonneg i (show w ≠ 0 by omega)
  have := Int.emod_lt_of_pos i hw
  intro e
  simp only [e, Int.mul_zero] at *
  omega

/-- The encoded starting plane is periodic outside the block row of the source. -/
theorem initial_strip {w : Int} (hw : 0 < w) (φ : Sym S → Int → Int → β) (a : Int → S) :
    StripPeriodic w w (enc w φ (initial a)) := by
  intro x y z hy hz same
  have y0 := ediv_ne_zero hw y hy
  have z0 := ediv_ne_zero hw z hz
  simp only [enc, initial, y0, z0, ↓reduceIte, same]

/-- Maximum height of the disturbed strip strictly before the next reset. -/
def height (w : Int) (R g : Nat) : Int := w + 2*↑(R*(g-1))

theorem spacing {w : Int} (hw : 0 < w) (R g : Nat) :
    ∃ m : Nat, 0 < m ∧ height w R g ≤ w*m ∧ w*m ≤ height w R g + w - 1 := by
  let z := height w R g + w - 1
  have h : w ≤ height w R g := by unfold height; omega
  have rem := Int.emod_nonneg z (show w ≠ 0 by omega)
  have lt := Int.emod_lt_of_pos z hw
  have div := Int.emod_add_mul_ediv z w
  have pos : 0 < z/w := by
    apply Int.le_ediv_of_mul_le hw (a := 1)
    rw [Int.one_mul]
    unfold z
    omega
  refine ⟨(z/w).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg (Int.le_of_lt pos)]
  unfold z at *
  omega

/-! ### The transfer theorem -/

/-- The host plane for a row: one block per letter in block row zero,
over a fixed doubly periodic tiling. -/
def plane (w : Int) (ψ : S → Int → Int → β) (τ : Int → Int → β) (a : Int → S) : Config β :=
  fun x y => if y / w = 0 then ψ (a (x / w)) (x % w) (y % w) else τ (x % w) (y % w)

theorem plane_eq (w : Int) (φ : Sym S → Int → Int → β) (a : Int → S) :
    enc w φ (initial a) = plane w (fun s => φ (.inl s)) (φ blank) a := by
  funext x y
  unfold enc initial plane
  split <;> rfl

/-- What the host does for a source and an event. The block side w, the
delay g, the blocks ψ, the tiling τ, the spacing D = w m and the colours
p ≠ q are fixed before the row. For every row, the host shows the block
of each letter of generation k at host step g k, in the block row of the
start, and the event occurs in the orbit of the row exactly if p, p, q, q
occurs in some column of the host orbit at spacing D, at any translate
and any time. An occurrence in generation s is seen by host step
g (s + m + 1). -/
def Transfers (F : Automaton β) (G : Line S) (e : Event S) : Prop :=
  ∃ (w : Int) (g m : Nat) (ψ : S → Int → Int → β) (τ : Int → Int → β) (p q : β),
    0 < w ∧ 0 < g ∧ 0 < m ∧ p ≠ q ∧
    height w (Route.radius F.nbhd) g ≤ w*m ∧ w*m ≤ height w (Route.radius F.nbhd) g + w - 1 ∧
    (∀ s t, (∀ i j, 0 ≤ i → i < w → 0 ≤ j → j < w → ψ s i j = ψ t i j) → s = t) ∧
    (∀ s, ∃ i j, 0 ≤ i ∧ i < w ∧ 0 ≤ j ∧ j < w ∧ ψ s i j ≠ τ i j) ∧
    (∀ (a : Int → S) (k : Nat) (x i j : Int), 0 ≤ i → i < w → 0 ≤ j → j < w →
      iter F.step (g*k) (plane w ψ τ a) (w*x+i) j = ψ (iter G.step k a x) i j) ∧
    (∀ a : Int → S, Occurs G e a ↔
      ∃ (t : Nat) (X Y : Int), ∀ r ∈ stamps (w*m) p q,
        iter F.step t (plane w ψ τ a) (X + r.1) (Y + r.2.1) = r.2.2) ∧
    (∀ (a : Int → S) (s : Nat) (x : Int), e.holds (iter G.step s a) x = true →
      ∃ (t : Nat) (X Y : Int), t ≤ g*(s+(m+1)) ∧ ∀ r ∈ stamps (w*m) p q,
        iter F.step t (plane w ψ τ a) (X + r.1) (Y + r.2.1) = r.2.2)

/-- **Transfer for any host that simulates the alarm automaton.** -/
theorem transfer_of_sim {F : Automaton β} {G : Line S} {e : Event S}
    (h : Sim F.step (alarm G e).step) : Transfers F G e := by
  obtain ⟨w, g, φ, hw, hg, inj, sim⟩ := h
  let R := Route.radius F.nbhd
  have diff : ∃ i j : Int, 0 ≤ i ∧ i < w ∧ 0 ≤ j ∧ j < w ∧ φ fire i j ≠ φ blank i j := by
    apply Classical.byContradiction
    intro bad
    have eq : (fire : Sym S) = blank := inj _ _ fun i j l r t b =>
      Classical.byContradiction fun ne => bad ⟨i,j,l,r,t,b,ne⟩
    cases eq
  obtain ⟨i, j, hi, hi', hj, hj', ne⟩ := diff
  obtain ⟨m, hm, lo, up⟩ := spacing hw R g
  have rounds (a : Int → S) (n : Nat) :
      iter F.step (g*n) (enc w φ (initial a)) = enc w φ (iter (alarm G e).step n (initial a)) :=
    iter_scaled sim n _
  -- a hit in generation s at site x puts the four samples on the host
  have positive (a : Int → S) (s : Nat) (x : Int) (hit : e.holds (iter G.step s a) x = true)
      (first : ∀ r, r < s → e.holds (iter G.step r a) x ≠ true) :
      ∀ r ∈ stamps (w*m) (φ fire i j) (φ blank i j),
        iter F.step (g*(s+(m+1))) (enc w φ (initial a)) (w*x+i + r.1) (w+j + r.2.1) = r.2.2 := by
    obtain ⟨onRay, beyond⟩ := ray G e a s x hit first m
    rw [rounds]
    have read := read_block (β := β) hw φ hi hi' hj hj'
      (iter (alarm G e).step (s+(m+1)) (initial a)) x
    simp only [stamps, List.forall_mem_cons, Int.add_zero]
    rw [show w+j+(w*m+w*m+w*m) = w*(1+(m:Int)+m+m)+j by simp [Int.mul_add]; omega,
        show w+j+(w*m+w*m) = w*(1+(m:Int)+m)+j by simp [Int.mul_add]; omega,
        show w+j+w*m = w*(1+(m:Int))+j by simp [Int.mul_add]; omega]
    exact ⟨by simpa using (read 1).trans (by rw [onRay 1 (by omega) (by omega)]),
      (read _).trans (by rw [onRay _ (by omega) (by omega)]),
      (read _).trans (by rw [beyond _ (by omega)]),
      (read _).trans (by rw [beyond _ (by omega)]), fun _ h => by cases h⟩
  refine ⟨w, g, m, fun s => φ (.inl s), φ blank, φ fire i j, φ blank i j,
    hw, hg, hm, ne, lo, up, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t eq
    have := inj (.inl s) (.inl t) eq
    cases this; rfl
  · intro s
    apply Classical.byContradiction
    intro bad
    have eq : (Sum.inl s : Sym S) = blank := inj _ _ fun i j l r t b =>
      Classical.byContradiction fun ne => bad ⟨i,j,l,r,t,b,ne⟩
    cases eq
  · intro a k x i j hi hi' hj hj'
    have read := read_block hw φ hi hi' hj hj' (iter (alarm G e).step k (initial a)) x 0
    rw [Int.mul_zero, Int.zero_add] at read
    rw [← plane_eq, rounds, read, (orbit G e a k).1 x]
  · intro a
    rw [← plane_eq]
    constructor
    · rintro ⟨t, x, hit⟩
      obtain ⟨s, hs, first⟩ := least (P := fun s => e.holds (iter G.step s a) x = true) ⟨t, hit⟩
      exact ⟨g*(s+(m+1)), w*x+i, w+j, positive a s x hs first⟩
    · rintro ⟨t, X, Y, seen⟩
      apply Classical.byContradiction
      intro never
      let u := t % g
      have hu : u < g := Nat.mod_lt _ hg
      have hdu : w + 2*↑(R*u) ≤ w*m := by
        have := Nat.mul_le_mul_left R (show u ≤ g-1 by omega)
        unfold height at lo
        omega
      apply exclude (vertical_radius F) (initial_strip hw φ (iter G.step (t/g) a)) u hdu
        ⟨m, rfl⟩ ne X Y
      rw [← quiet G e a never (t/g), ← rounds, ← iter_add, Nat.div_add_mod]
      exact seen
  · intro a s x hit
    rw [← plane_eq]
    obtain ⟨r, hr, first⟩ := least (P := fun s => e.holds (iter G.step s a) x = true) ⟨s, hit⟩
    have le : r ≤ s := by
      apply Classical.byContradiction
      intro lt
      exact first s (by omega) hit
    exact ⟨g*(r+(m+1)), w*x+i, w+j,
      Nat.mul_le_mul_left g (by omega), positive a r x hr first⟩

/-! ### Intrinsically universal hosts -/

/-- Renumber the states of any automaton. -/
def recode {T : Type} (a : Coded T) (B : Automaton T) : Automaton (Fin a.m) :=
  ⟨B.nbhd, fun w => a.enc (B.rule fun i => a.dec (w i))⟩

theorem recode_runs {T : Type} (a : Coded T) (B : Automaton T) :
    Runs (recode a B).step B.step 1 1 := by
  apply Runs.cellwise a.enc (fun s t e => by rw [← a.dec_enc s, e, a.dec_enc]) 1 (by decide)
  intro c
  funext x y
  simp only [iter, Automaton.step, recode, a.dec_enc]

def codedBool : Coded Bool :=
  ⟨2, fun b => if b then 1 else 0, fun i => i.val == 1, fun b => by cases b <;> rfl⟩

/-- **Source-independent transfer.** An intrinsically universal host
transfers every local event of every one-dimensional cellular automaton
on a finite alphabet, from every starting row. -/
theorem transfer {F : Automaton β} (universal : IntrinsicallyUniversal F)
    (code : Coded S) (G : Line S) (e : Event S) : Transfers F G e :=
  transfer_of_sim (Sim.trans (universal _ (recode (code.sum codedBool) (alarm G e)))
    ⟨1, 1, recode_runs _ _⟩)

theorem transfer_fin {F : Automaton β} (universal : IntrinsicallyUniversal F)
    {q : Nat} (G : Line (Fin q)) (e : Event (Fin q)) : Transfers F G e :=
  transfer universal (Coded.fin q) G e

/-- The elementary cellular automaton with a given Wolfram number:
the triple (l, m, r) selects bit 4l + 2m + r. -/
def eca (n : Nat) : Line Bool :=
  ⟨[-1, 0, 1], fun v => n.testBit
    (4 * (v ⟨0, by decide⟩).toNat + 2 * (v ⟨1, by decide⟩).toNat + (v ⟨2, by decide⟩).toNat)⟩

theorem eca_step (n : Nat) (a : Int → Bool) (x : Int) :
    (eca n).step a x = n.testBit (4 * (a (x-1)).toNat + 2 * (a x).toNat + (a (x+1)).toNat) := by
  show n.testBit (4 * (a (x + -1)).toNat + 2 * (a (x + 0)).toNat + (a (x + 1)).toNat) = _
  simp only [Int.add_zero, Int.sub_eq_add_neg]

/-- Every finite pattern of every elementary rule, from every starting row. -/
theorem transfer_eca {F : Automaton β} (universal : IntrinsicallyUniversal F)
    (n : Nat) (l : List (Int × Bool)) :
    Transfers F (eca n) (Event.pattern l) :=
  transfer universal codedBool _ _

#print axioms exclude
#print axioms transfer_of_sim
#print axioms transfer
#print axioms transfer_eca

end CA.Transfer
