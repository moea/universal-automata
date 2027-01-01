/-
Transfer of pattern occurrence for planar sources.

Part 1. Let a host simulate an automaton B that has a fixed state q, a
state that is constant in time where it fills the plane, and let no other
state of a given orbit of B have this property. Then the host shows a large
rectangle filled with the block of q only if q occurs in the orbit of B.

Part 2. For a planar automaton and a finite pattern there is an automaton in
which the states of the source move as isolated tokens over a ground of
quiet cells. The ground turns into q after an occurrence of the pattern and
never otherwise. The tokens are not disturbed. The spacing of the tokens is
a parameter of the starting configuration and not of the automaton, so it
can be chosen after the host has been given its block code.

Part 3. Every intrinsically universal host transfers every finite pattern of
every planar automaton to a filled rectangle.
-/
import Universal.WideTransfer
namespace CA.Wide
open CA.Transfer
set_option linter.unusedSectionVars false

variable {β T : Type}

/-! ### Part 1. A fixed state that is missing from an orbit -/

/-- Two configurations agree on the rectangle [x0, x1) × [y0, y1). -/
def Agree (x0 x1 y0 y1 : Int) (c d : Config β) : Prop :=
  ∀ x y, x0 ≤ x → x < x1 → y0 ≤ y → y < y1 → c x y = d x y

theorem Agree.step (F : Automaton β) {x0 x1 y0 y1 : Int} {c d : Config β}
    (h : Agree x0 x1 y0 y1 c d) (R : Int) (hR : R = Route.radius F.nbhd) :
    Agree (x0+R) (x1-R) (y0+R) (y1-R) (F.step c) (F.step d) := by
  intro x y a b a' b'
  apply congrArg F.rule
  funext k
  have := Route.radius_bound F.nbhd _ (List.get_mem F.nbhd k)
  have := Route.radius_pos F.nbhd
  exact h _ _ (by omega) (by omega) (by omega) (by omega)

theorem Agree.iter (F : Automaton β) (R : Int) (hR : R = Route.radius F.nbhd) (n : Nat) :
    ∀ {x0 x1 y0 y1 : Int} {c d : Config β}, Agree x0 x1 y0 y1 c d →
      Agree (x0+R*n) (x1-R*n) (y0+R*n) (y1-R*n) (iter F.step n c) (iter F.step n d) := by
  induction n with
  | zero =>
    intro x0 x1 y0 y1 c d h x y a b a' b'
    exact h x y (by simpa using a) (by simpa using b) (by simpa using a') (by simpa using b')
  | succ n ih =>
    intro x0 x1 y0 y1 c d h x y a b a' b'
    have e : R * ((n+1 : Nat) : Int) = R*n + R := by rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
    rw [e] at a b a' b'
    exact ih (h.step F R hR) x y (by omega) (by omega) (by omega) (by omega)

def const (q : T) : Config T := fun _ _ => q

theorem encRect_inj {W H : Int} {φ : T → Int → Int → β} (hW : 0 < W) (hH : 0 < H)
    (inj : RectInjective W H φ) {s t : T} (e : encRect W H φ (const s) = encRect W H φ (const t)) :
    s = t := by
  apply inj
  intro i j hi hi' hj hj'
  have := congrFun (congrFun e (W*0+i)) (H*0+j)
  rwa [read_rect hW hH φ hi hi' hj hj', read_rect hW hH φ hi hi' hj hj'] at this

/-- **A large rectangle of a fixed state.** If q is fixed and no state of
the orbit of c under B is fixed, then the host orbit of the encoding of c
never shows m × m blocks of q, whatever the translate. -/
theorem no_patch {F : Automaton β} {B : Automaton T} {W H : Int} {g : Nat} {v : Int × Int}
    {φ : T → Int → Int → β} (r : Runs F B W H g v φ) {q : T} (fixed : B.step (const q) = const q)
    {c : Config T}
    (moving : ∀ k x y, B.step (const (iter B.step k c x y)) ≠ const (iter B.step k c x y))
    {P K : Int} (hP : 2*(Route.radius F.nbhd*g) + 2*W ≤ P) (hK : 2*(Route.radius F.nbhd*g) + 2*H ≤ K)
    (t : Nat) (X Y : Int)
    (seen : ∀ i j, 0 ≤ i → i < P → 0 ≤ j → j < K →
      iter F.step t (encRect W H φ c) (X+i) (Y+j) = φ q (i % W) (j % H)) : False := by
  have hW := r.width
  have hH := r.height
  obtain ⟨R, eR⟩ : ∃ R : Int, R = Route.radius F.nbhd := ⟨_, rfl⟩
  have hR : 0 < R := by rw [eR]; exact Int.natCast_pos.mpr (Route.radius_pos F.nbhd)
  rw [← eR] at hP hK
  let k := t / g
  let u := t % g
  have hu : u < g := Nat.mod_lt _ r.delay
  have split : t + (g-u) = g*(k+1) := by
    have := Nat.div_add_mod t g
    rw [Nat.mul_succ]
    show t + (g - t % g) = g*(t/g) + g
    have hu' : t % g < g := hu
    omega
  let s : Int × Int := (-X, -Y)
  let p := shift s (encRect W H φ (const q))
  -- the host agrees with a translate of the plane filled with q
  have box : Agree X (X+P) Y (Y+K) (iter F.step t (encRect W H φ c)) p := by
    intro x y a b a' b'
    have := seen (x-X) (y-Y) (by omega) (by omega) (by omega) (by omega)
    rw [show X+(x-X) = x by omega, show Y+(y-Y) = y by omega] at this
    exact this
  have later := box.iter F R eR (g-u)
  rw [← iter_add, split] at later
  let w := times (k+1) v
  let ρ := shift w (iter F.step (g-u) p)
  have le : R*((g-u : Nat) : Int) ≤ R*g :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hR)
  -- a whole block of the next generation lies in the smaller rectangle
  have block : ∃ a b, ∀ i j, 0 ≤ i → i < W → 0 ≤ j → j < H →
      ρ (W*a+i) (H*b+j) = φ (iter B.step (k+1) c a b) i j := by
    have a1 := Int.emod_add_mul_ediv (X + R*g - w.1 + (W-1)) W
    have a2 := Int.emod_nonneg (X + R*g - w.1 + (W-1)) (show W ≠ 0 by omega)
    have a3 := Int.emod_lt_of_pos (X + R*g - w.1 + (W-1)) hW
    have b1 := Int.emod_add_mul_ediv (Y + R*g - w.2 + (H-1)) H
    have b2 := Int.emod_nonneg (Y + R*g - w.2 + (H-1)) (show H ≠ 0 by omega)
    have b3 := Int.emod_lt_of_pos (Y + R*g - w.2 + (H-1)) hH
    revert a1 a2 a3 b1 b2 b3
    generalize (X + R*g - w.1 + (W-1)) / W = a
    generalize (Y + R*g - w.2 + (H-1)) / H = b
    intro a1 a2 a3 b1 b2 b3
    refine ⟨a, b, fun i j hi hi' hj hj' => ?_⟩
    have e := later (W*a+i+w.1) (H*b+j+w.2) (by omega) (by omega) (by omega) (by omega)
    have f := congrFun (congrFun (r.rounds (k+1) c) (W*a+i)) (H*b+j)
    rw [read_rect hW hH φ hi hi' hj hj'] at f
    exact e.symm.trans f
  obtain ⟨a, b, same⟩ := block
  let z := iter B.step (k+1) c a b
  -- periodicity extends the block to the plane
  have full : ρ = encRect W H φ (const z) := by
    have per : ∀ x y, ρ x y = ρ (W*a + x % W) (H*b + y % H) := by
      intro x y
      let d : Int × Int := (W*a + x % W - x, H*b + y % H - y)
      have m1 : (d.1) % W = 0 := by
        have := Int.emod_add_mul_ediv x W
        have e : d.1 = W*(a - x/W) := by show W*a + x % W - x = _; rw [Int.mul_sub]; omega
        rw [e, Int.mul_emod_right]
      have m2 : (d.2) % H = 0 := by
        have := Int.emod_add_mul_ediv y H
        have e : d.2 = H*(b - y/H) := by show H*b + y % H - y = _; rw [Int.mul_sub]; omega
        rw [e, Int.mul_emod_right]
      have inv : shift d (encRect W H φ (const q)) = encRect W H φ (const q) := by
        funext x' y'
        show φ q ((x'+d.1) % W) ((y'+d.2) % H) = φ q (x' % W) (y' % H)
        rw [← Int.add_emod_emod x', m1, Int.add_zero, ← Int.add_emod_emod y', m2, Int.add_zero]
      have inv' : shift d ρ = ρ := by
        show shift d (shift w (iter F.step (g-u) (shift s _))) = shift w (iter F.step (g-u) (shift s _))
        rw [iter_shift, shift_shift, shift_shift, shift_shift]
        conv => rhs; rw [← inv, iter_shift, shift_shift]
        congr 1
        ext <;> simp only [] <;> omega
      have := congrFun (congrFun inv' x) y
      rw [← this]
      show ρ (x+d.1) (y+d.2) = _
      congr 1 <;> (simp only [d]; omega)
    funext x y
    rw [per, same _ _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hW)
      (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hH)]
    rfl
  -- so the plane filled with z is fixed as well
  have stay : shift v (iter F.step g ρ) = ρ := by
    have e := r.sim (const q)
    rw [fixed] at e
    show shift v (iter F.step g (shift w (iter F.step (g-u) (shift s _))))
       = shift w (iter F.step (g-u) (shift s _))
    rw [iter_shift, ← iter_add, Nat.add_comm, iter_add, iter_shift, iter_shift, iter_shift]
    conv => rhs; rw [← e, iter_shift]
    rw [shift_shift, shift_shift, shift_shift, shift_shift]
    congr 1
    ext <;> simp only [] <;> omega
  rw [full, r.sim] at stay
  apply moving (k+1) a b
  show B.step (const z) = const z
  funext x y
  -- compare the blocks of the two configurations
  apply r.inj
  intro i j hi hi' hj hj'
  have := congrFun (congrFun stay (W*x+i)) (H*y+j)
  rwa [read_rect hW hH φ hi hi' hj hj', read_rect hW hH φ hi hi' hj hj'] at this

/-! ### Part 2. Tokens over a ground that carries an alarm -/

/-- An automaton whose rule may read its neighbourhood at named offsets. -/
def ofLocal (d : T) (L : List (Int × Int)) (core : (Int × Int → T) → T) : Automaton T :=
  ⟨L, fun w => core (look d L w)⟩

theorem ofLocal_step (d : T) (L : List (Int × Int)) (core : (Int × Int → T) → T)
    (loc : ∀ g g', (∀ p ∈ L, g p = g' p) → core g = core g') (c : Config T) (x y : Int) :
    (ofLocal d L core).step c x y = core fun p => c (x + p.1) (y + p.2) :=
  loc _ _ fun p hp => look_get d (fun p => c (x + p.1) (y + p.2)) L p hp

variable {S : Type}

/-- A slot holds a letter of the source or is empty. -/
abbrev Slot (S : Type) := S ⊕ Fin 1

def filled : Slot S → Bool
  | .inl _ => true
  | .inr _ => false

def orElse (d : S) : Slot S → S
  | .inl s => s
  | .inr _ => d

/-- A cell: whether it is a station, a clock that shows 0 or 1, or 2 for the
alarm, and slots for tokens: one for the beat, one for each offset read by
the source and one for each site of the pattern. -/
abbrev Cell (S : Type) (a b : Nat) := Bool × Fin 3 × Slot S × (Fin a → Slot S) × (Fin b → Slot S)

namespace Cell
variable {a b : Nat}
def mark (c : Cell S a b) : Bool := c.1
def clock (c : Cell S a b) : Fin 3 := c.2.1
def beat (c : Cell S a b) : Slot S := c.2.2.1
def row (c : Cell S a b) : Fin a → Slot S := c.2.2.2.1
def pat (c : Cell S a b) : Fin b → Slot S := c.2.2.2.2

theorem ext {c d : Cell S a b} (h1 : c.mark = d.mark) (h2 : c.clock = d.clock) (h3 : c.beat = d.beat)
    (h4 : c.row = d.row) (h5 : c.pat = d.pat) : c = d := by
  obtain ⟨_, _, _, _, _⟩ := c
  obtain ⟨_, _, _, _, _⟩ := d
  cases h1; cases h2; cases h3; cases h4; cases h5; rfl
end Cell

/-- A station that holds the letter s. -/
def station (a b : Nat) (s : S) : Cell S a b := ⟨true, 0, .inl s, fun _ => .inl s, fun _ => .inl s⟩
/-- Quiet ground. -/
def ground (S : Type) (a b : Nat) : Cell S a b := ⟨false, 0, .inr 0, fun _ => .inr 0, fun _ => .inr 0⟩
/-- Ground with the alarm. -/
def alarmed (S : Type) (a b : Nat) : Cell S a b := ⟨false, 2, .inr 0, fun _ => .inr 0, fun _ => .inr 0⟩

def codedCell (code : Coded S) (a b : Nat) : Coded (Cell S a b) :=
  let slot := code.sum (Coded.fin 1)
  codedBool.prod ((Coded.fin 3).prod (slot.prod ((slot.vector a).prod (slot.vector b))))

/-- The clock alternates, and the alarm is permanent. -/
def flip : Fin 3 → Fin 3 := fun i => if i = 0 then 1 else if i = 1 then 0 else 2

section
variable [DecidableEq S] (B : Automaton S) (l : List (Int × Int × S))

abbrev Tok := Cell S B.nbhd.length l.length

/-- The offsets at distance at most two. -/
def near : List (Int × Int) :=
  [-2,-1,0,1,2].flatMap fun i => [-2,-1,0,1,2].map fun j => (i,j)

theorem mem_near {p : Int × Int} : p ∈ near ↔ -2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 := by
  obtain ⟨i, j⟩ := p
  constructor
  · intro h
    simp only [near, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨i', hi, j', hj, rfl, rfl⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    simp only []
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [near, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    simp only [] at h1 h2 h3 h4
    refine ⟨i, ?_, j, ?_, rfl, rfl⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega

/-- Every slot moves: the token for the offset p comes from the cell at p. -/
def beatAt (g : Int × Int → Tok B l) (p : Int × Int) : Slot S := (g (p.1 + 1, p.2)).beat
def rowAt (g : Int × Int → Tok B l) (p : Int × Int) : Fin B.nbhd.length → Slot S :=
  fun i => (g (p.1 + (B.nbhd.get i).1, p.2 + (B.nbhd.get i).2)).row i
def patAt (g : Int × Int → Tok B l) (p : Int × Int) : Fin l.length → Slot S :=
  fun j => (g (p.1 + (l.get j).1, p.2 + (l.get j).2.1)).pat j

/-- The cell at p is a station that is about to complete a generation in which the pattern is present at it. -/
def found (g : Int × Int → Tok B l) (p : Int × Int) : Bool :=
  (g p).mark && filled (beatAt B l g p) &&
    allB _ fun j => decide (patAt B l g p j = .inl (l.get j).2.2)

def groundClock (g : Int × Int → Tok B l) : Fin 3 :=
  if (near.any fun q => decide ((g q).clock = 2)) || found B l g (-1,-1) then 2 else flip (g (0,0)).clock

def tokenRule (g : Int × Int → Tok B l) : Tok B l :=
  if (g (0,0)).mark then
    match beatAt B l g (0,0) with
    | .inl s =>
      let new := B.rule fun i => orElse s (rowAt B l g (0,0) i)
      ⟨true, flip (g (0,0)).clock, .inl new, fun _ => .inl new, fun _ => .inl new⟩
    | .inr z => ⟨true, flip (g (0,0)).clock, .inr z, rowAt B l g (0,0), patAt B l g (0,0)⟩
  else ⟨false, groundClock B l g, beatAt B l g (0,0), rowAt B l g (0,0), patAt B l g (0,0)⟩

def reads (p : Int × Int) : List (Int × Int) :=
  p :: (p.1 + 1, p.2) :: (B.nbhd.map (fun q => (p.1 + q.1, p.2 + q.2)) ++
    l.map fun r => (p.1 + r.1, p.2 + r.2.1))

/-- **The token automaton.** -/
def tokens : Automaton (Tok B l) :=
  ofLocal (ground S _ _) (near ++ (reads B l (0,0) ++ reads B l (-1,-1))) (tokenRule B l)

theorem tokens_step (c : Config (Tok B l)) (x y : Int) :
    (tokens B l).step c x y = tokenRule B l fun p => c (x + p.1) (y + p.2) := by
  apply ofLocal_step
  intro g g' h
  have own (p : Int × Int) (hp : ∀ q ∈ reads B l p, g q = g' q) :
      g p = g' p ∧ beatAt B l g p = beatAt B l g' p ∧ rowAt B l g p = rowAt B l g' p ∧
        patAt B l g p = patAt B l g' p := by
    refine ⟨hp _ List.mem_cons_self, ?_, ?_, ?_⟩
    · unfold beatAt; rw [hp _ (List.mem_cons_of_mem _ List.mem_cons_self)]
    · funext i; unfold rowAt
      rw [hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩))))]
    · funext i; unfold patAt
      rw [hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩))))]
  obtain ⟨a1, a2, a3, a4⟩ := own (0,0) fun q hq => h q (List.mem_append_right _ (List.mem_append_left _ hq))
  obtain ⟨b1, b2, _, b4⟩ := own (-1,-1) fun q hq => h q (List.mem_append_right _ (List.mem_append_right _ hq))
  have n : (near.any fun q => decide ((g q).clock = 2)) = near.any fun q => decide ((g' q).clock = 2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨q, hq, e⟩ <;> refine ⟨q, hq, ?_⟩
    · rw [← h q (List.mem_append_left _ hq)]; exact e
    · rw [h q (List.mem_append_left _ hq)]; exact e
  unfold tokenRule groundClock found
  rw [a1, a2, a3, a4, b1, b2, b4, n]

/-- Seen from (x, y). -/
def view (d : Config T) (x y : Int) : Int × Int → T := fun p => d (x + p.1) (y + p.2)

/-- The letter of the source that stands at (x, y), if this is a station. -/
def tok (N : Nat) (c : Config S) (x y : Int) : Slot S :=
  if x % N = 0 ∧ y % N = 0 then .inl (c (x / N) (y / N)) else .inr 0

/-- **The starting configuration:** stations at distance N on quiet ground. -/
def layout (N : Nat) (a b : Nat) (c : Config S) : Config (Cell S a b) := fun x y =>
  if x % N = 0 ∧ y % N = 0 then station a b (c (x / N) (y / N)) else ground S a b

/-- The tokens of c after t steps, where t is less than N. -/
structure Inv (N : Nat) (c : Config S) (t : Nat) (d : Config (Tok B l)) : Prop where
  mark : ∀ x y, (d x y).mark = decide (x % N = 0 ∧ y % N = 0)
  beat : ∀ x y, (d x y).beat = tok N c (x + t) y
  row : ∀ x y i, (d x y).row i = tok N c (x + t * (B.nbhd.get i).1) (y + t * (B.nbhd.get i).2)
  pat : ∀ x y j, (d x y).pat j = tok N c (x + t * (l.get j).1) (y + t * (l.get j).2.1)
  clock : ∀ x y : Int, x % N = 0 ∧ y % N = 0 → (d x y).clock = if t % 2 = 0 then 0 else 1

theorem layout_inv (N : Nat) (c : Config S) : Inv B l N c 0 (layout N _ _ c) := by
  constructor
  · intro x y; unfold layout; split <;> simp_all [station, ground, Cell.mark]
  · intro x y; unfold layout tok; simp only [Int.natCast_zero, Int.add_zero]
    split <;> rfl
  · intro x y i; unfold layout tok; simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero]
    split <;> rfl
  · intro x y i; unfold layout tok; simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero]
    split <;> rfl
  · intro x y h; unfold layout; rw [ite_eq_left h]; rfl

variable {B l} {N : Nat} {c : Config S} {t : Nat} {d : Config (Tok B l)}

theorem Inv.beatAt (h : Inv B l N c t d) (x y : Int) (p : Int × Int) :
    beatAt B l (view d x y) p = tok N c (x + p.1 + (t+1 : Nat)) (y + p.2) := by
  show (d (x + (p.1+1)) (y + p.2)).beat = _
  rw [h.beat]; congr 1; omega

theorem Inv.rowAt (h : Inv B l N c t d) (x y : Int) (p : Int × Int) (i : Fin B.nbhd.length) :
    rowAt B l (view d x y) p i
      = tok N c (x + p.1 + (t+1 : Nat) * (B.nbhd.get i).1) (y + p.2 + (t+1 : Nat) * (B.nbhd.get i).2) := by
  show (d (x + (p.1 + (B.nbhd.get i).1)) (y + (p.2 + (B.nbhd.get i).2))).row i = _
  rw [h.row, Int.natCast_succ, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
  congr 1 <;> omega

theorem Inv.patAt (h : Inv B l N c t d) (x y : Int) (p : Int × Int) (i : Fin l.length) :
    patAt B l (view d x y) p i
      = tok N c (x + p.1 + (t+1 : Nat) * (l.get i).1) (y + p.2 + (t+1 : Nat) * (l.get i).2.1) := by
  show (d (x + (p.1 + (l.get i).1)) (y + (p.2 + (l.get i).2.1))).pat i = _
  rw [h.pat, Int.natCast_succ, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
  congr 1 <;> omega

theorem flip_parity (t : Nat) : flip (if t % 2 = 0 then 0 else 1) = if (t+1) % 2 = 0 then 0 else 1 := by
  rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl

/-- A token that has moved by less than N stands at no station. -/
theorem tok_short {x y : Int} (hx : x % N = 0) (h0 : 0 < t) (hN : t < N) :
    tok N c (x + t) y = .inr 0 := by
  unfold tok
  rw [ite_eq_right]
  rintro ⟨h, _⟩
  rw [Int.add_emod, hx, Int.zero_add, Int.emod_emod, Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

/-- A token that has moved by N times its offset. -/
theorem tok_full (hN : 0 < N) (x y p q : Int) :
    tok N c (x + N * p) (y + N * q)
      = if x % N = 0 ∧ y % N = 0 then .inl (c (x / N + p) (y / N + q)) else .inr 0 := by
  have : (N : Int) ≠ 0 := by omega
  unfold tok
  rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ this,
    Int.add_mul_ediv_left _ _ this]

theorem view_origin (d : Config T) (x y : Int) : view d x y (0,0) = d x y := by
  show d (x+0) (y+0) = d x y
  rw [Int.add_zero, Int.add_zero]

theorem tokens_view (d : Config (Tok B l)) (x y : Int) :
    (tokens B l).step d x y = tokenRule B l (view d x y) := tokens_step B l d x y

/-- While the tokens are on their way nothing else happens. -/
theorem Inv.next (h : Inv B l N c t d) (ht : t + 1 < N) :
    Inv B l N c (t+1) ((tokens B l).step d) := by
  have b0 (x y : Int) : Wide.beatAt B l (view d x y) (0,0) = tok N c (x + (t+1 : Nat)) y := by
    rw [h.beatAt]; simp only [Int.add_zero]
  have key (x y : Int) : (tokens B l).step d x y =
      ⟨(d x y).mark, if (d x y).mark then flip (d x y).clock else groundClock B l (view d x y),
        tok N c (x + (t+1 : Nat)) y, Wide.rowAt B l (view d x y) (0,0), Wide.patAt B l (view d x y) (0,0)⟩ := by
    rw [tokens_view, tokenRule, view_origin, b0]
    cases m : (d x y).mark with
    | false => rfl
    | true =>
      have hx : x % N = 0 := by have := h.mark x y; rw [m] at this; exact (of_decide_eq_true this.symm).1
      rw [tok_short hx (by omega) ht]; rfl
  constructor
  · intro x y; rw [key]; exact h.mark x y
  · intro x y; rw [key]; rfl
  · intro x y i; rw [key]
    show Wide.rowAt B l (view d x y) (0,0) i = _
    rw [h.rowAt]; simp only [Int.add_zero]
  · intro x y i; rw [key]
    show Wide.patAt B l (view d x y) (0,0) i = _
    rw [h.patAt]; simp only [Int.add_zero]
  · intro x y g; rw [key]
    have m : (d x y).mark = true := by rw [h.mark]; exact decide_eq_true g
    show (if (d x y).mark = true then flip (d x y).clock else _) = _
    rw [ite_eq_left m, h.clock x y g, flip_parity]

/-- After N steps every station has the letter of the next generation. -/
theorem Inv.last (h : Inv B l N c t d) (ht : t + 1 = N) (even : N % 2 = 0) :
    Inv B l N (B.step c) 0 ((tokens B l).step d) := by
  have pos : 0 < N := by omega
  have b0 (x y : Int) : Wide.beatAt B l (view d x y) (0,0)
      = if x % N = 0 ∧ y % N = 0 then .inl (c (x / N + 1) (y / N + 0)) else .inr 0 := by
    rw [h.beatAt, ← tok_full pos, ht]; simp only [Int.add_zero, Int.mul_one, Int.mul_zero]
  have r0 (x y : Int) (i) : Wide.rowAt B l (view d x y) (0,0) i
      = if x % N = 0 ∧ y % N = 0 then .inl (c (x / N + (B.nbhd.get i).1) (y / N + (B.nbhd.get i).2)) else .inr 0 := by
    rw [h.rowAt, ← tok_full pos, ht]; simp only [Int.add_zero]
  have p0 (x y : Int) (i) : Wide.patAt B l (view d x y) (0,0) i
      = if x % N = 0 ∧ y % N = 0 then .inl (c (x / N + (l.get i).1) (y / N + (l.get i).2.1)) else .inr 0 := by
    rw [h.patAt, ← tok_full pos, ht]; simp only [Int.add_zero]
  have atStation (x y : Int) (g : x % N = 0 ∧ y % N = 0) : (tokens B l).step d x y
      = ⟨true, 0, .inl (B.step c (x/N) (y/N)), fun _ => .inl (B.step c (x/N) (y/N)),
          fun _ => .inl (B.step c (x/N) (y/N))⟩ := by
    have m : (d x y).mark = true := by rw [h.mark]; exact decide_eq_true g
    have new : (B.rule fun i => orElse (c (x/N+1) (y/N+0)) (Wide.rowAt B l (view d x y) (0,0) i))
        = B.step c (x/N) (y/N) := by
      apply congrArg B.rule
      funext i
      rw [r0, ite_eq_left g]; rfl
    rw [tokens_view, tokenRule, view_origin, ite_eq_left m, b0, ite_eq_left g]
    show (⟨true, flip (d x y).clock, .inl (B.rule _), fun _ => .inl (B.rule _), fun _ => .inl (B.rule _)⟩ : Tok B l) = _
    rw [new, h.clock x y g, flip_parity, ite_eq_left (by omega)]
  have atGround (x y : Int) (g : ¬(x % N = 0 ∧ y % N = 0)) : (tokens B l).step d x y
      = ⟨false, groundClock B l (view d x y), .inr 0, fun _ => .inr 0, fun _ => .inr 0⟩ := by
    have m : ¬((d x y).mark = true) := by rw [h.mark]; simpa using g
    have r1 : Wide.rowAt B l (view d x y) (0,0) = fun _ => .inr 0 := by funext i; rw [r0, ite_eq_right g]
    have p1 : Wide.patAt B l (view d x y) (0,0) = fun _ => .inr 0 := by funext i; rw [p0, ite_eq_right g]
    rw [tokens_view, tokenRule, view_origin, ite_eq_right m, b0, ite_eq_right g, r1, p1]
  have t0 (x y : Int) : tok N (B.step c) x y
      = if x % N = 0 ∧ y % N = 0 then .inl (B.step c (x/N) (y/N)) else .inr 0 := rfl
  constructor
  · intro x y
    by_cases g : x % N = 0 ∧ y % N = 0
    · rw [atStation x y g]; exact (decide_eq_true g).symm
    · rw [atGround x y g]; exact (decide_eq_false g).symm
  all_goals simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero, t0]
  · intro x y
    by_cases g : x % N = 0 ∧ y % N = 0
    · rw [atStation x y g, ite_eq_left g]; rfl
    · rw [atGround x y g, ite_eq_right g]; rfl
  · intro x y i
    by_cases g : x % N = 0 ∧ y % N = 0
    · rw [atStation x y g, ite_eq_left g]; rfl
    · rw [atGround x y g, ite_eq_right g]; rfl
  · intro x y i
    by_cases g : x % N = 0 ∧ y % N = 0
    · rw [atStation x y g, ite_eq_left g]; rfl
    · rw [atGround x y g, ite_eq_right g]; rfl
  · intro x y g
    rw [atStation x y g]; rfl

/-! The alarm. -/

/-- The pattern occurs in the plane c. -/
def PresentPlane (l : List (Int × Int × S)) (c : Config S) : Prop := ∃ X Y, occursAt l c X Y

/-- No cell shows the alarm. -/
def Quiet (d : Config (Tok B l)) : Prop := ∀ x y, (d x y).clock ≠ 2

theorem flip_two {i : Fin 3} (h : i ≠ 2) : flip i ≠ 2 ∧ flip i ≠ i := by revert i; decide

theorem Inv.found_iff (h : Inv B l N c t d) (ht : t + 1 = N) (x y : Int) :
    found B l (view d x y) (-1,-1) = true ↔
      ((x + -1) % N = 0 ∧ (y + -1) % N = 0) ∧ occursAt l c ((x + -1) / N) ((y + -1) / N) := by
  have pos : 0 < N := by omega
  have m : (view d x y (-1,-1)).mark = decide ((x + -1) % N = 0 ∧ (y + -1) % N = 0) := h.mark _ _
  unfold found
  rw [m, h.beatAt, ht]
  have b := tok_full (c := c) pos (x + -1) (y + -1) 1 0
  rw [Int.mul_one, Int.mul_zero, Int.add_zero] at b
  show (_ && filled (tok N c (x + -1 + N) (y + -1)) && _) = true ↔ _
  rw [b]
  by_cases g : (x + -1) % (N:Int) = 0 ∧ (y + -1) % (N:Int) = 0
  · rw [ite_eq_left g, decide_eq_true g]
    simp only [filled, Bool.true_and, allB_iff, decide_eq_true_eq, g, true_and, and_self]
    have e (j : Fin l.length) : Wide.patAt B l (view d x y) (-1,-1) j
        = .inl (c ((x + -1)/N + (l.get j).1) ((y + -1)/N + (l.get j).2.1)) := by
      rw [h.patAt, ht]
      show tok N c (x + -1 + N * _) (y + -1 + N * _) = _
      rw [tok_full pos, ite_eq_left g]
    constructor
    · intro k r hr
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hr
      have := k j
      rw [e] at this
      exact Sum.inl.inj this
    · intro k j
      rw [e, k _ (List.get_mem _ _)]
  · rw [ite_eq_right g, decide_eq_false g]
    simp [g]

theorem Inv.quiet_next (h : Inv B l N c t d) (ht : t + 1 < N) (q : Quiet d) :
    Quiet ((tokens B l).step d) := by
  intro x y
  have no : found B l (view d x y) (-1,-1) = false := by
    unfold found
    cases m : (view d x y (-1,-1)).mark with
    | false => rfl
    | true =>
      have m' : (d (x + -1) (y + -1)).mark = true := m
      rw [h.mark] at m'
      have hx := (of_decide_eq_true m').1
      have b : Wide.beatAt B l (view d x y) (-1,-1) = .inr 0 := by
        rw [h.beatAt]; exact tok_short hx (by omega) ht
      rw [b]; rfl
  exact quiet_step q no
where
  quiet_step {d : Config (Tok B l)} {x y : Int} (q : Quiet d) (no : found B l (view d x y) (-1,-1) = false) :
      ((tokens B l).step d x y).clock ≠ 2 := by
    have n : (near.any fun q => decide ((view d x y q).clock = 2)) = false := by
      rw [List.any_eq_false]
      intro p _
      rw [decide_eq_true_eq]
      exact q _ _
    have f := (flip_two (q x y)).1
    rw [tokens_view, tokenRule, view_origin]
    split
    · split <;> exact f
    · show groundClock B l (view d x y) ≠ 2
      unfold groundClock
      rw [n, no, view_origin]; exact f

theorem Inv.quiet_last (h : Inv B l N c t d) (ht : t + 1 = N) (q : Quiet d)
    (absent : ¬PresentPlane l c) : Quiet ((tokens B l).step d) := by
  intro x y
  apply Inv.quiet_next.quiet_step q
  apply Bool.eq_false_iff.mpr
  intro f
  exact absent ⟨_, _, ((h.found_iff ht x y).1 f).2⟩

/-- An occurrence at a cell raises the alarm beside its station. -/
theorem Inv.raised (h : Inv B l N c t d) (ht : t + 1 = N) (hN : 2 ≤ N) {X Y : Int}
    (occ : occursAt l c X Y) : ((tokens B l).step d (N*X+1) (N*Y+1)).clock = 2 := by
  have e (X : Int) : (N*X+1 + -1) % N = 0 ∧ (N*X+1 + -1) / N = X := by
    rw [Int.add_neg_cancel_right]
    exact ⟨Int.mul_emod_right _ _, Int.mul_ediv_cancel_left _ (by omega)⟩
  have f : found B l (view d (N*X+1) (N*Y+1)) (-1,-1) = true := by
    rw [h.found_iff ht, (e X).2, (e Y).2]
    exact ⟨⟨(e X).1, (e Y).1⟩, occ⟩
  have m : ¬((d (N*X+1) (N*Y+1)).mark = true) := by
    rw [h.mark, decide_eq_true_eq]
    rintro ⟨g, _⟩
    rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at g
    omega
  rw [tokens_view, tokenRule, view_origin, ite_eq_right m]
  show groundClock B l _ = 2
  unfold groundClock
  rw [f, Bool.or_true]; rfl

/-- The stations are where they were. -/
theorem mark_step (d : Config (Tok B l)) (x y : Int) : ((tokens B l).step d x y).mark = (d x y).mark := by
  rw [tokens_view, tokenRule, view_origin]
  cases m : (d x y).mark with
  | false => rfl
  | true => simp only [↓reduceIte]; split <;> rfl

theorem mark_iter (n : Nat) (d : Config (Tok B l)) (x y : Int) :
    (iter (tokens B l).step n d x y).mark = (d x y).mark := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => exact (ih _).trans (mark_step d x y)

theorem alarm_step {d : Config (Tok B l)} {x y x' y' : Int} (m : (d x y).mark = false)
    (a : (d x' y').clock = 2) (hx : -2 ≤ x' - x ∧ x' - x ≤ 2) (hy : -2 ≤ y' - y ∧ y' - y ≤ 2) :
    ((tokens B l).step d x y).clock = 2 := by
  have n : (near.any fun q => decide ((view d x y q).clock = 2)) = true := by
    rw [List.any_eq_true]
    refine ⟨(x'-x, y'-y), mem_near.2 ⟨hx.1, hx.2, hy.1, hy.2⟩, decide_eq_true ?_⟩
    show (d (x + (x'-x)) (y + (y'-y))).clock = 2
    rw [show x + (x'-x) = x' by omega, show y + (y'-y) = y' by omega]; exact a
  rw [tokens_view, tokenRule, view_origin, m]
  show groundClock B l _ = 2
  unfold groundClock
  rw [n, Bool.true_or]; rfl

/-- The alarm spreads over the ground and passes the stations. -/
theorem spread (hN : 2 ≤ N) (mk : ∀ x y, (d x y).mark = decide (x % N = 0 ∧ y % N = 0))
    {x0 y0 : Int} (g0 : ¬(x0 % N = 0 ∧ y0 % N = 0)) (a : (d x0 y0).clock = 2) (n : Nat) :
    ∀ x y : Int, ¬(x % N = 0 ∧ y % N = 0) → x0 - n ≤ x → x ≤ x0 + n → y0 - n ≤ y → y ≤ y0 + n →
      (iter (tokens B l).step n d x y).clock = 2 := by
  induction n with
  | zero =>
    intro x y _ h1 h2 h3 h4
    have ex : x = x0 := by omega
    have ey : y = y0 := by omega
    rw [ex, ey]; exact a
  | succ n ih =>
    intro x y g h1 h2 h3 h4
    rw [iter_add _ n 1]
    have m : (iter (tokens B l).step n d x y).mark = false := by
      rw [mark_iter, mk]; exact decide_eq_false g
    have unit (z : Int) (h : z % (N:Int) = 0) : (z + 1) % (N:Int) ≠ 0 ∧ (z - 1) % (N:Int) ≠ 0 := by
      obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h
      constructor
      · rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · rw [show (N:Int)*k - 1 = (N-1) + N*(k-1) by rw [Int.mul_sub]; omega, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by omega)]; omega
    -- one cell towards the source of the alarm, in both coordinates
    obtain ⟨x1, hx1, hx1'⟩ : ∃ x1, (-1 ≤ x1 - x ∧ x1 - x ≤ 1) ∧ (x0 - n ≤ x1 ∧ x1 ≤ x0 + n) := by
      by_cases p : x < x0
      · exact ⟨x+1, by omega, by omega⟩
      · by_cases q : x = x0
        · exact ⟨x, by omega, by omega⟩
        · exact ⟨x-1, by omega, by omega⟩
    obtain ⟨y1, hy1, hy1'⟩ : ∃ y1, (-1 ≤ y1 - y ∧ y1 - y ≤ 1) ∧ (y0 - n ≤ y1 ∧ y1 ≤ y0 + n) := by
      by_cases p : y < y0
      · exact ⟨y+1, by omega, by omega⟩
      · by_cases q : y = y0
        · exact ⟨y, by omega, by omega⟩
        · exact ⟨y-1, by omega, by omega⟩
    by_cases g1 : x1 % (N:Int) = 0 ∧ y1 % (N:Int) = 0
    · -- this cell is a station, so a second step is made in one coordinate
      by_cases ex : x1 = x0
      · have ey : y1 ≠ y0 := by rintro rfl; exact g0 (ex ▸ g1)
        by_cases p : y1 < y0
        · exact alarm_step m (ih x1 (y1+1) (fun h => (unit y1 g1.2).1 h.2) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
        · exact alarm_step m (ih x1 (y1-1) (fun h => (unit y1 g1.2).2 h.2) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
      · by_cases p : x1 < x0
        · exact alarm_step m (ih (x1+1) y1 (fun h => (unit x1 g1.1).1 h.1) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
        · exact alarm_step m (ih (x1-1) y1 (fun h => (unit x1 g1.1).2 h.1) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
    · exact alarm_step m (ih x1 y1 g1 (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega)

variable (B l) in
/-- **The orbit.** The token automaton runs the source with N steps for each
generation, and without an occurrence the ground stays quiet. -/
theorem tokens_orbit (hN : 2 ≤ N) (even : N % 2 = 0) (c : Config S) (t : Nat) :
    Inv B l N (iter B.step (t/N) c) (t%N) (iter (tokens B l).step t (layout N _ _ c)) ∧
    ((∀ k, ¬PresentPlane l (iter B.step k c)) → Quiet (iter (tokens B l).step t (layout N _ _ c))) := by
  induction t with
  | zero =>
    rw [Nat.zero_div, Nat.zero_mod]
    refine ⟨layout_inv B l N c, fun _ x y => ?_⟩
    show (layout N _ _ c x y).clock ≠ 2
    unfold layout
    split <;> (show (0 : Fin 3) ≠ 2; decide)
  | succ t ih =>
    obtain ⟨inv, quiet⟩ := ih
    have lt := Nat.mod_lt t (show 0 < N by omega)
    have dm := Nat.div_add_mod t N
    rw [iter_add _ t 1]
    show Inv B l N _ _ ((tokens B l).step _) ∧ (_ → Quiet ((tokens B l).step _))
    by_cases small : t % N + 1 < N
    · have e : t + 1 = t % N + 1 + N * (t / N) := by omega
      have e1 : (t+1) / N = t / N := by
        rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt small, Nat.zero_add]
      have e2 : (t+1) % N = t % N + 1 := by
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
      rw [e1, e2]
      exact ⟨inv.next small, fun no => inv.quiet_next small (quiet no)⟩
    · have full : t % N + 1 = N := by omega
      have e : t + 1 = N * (t / N + 1) := by rw [Nat.mul_succ]; omega
      have e1 : (t+1) / N = t / N + 1 := by rw [e, Nat.mul_div_cancel_left _ (by omega)]
      have e2 : (t+1) % N = 0 := by rw [e, Nat.mul_mod_right]
      rw [e1, e2, iter_add _ (t/N) 1]
      exact ⟨inv.last full even, fun no => inv.quiet_last full (quiet no) (no _)⟩

/-- At the end of a generation a station shows its letter and nothing else. -/
theorem tokens_station (hN : 2 ≤ N) (even : N % 2 = 0) (c : Config S) (k : Nat) (x y : Int) :
    iter (tokens B l).step (N*k) (layout N _ _ c) (N*x) (N*y) = station _ _ (iter B.step k c x y) := by
  have inv := (tokens_orbit B l hN even c (N*k)).1
  have pos : (N : Int) ≠ 0 := by omega
  rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_mod_right] at inv
  have g : ((N:Int)*x) % N = 0 ∧ ((N:Int)*y) % N = 0 := ⟨Int.mul_emod_right _ _, Int.mul_emod_right _ _⟩
  have tk : tok N (iter B.step k c) (N*x) (N*y) = .inl (iter B.step k c x y) := by
    unfold tok
    rw [ite_eq_left g, Int.mul_ediv_cancel_left _ pos, Int.mul_ediv_cancel_left _ pos]
  apply Cell.ext
  · rw [inv.mark, decide_eq_true g]; rfl
  · rw [inv.clock _ _ g]; rfl
  · rw [inv.beat]; simp only [Int.natCast_zero, Int.add_zero]; rw [tk]; rfl
  · funext i; rw [inv.row]; simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero]; rw [tk]; rfl
  · funext i; rw [inv.pat]; simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero]; rw [tk]; rfl

/-- After an occurrence an empty square of the ground is alarmed. -/
theorem tokens_alarm (hN : 2 ≤ N) (even : N % 2 = 0) {c : Config S} {k : Nat} {X Y : Int}
    (occ : occursAt l (iter B.step k c) X Y) (i j : Int) (hi : 0 < i) (hi' : i < N) (hj : 0 < j) (hj' : j < N) :
    iter (tokens B l).step (N*(k+2)) (layout N _ _ c) (N*X+i) (N*Y+j) = alarmed S _ _ := by
  have off (X i : Int) (h : 0 < i) (h' : i < N) : ((N:Int)*X+i) % N ≠ 0 := by
    rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) h']; omega
  have before := (tokens_orbit B l hN even c (N*k+(N-1))).1
  have e1 : (N*k+(N-1)) / N = k := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have e2 : (N*k+(N-1)) % N = N-1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2] at before
  have up := before.raised (by omega) hN occ
  have at1 : iter (tokens B l).step (N*(k+1)) (layout N _ _ c)
      = (tokens B l).step (iter (tokens B l).step (N*k+(N-1)) (layout N _ _ c)) := by
    rw [show N*(k+1) = N*k+(N-1)+1 by rw [Nat.mul_succ]; omega, iter_add _ _ 1]; rfl
  rw [← at1] at up
  have inv1 := (tokens_orbit B l hN even c (N*(k+1))).1
  have inv2 := (tokens_orbit B l hN even c (N*(k+2))).1
  rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_mod_right] at inv2
  have lit := spread hN inv1.mark (fun h => off X 1 (by omega) (by omega) h.1) up N
    (N*X+i) (N*Y+j) (fun h => off X i hi hi' h.1) (by omega) (by omega) (by omega) (by omega)
  rw [← iter_add, ← Nat.mul_succ] at lit
  have g : ¬(((N:Int)*X+i) % N = 0 ∧ ((N:Int)*Y+j) % N = 0) := fun h => off X i hi hi' h.1
  have tk : tok N (iter B.step (k+2) c) (N*X+i) (N*Y+j) = .inr 0 := by unfold tok; rw [ite_eq_right g]
  apply Cell.ext
  · rw [inv2.mark, decide_eq_false g]; rfl
  · exact lit
  · rw [inv2.beat]; simp only [Int.natCast_zero, Int.add_zero]; rw [tk]; rfl
  · funext i; rw [inv2.row]; simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero]; rw [tk]; rfl
  · funext i; rw [inv2.pat]; simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero]; rw [tk]; rfl

variable (B l) in
/-- The alarm is a fixed state. -/
theorem alarmed_fixed : (tokens B l).step (const (alarmed S _ _)) = const (alarmed S _ _) := by
  funext x y
  have m : ((const (alarmed S B.nbhd.length l.length)) x y).mark = false := rfl
  apply Cell.ext
  · rw [mark_step]
  · exact alarm_step (x' := x) (y' := y) m rfl (by omega) (by omega)
  all_goals (rw [tokens_view, tokenRule, view_origin, m]; rfl)

/-- No state without an alarm is fixed, because its clock runs. -/
theorem quiet_moving {u : Tok B l} (h : u.clock ≠ 2) : (tokens B l).step (const u) ≠ const u := by
  intro e
  have e := congrArg Cell.clock (congrFun (congrFun e 0) 0)
  have n : (near.any fun q => decide ((view (const u) 0 0 q).clock = 2)) = false := by
    rw [List.any_eq_false]
    intro p _
    rw [decide_eq_true_eq]
    exact h
  rw [tokens_view, tokenRule, view_origin] at e
  have f := (flip_two h).2
  cases m : u.mark with
  | true =>
    have m' : ((const u) 0 0 : Tok B l).mark = true := m
    rw [ite_eq_left m'] at e
    split at e <;> exact f e
  | false =>
    have m' : ¬(((const u) 0 0 : Tok B l).mark = true) := by
      show ¬(u.mark = true)
      rw [m]; decide
    rw [ite_eq_right m'] at e
    have no : found B l (view (const u) 0 0) (-1,-1) = false := by
      unfold found
      show (u.mark && _ && _) = false
      rw [m]; rfl
    have e : groundClock B l (view (const u) 0 0) = u.clock := e
    unfold groundClock at e
    rw [n, no] at e
    exact f e

end

/-! ### Part 3. Transfer for planar sources -/

private theorem same_site (d : Config β) {x x' y y' : Int} (hx : x = x') (hy : y = y') : d x y = d x' y' := by
  rw [hx, hy]

/-- A filled rectangle of P × K cells. -/
def patch (P K : Nat) (f : Int → Int → β) : Pattern β :=
  (List.range P).flatMap fun (i : Nat) => (List.range K).map fun (j : Nat) => ((i:Int), (j:Int), f i j)

theorem occursAt_patch (P K : Nat) (f : Int → Int → β) (c : Config β) (X Y : Int) :
    occursAt (patch P K f) c X Y ↔
      ∀ i j : Int, 0 ≤ i → i < P → 0 ≤ j → j < K → c (X+i) (Y+j) = f i j := by
  constructor
  · intro h i j hi hi' hj hj'
    have := h (i, j, f i j) (by
      unfold patch
      rw [List.mem_flatMap]
      refine ⟨i.toNat, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨j.toNat, List.mem_range.mpr (by omega), ?_⟩⟩
      rw [Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj])
    exact this
  · intro h r hr
    unfold patch at hr
    rw [List.mem_flatMap] at hr
    obtain ⟨i, hi, hr⟩ := hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    exact h i j (by omega) (by omega) (by omega) (by omega)

variable {S : Type}

/-- **Transfer for planar sources.** Let B be a planar automaton on a finite
alphabet and l a finite pattern. Every intrinsically universal host F, also
in the wider sense, has an encoding of the configurations of B by W × H
blocks, a delay g, a translation v, a rectangle of w × h cells inside the
blocks and a filled rectangle Q of P × K cells, all fixed before the
configuration, such that for every configuration c of B:
after g k steps the host shows the rectangle ψ s in the block of each cell
with the state s in generation k, for every k, moved by k v; and l occurs in the orbit of c
exactly if Q occurs in the host orbit, at any translate and any time. -/
theorem planar_transfer [DecidableEq S] {F : Automaton β} (universal : Universal F)
    (code : Coded S) (B : Automaton S) (l : List (Int × Int × S)) :
    ∃ (W H w h : Int) (g : Nat) (v : Int × Int) (φ ψ : S → Int → Int → β) (P K : Nat) (f : Int → Int → β),
      0 < g ∧ 0 < w ∧ w ≤ W ∧ 0 < h ∧ h ≤ H ∧ 0 < P ∧ 0 < K ∧ RectInjective w h ψ ∧
      (∀ s i j, 0 ≤ i → i < w → 0 ≤ j → j < h → φ s i j = ψ s i j) ∧
      (∀ (c : Config S) (k : Nat) (x y i j : Int), 0 ≤ i → i < w → 0 ≤ j → j < h →
        iter F.step (g*k) (encRect W H φ c) (W*x+i + k*v.1) (H*y+j + k*v.2)
          = ψ (iter B.step k c x y) i j) ∧
      TransfersUnder F (encRect W H φ) B.step (PresentPlane l) (· = patch P K f) := by
  obtain ⟨w, h, g, v, φ, r⟩ := universal.coded (codedCell code _ _) (tokens B l)
  have hw := r.width
  have hh := r.height
  let D := Route.radius F.nbhd * g
  let m := 2*D + 2
  obtain ⟨N, hN, even, hmN⟩ : ∃ N : Nat, 2 ≤ N ∧ N % 2 = 0 ∧ m < N :=
    ⟨2*(m+1), by omega, Nat.mul_mod_right _ _, by omega⟩
  have posN : (0:Int) < N := by omega
  let block : S → Int → Int → β := fun s i j =>
    φ (if i / w = 0 ∧ j / h = 0 then station _ _ s else ground S _ _) (i % w) (j % h)
  let ψ : S → Int → Int → β := fun s => φ (station _ _ s)
  have enc (c : Config S) : encRect (w*N) (h*N) block c = encRect w h φ (layout N _ _ c) := by
    funext x y
    simp only [encRect, block, layout, ediv_block _ _ _ hw posN, ediv_block _ _ _ hh posN,
      emod_ediv_block _ _ _ hw posN, emod_ediv_block _ _ _ hh posN, emod_block]
  have big (w : Int) (hw : 0 < w) : w ≤ w*N := by
    have := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ N by omega) (Int.le_of_lt hw)
    rwa [Int.mul_one] at this
  have side (w : Int) (hw : 0 < w) : 2*((Route.radius F.nbhd * g : Nat) : Int) + 2*w ≤ w*m := by
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ w by omega) (show (0:Int) ≤ 2*D by omega)
    show 2*(D:Int) + 2*w ≤ w*((2*D+2 : Nat):Int)
    rw [Int.natCast_add, Int.mul_add, Int.natCast_mul]
    show 2*(D:Int) + 2*w ≤ w*(2*(D:Int)) + w*2
    omega
  have sideW := side w hw
  have sideH := side h hh
  refine ⟨w*N, h*N, w, h, g*N, times N v, block, ψ, (w*m).toNat, (h*m).toNat,
    fun i j => φ (alarmed S _ _) (i % w) (j % h), Nat.mul_pos r.delay (by omega), hw, big w hw, hh, big h hh,
    by omega, by omega, ?_, ?_, ?_, fun c => ?_⟩
  · intro s t e
    have := congrArg Cell.beat (r.inj _ _ e)
    exact Sum.inl.inj this
  · intro s i j hi hi' hj hj'
    show φ _ (i % w) (j % h) = φ _ i j
    rw [Int.ediv_eq_zero_of_lt hi hi', Int.ediv_eq_zero_of_lt hj hj', Int.emod_eq_of_lt hi hi',
      Int.emod_eq_of_lt hj hj']
    rfl
  · intro c k x y i j hi hi' hj hj'
    have e := congrFun (congrFun (r.rounds (N*k) (layout N _ _ c)) (w*(N*x)+i)) (h*(N*y)+j)
    rw [read_rect hw hh φ hi hi' hj hj', tokens_station hN even] at e
    rw [enc, Nat.mul_assoc]
    refine Eq.trans ?_ e
    show _ = iter F.step (g*(N*k)) _ (w*(N*x)+i + (N*k : Nat)*v.1) (h*(N*y)+j + (N*k : Nat)*v.2)
    apply same_site
    · show w*N*x + i + k*(N*v.1) = _
      rw [Int.mul_assoc, Int.natCast_mul, ← Int.mul_assoc (k:Int), Int.mul_comm (k:Int)]
    · show h*N*y + j + k*(N*v.2) = _
      rw [Int.mul_assoc, Int.natCast_mul, ← Int.mul_assoc (k:Int), Int.mul_comm (k:Int)]
  · rw [enc]
    constructor
    · rintro ⟨k, X, Y, occ⟩
      let n := N*(k+2)
      refine ⟨_, rfl, g*n, w*(N*X+1) + (times n v).1, h*(N*Y+1) + (times n v).2, ?_⟩
      rw [occursAt_patch]
      intro i j hi hi' hj hj'
      have hi'' : i < w*m := by omega
      have hj'' : j < h*m := by omega
      have i1 := Int.emod_add_mul_ediv i w
      have j1 := Int.emod_add_mul_ediv j h
      have i2 : 0 ≤ i/w := Int.ediv_nonneg hi (by omega)
      have j2 : 0 ≤ j/h := Int.ediv_nonneg hj (by omega)
      have i3 : i/w < m := Int.ediv_lt_of_lt_mul hw (by rw [Int.mul_comm]; exact hi'')
      have j3 : j/h < m := Int.ediv_lt_of_lt_mul hh (by rw [Int.mul_comm]; exact hj'')
      have e := congrFun (congrFun (r.rounds n (layout N _ _ c)) (w*(N*X+(i/w+1)) + i%w)) (h*(N*Y+(j/h+1)) + j%h)
      rw [read_rect hw hh φ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hw)
        (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hh),
        tokens_alarm hN even occ _ _ (by omega) (by omega) (by omega) (by omega)] at e
      rw [← e]
      show _ = iter F.step (g*n) _ (_ + (times n v).1) (_ + (times n v).2)
      apply same_site
      · simp only [Int.mul_add, Int.mul_one]; omega
      · simp only [Int.mul_add, Int.mul_one]; omega
    · rintro ⟨_, rfl, t, X, Y, seen⟩
      rw [occursAt_patch] at seen
      apply Classical.byContradiction
      intro none
      have quiet (k : Nat) := (tokens_orbit B l hN even c k).2 fun k h => none ⟨k, h⟩
      refine no_patch r (alarmed_fixed B l) (fun k x y => quiet_moving (quiet k x y))
        (P := w*m) (K := h*m) ?_ ?_ t X Y fun i j hi hi' hj hj' =>
          seen i j hi (by omega) hj (by omega)
      · rw [Int.natCast_mul] at sideW; exact sideW
      · rw [Int.natCast_mul] at sideH; exact sideH

#print axioms no_patch
#print axioms planar_transfer
end CA.Wide
