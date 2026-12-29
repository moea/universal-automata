import QueueTransfer

/-! Two physical columns per bit and two ticks per generation.
Column 2i encodes the source bit with one of two codes chosen by the
parity of i plus the source generation. Column 2i+1 is a fixed spacer. -/
namespace CA.Weak.Staggered.Double
open CA.Strip54 Detector

def upper (p : Bool) (i : Int) := (i % 2 == 1) ^^ p

/-- Each entry is one row of the period. Its four low bits are the
values in column 2i, indexed by 2*((i+generation) mod 2) + source bit.
Bit four is the value in the intervening column 2i+1. -/
structure Tile where
  rows : List Nat
  sampleY : Int
  invert : Bool

def spacer (s : Tile) (y : Int) : Bool :=
  (s.rows.getD (y % s.rows.length).toNat 0).testBit 4

def data (s : Tile) (u a : Bool) (y : Int) : Bool :=
  (s.rows.getD (y % s.rows.length).toNat 0).testBit (2*u.toNat+a.toNat)

def paint (s : Tile) (p : Bool) (row : Int → Bool) : Config Bool :=
  fun x y => if x % 2 = 0 then data s (upper p (x/2)) (row (x/2)) y else spacer s y

/-- After one tick, the data column still depends on just one bit.
The spacer immediately to its right sees this bit and the next. -/
def first (s : Tile) (r : Rule) (u a : Bool) (y : Int) :=
  r.next (data s u a y) (data s u a (y-1)) (spacer s y) (data s u a (y+1)) (spacer s y)

def between (s : Tile) (r : Rule) (u a b : Bool) (y : Int) :=
  r.next (spacer s y) (spacer s (y-1)) (data s (!u) b y) (spacer s (y+1)) (data s u a y)

/-- At the end of two ticks the encoding switches phase. -/
def goodRow (s : Tile) (r : Rule) (y : Int) : Prop :=
  ∀ u l a b : Bool,
    r.next (first s r u a y) (first s r u a (y-1)) (between s r u a b y)
      (first s r u a (y+1)) (between s r (!u) l a y) = data s (!u) (local54 l a b) y ∧
    r.next (between s r u a b y) (between s r u a b (y-1)) (first s r (!u) b y)
      (between s r u a b (y+1)) (first s r u a y) = spacer s y

instance (s : Tile) (r : Rule) (y : Int) : Decidable (goodRow s r y) := by unfold goodRow; infer_instance

/-- Check both parities and every row of the repeating block. -/
def good (s : Tile) (n : Nat) : Prop :=
  0 < s.rows.length ∧
  (∀ a, data s true a s.sampleY = (s.invert ^^ a)) ∧
  ∀ y ∈ List.range s.rows.length, goodRow s (Rule.ofNat n) y

instance (s : Tile) (n : Nat) : Decidable (good s n) := by unfold good; infer_instance

variable {s : Tile} {n : Nat}

theorem all_rows (h : good s n) (y : Int) : goodRow s (Rule.ofNat n) y := by
  let w : Int := s.rows.length
  have hw : 0 < w := by unfold w; exact_mod_cast h.1
  have lo := Int.emod_nonneg y (Int.ne_of_gt hw)
  have hi := Int.emod_lt_of_pos y hw
  have e := h.2.2 (y % w).toNat (List.mem_range.mpr (by omega))
  have mod_first (u a : Bool) (i : Int) :
      first s (Rule.ofNat n) u a (i % w) = first s (Rule.ofNat n) u a i := by
    simp only [w,first,data,spacer,Int.emod_emod,Int.emod_sub_emod,Int.emod_add_emod]
  have mod_between (u a b : Bool) (i : Int) :
      between s (Rule.ofNat n) u a b (i % w) = between s (Rule.ofNat n) u a b i := by
    simp only [w,between,data,spacer,Int.emod_emod,Int.emod_sub_emod,Int.emod_add_emod]
  have f (u a : Bool) (i j : Int) (hj : i%w=j%w) :
      first s (Rule.ofNat n) u a i = first s (Rule.ofNat n) u a j := by
    rw [← mod_first, hj, mod_first]
  have g (u a b : Bool) (i j : Int) (hj : i%w=j%w) :
      between s (Rule.ofNat n) u a b i = between s (Rule.ofNat n) u a b j := by
    rw [← mod_between, hj, mod_between]
  simp only [goodRow,show ((y%w).toNat : Int) = y%w by omega,mod_first,mod_between,
    f _ _ _ _ (Int.emod_sub_emod y w 1),f _ _ _ _ (Int.emod_add_emod y w 1),
    g _ _ _ _ _ (Int.emod_sub_emod y w 1),g _ _ _ _ _ (Int.emod_add_emod y w 1),
    data,spacer,w,Int.emod_emod] at e
  exact e

theorem next (p : Bool) (i : Int) : upper p (i+1) = !(upper p i) := by
  have rev : (i+1)%2 = 1 - i%2 := by omega
  unfold upper
  rw [rev]
  rcases show i%2 = 0 ∨ i%2 = 1 by omega with h|h <;> rw [h] <;> cases p <;> rfl

theorem toggle (p : Bool) (i : Int) : upper (!p) i = !(upper p i) := by
  unfold upper
  cases p <;> cases (i%2 == 1) <;> rfl

theorem even (s : Tile) (p : Bool) (row : Int → Bool) (x y : Int) :
    paint s p row (2*x) y = data s (upper p x) (row x) y := by
  simp [paint,show 2*x/2=x by omega,show 2*x%2=0 by omega]

theorem odd (s : Tile) (p : Bool) (row : Int → Bool) (x y : Int) :
    paint s p row (2*x+1) y = spacer s y := by
  simp [paint,show (2*x+1)%2=1 by omega]

theorem first_even (s : Tile) (r : Rule) (p : Bool) (row : Int → Bool) (x y : Int) :
    r.ca.step (paint s p row) (2*x) y = first s r (upper p x) (row x) y := by
  rw [Rule.step_eq,show 2*x-1=2*(x-1)+1 by omega]
  simp only [even,odd]
  rfl

theorem first_odd (s : Tile) (r : Rule) (p : Bool) (row : Int → Bool) (x y : Int) :
    r.ca.step (paint s p row) (2*x+1) y = between s r (upper p x) (row x) (row (x+1)) y := by
  rw [Rule.step_eq,show 2*x+1+1=2*(x+1) by omega,Int.add_sub_cancel]
  simp only [even,odd,next]
  rfl

theorem two (h : good s n) (p : Bool) (row : Int → Bool) :
    (Rule.ofNat n).ca.step ((Rule.ofNat n).ca.step (paint s p row)) =
      paint s (!p) (step54 row) := by
  funext x y
  obtain ⟨i,e⟩ : ∃ i : Int, x=2*i ∨ x=2*i+1 := ⟨x/2,by omega⟩
  have g := all_rows h y (upper p i) (row (i-1)) (row i) (row (i+1))
  rcases e with e|e
  · have prev : upper p (i-1) = !(upper p i) := by
      simpa only [Int.sub_add_cancel,Bool.not_not] using (congrArg Bool.not (next p (i-1))).symm
    rw [e,even,Rule.step_eq,show 2*i-1=2*(i-1)+1 by omega]
    simp only [first_even,first_odd,prev,Int.sub_add_cancel,toggle]
    exact g.1
  · rw [e,odd,Rule.step_eq,show 2*i+1+1=2*(i+1) by omega,Int.add_sub_cancel]
    simp only [first_even,first_odd,next]
    exact g.2

theorem orbit (h : good s n) (row : Int → Bool) (t : Nat) :
    iter (Rule.ofNat n).ca.step (4*t) (paint s false row) =
      paint s false (iter step54 (2*t) row) := by
  induction t generalizing row with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,Nat.add_comm,iter_add,Nat.mul_succ,Nat.add_comm,iter_add]
    change iter _ (4*t) ((Rule.ofNat n).ca.step ((Rule.ofNat n).ca.step
      ((Rule.ofNat n).ca.step ((Rule.ofNat n).ca.step _)))) = _
    rw [two h,two h]
    exact ih _

theorem sample (h : good s n) (row : Int → Bool) (t : Nat) (x : Int) (hx : x % 2 = 1) :
    iter (Rule.ofNat n).ca.step (8*t) (paint s false row) (2*x) s.sampleY =
      (s.invert ^^ Rule54.steps (4*t) row x) := by
  rw [show 8*t = 4*(2*t) by omega, orbit h,show 2*(2*t)=4*t by omega,same,even]
  unfold upper
  rw [hx]
  exact h.2.1 _

/-- The target bit is observed at a fixed row in column 2i. All
three probes use odd i, selecting the upper of the two codes. -/
theorem realizes (h : good s n) : QueueRealizes (Rule.ofNat n) (paint s false) := by
  have hh : 0 < (s.rows.length : Int) := by exact_mod_cast h.1
  let u : Stamp := ⟨2,s.rows.length,by decide,hh,false,.repeatAll,2,by decide,
    fun _ a _ i x y => if x.val = 0 then data s (upper false i) a y
      else spacer s y⟩
  have layout (row : Int → Bool) : u.paint row = paint s false row := by
    funext x y
    simp only [Stamp.paint,u,level,residue,Bool.false_eq_true,ite_false,
      paint,data,spacer,upper,Int.emod_emod]
  refine ⟨u, probes 2 8 (by decide) s.sampleY s.invert s.invert, layout,
    ⟨rfl,gap_injective 2 (by decide)⟩, ?_⟩
  intro z
  rw [probe_hit]
  refine (rule54_fixed_grid z.machine (z.state,z.tape)).trans ?_
  have at0 (u : Int → Bool) (t : Nat) (j : Int) := sample h u t (4*j+3) (by omega)
  have at1 (u : Int → Bool) (t : Nat) (j : Int) := sample h u t (4*j+3+644346) (by omega)
  have at2 (u : Int → Bool) (t : Nat) (j : Int) := sample h u t (4*j+3+684330) (by omega)
  have eq (a b : Bool) : (a ^^ b) = a ↔ b = false := by
    cases a <;> cases b <;> decide
  simp only [point,three,at0,at1,at2,eq,
    compiled,same_cycle,Rule54Lean.Stations.bit,Rule54Lean.Layout.bit]

theorem universal (h : good s n) : Universal (Rule.ofNat n) :=
  (realizes h).universal

end CA.Weak.Staggered.Double
