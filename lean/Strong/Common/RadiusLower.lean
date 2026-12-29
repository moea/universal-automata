import RadiusModel
import FiniteRepeat

/-! How many distinct pictures does a halting reduction need?
    The fixed source machine is assumed to host a small language of
    bounded searches with a subroutine for the encoder. The program
    performing the self-application is constructed in that language.
    The observer can be an arbitrary property of the whole picture. -/
namespace CA.RadiusLower
open Rule54Lean Tag SourceMachine U15Universal Gate MemoryLower
set_option maxHeartbeats 1000000

/-- Equality is decidable for the two drawn finite pictures, even if
    their lists differ in length, order or multiplicities. -/
def same (a b : Sites) : Bool :=
  (a.all fun p => draw b p.1 p.2) && (b.all fun p => draw a p.1 p.2)

theorem same_spec (a b : Sites) : same a b = true ↔ draw a = draw b := by
  simp only [same,Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨ab,ba⟩
    funext x y
    apply Bool.eq_iff_iff.mpr
    rw [draw,draw,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨fun h => of_decide_eq_true (ab (x,y) h),fun h => of_decide_eq_true (ba (x,y) h)⟩
  · intro eq
    constructor
    · rintro ⟨x,y⟩ h
      rw [←eq]
      simpa [draw] using h
    · rintro ⟨x,y⟩ h
      rw [eq]
      simpa [draw] using h

/-- A fragment of total computations. The only call to external code
    is the total finite-list encoder. -/
inductive Search : Type → Type → Type 1 where
  | fst {α β : Type} : Search (α × β) α
  | snd {α β : Type} : Search (α × β) β
  | pair {α β γ : Type} : Search α β → Search α γ → Search α (β × γ)
  | comp {α β γ : Type} : Search β γ → Search α β → Search α γ
  | tape : Search (Nat × Nat × Nat × Nat) Tape
  | encode : Search Tape Sites
  | different : Search (Sites × Sites) Bool
  | every {α : Type} : Search α Nat → Search (α × Nat) Bool → Search α Bool

def Search.eval (E : Tape → Sites) {α β : Type} : Search α β → α → β
  | .fst,x => x.1
  | .snd,x => x.2
  | .pair f g,x => (f.eval E x,g.eval E x)
  | .comp f g,x => f.eval E (g.eval E x)
  | .tape,(p,d,n,i) => code p d n i
  | .encode,t => E t
  | .different,(a,b) => !(same a b)
  | .every n f,x => (List.range (n.eval E x)).all fun i => f.eval E (x,i)

abbrev Args := Nat × Nat × Nat

variable {N : Nat} {U : Machine (Fin N)} {q : Fin N} {E : Tape → Sites} {test : Scene → Prop}

/-- The machine can execute these finite expressions with E as a
    subroutine. A program may depend on E, but must work on all inputs. -/
def Hosts (U : Machine (Fin N)) (q : Fin N) (E : Tape → Sites) : Prop :=
  ∀ f : Search Args Bool, ∃ p, ∀ d n i, i < 2^n →
    (Halts U q (code p d n i) ↔ f.eval E (d,n,i) = true)

/-- On (d,n,i), compare the picture for (d,d,n,i) with every earlier
    picture (d,d,n,j), j<i. No introspection on the program is used. -/
def first : Search Args Bool :=
  let d : Search Args Nat := .fst
  let n : Search Args Nat := .comp .fst .snd
  let i : Search Args Nat := .comp .snd .snd
  let picture (j : Search (Args × Nat) Nat) : Search (Args × Nat) Sites :=
    .comp .encode (.comp .tape (.pair (.comp d .fst)
      (.pair (.comp d .fst) (.pair (.comp n .fst) j))))
  .every i (.comp .different (.pair (picture (.comp i .fst)) (picture .snd)))

theorem first_spec (E : Tape → Sites) (d n i : Nat) :
    first.eval E (d,n,i) = true ↔
    ∀ j < i, draw (E (code d d n i)) ≠ draw (E (code d d n j)) := by
  simp [first,Search.eval,List.all_eq_true,←Bool.not_eq_true,same_spec]

/-- For a constant program prefix, the 2^n payloads give pairwise
    distinct pictures. In fact all of these inputs halt. -/
theorem separate (programs : Hosts U q E) (correct : Correct U q E test) :
    ∃ p, ∀ n i, i < 2^n →
      Halts U q (code p p n i) ∧
      ∀ j < i, draw (E (code p p n i)) ≠ draw (E (code p p n j)) := by
  obtain ⟨p,run⟩ := programs first
  refine ⟨p,?_⟩
  intro n i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have eq := (run p n i hi).trans (first_spec E p n i)
    suffices h : Halts U q (code p p n i) from ⟨h,eq.mp h⟩
    apply eq.mpr
    intro j lt samePic
    have earlier := (ih j lt (by omega)).1
    have later : Halts U q (code p p n i) := by
      rw [correct,samePic,←correct]
      exact earlier
    exact eq.mp later j lt samePic


/-- Assigning k independently visible bits can distinguish at most
    2^k of the separated pictures. The points need not be distinct. -/
theorem capacity {n : Nat} (pictures : Nat → Scene)
    (diff : ∀ i < 2^n, ∀ j < i, pictures i ≠ pictures j)
    (points : Sites)
    (outside : ∀ i < 2^n, ∀ j < i, ∀ x y, (x,y) ∉ points → pictures i x y = pictures j x y) :
    n ≤ points.length := by
  by_cases small : points.length < n
  · have h : 2^points.length < 2^n := by
      have up := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt small)
      rw [Nat.pow_succ] at up
      have := Nat.two_pow_pos points.length
      omega
    let bits := fun i => points.map fun a => pictures i a.1 a.2
    have length (i : Nat) : (bits i).length = points.length := by simp [bits]
    have bound (i : Nat) (_ : i ≤ 2^points.length) : number (bits i) < 2^points.length := by
      simpa only [length] using number_lt (bits i)
    obtain ⟨j,i,lt,le,e⟩ := collision _ bound
    have hi : i < 2^n := by omega
    have b := number_inj ((length j).trans (length i).symm) e
    apply False.elim
    apply diff i hi j lt
    funext x y
    by_cases inside : (x,y) ∈ points
    · exact (List.map_inj_left.mp b (x,y) inside).symm
    exact outside i hi j lt x y inside
  omega

/-- Four half-open sides, each of length r+1. -/
private def shell (r : Nat) : Sites := (List.range (r+1)).flatMap fun (i : Nat) =>
  let x := (i : Int)
  let y := (r : Int)+1-x
  [(x,y),(y,-x),(-x,-y),(-y,x)]

private theorem shell_size (r : Nat) : (shell r).length = 4*(r+1) := by
  simp [shell,List.length_flatMap,List.map_const']
  omega

private theorem shell_in (r : Nat) (x y : Int) (h : dist x y = r+1) : (x,y) ∈ shell r := by
  unfold dist at h
  simp only [shell,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq]
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 < y
    · exact ⟨x.toNat,by omega,Or.inl ⟨by omega,by omega⟩⟩
    by_cases z : 0 < x
    · exact ⟨(-y).toNat,by omega,Or.inr (Or.inl ⟨by omega,by omega⟩)⟩
    exact ⟨0,by omega,Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))⟩
  by_cases hy : y < 0
  · exact ⟨(-x).toNat,by omega,Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))⟩
  exact ⟨y.toNat,by omega,Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))⟩

def diamond : Nat → Sites
  | 0 => [(0,0)]
  | r+1 => diamond r ++ shell r

theorem diamond_size (r : Nat) : (diamond r).length = 1+2*r*(r+1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [diamond,List.length_append,shell_size,ih]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega

theorem diamond_in (r : Nat) (x y : Int) (h : dist x y ≤ r) : (x,y) ∈ diamond r := by
  induction r with
  | zero =>
    unfold dist at h
    simp [diamond,show x=0 by omega,show y=0 by omega]
  | succ r ih =>
    rw [diamond,List.mem_append]
    rcases Nat.lt_or_eq_of_le h with lt|eq
    · exact Or.inl (ih (by omega))
    exact Or.inr (shell_in _ _ _ eq)

/-- On x+y=a the diamond also bounds -r ≤ x-y ≤ r.
    Hence at most r+1 integer values of x suffice, starting at ⌈(a-r)/2⌉. -/
def cuts (lines : List Int) (r : Nat) : Sites :=
  lines.flatMap fun a => (List.range (r+1)).map fun (i : Nat) =>
    let x := (a-(r:Int)+1)/2+i
    (x,a-x)

theorem cuts_size (lines : List Int) (r : Nat) :
    (cuts lines r).length = lines.length*(r+1) := by
  induction lines with
  | nil => simp [cuts]
  | cons a ls ih =>
    simp only [cuts,List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem cuts_in (lines : List Int) (r : Nat) (x y : Int)
    (on : x+y ∈ lines) (h : dist x y ≤ r) : (x,y) ∈ cuts lines r := by
  unfold dist at h
  refine List.mem_flatMap.mpr ⟨x+y,on,List.mem_map.mpr
    ⟨(x-(x+y-(r:Int)+1)/2).toNat,List.mem_range.mpr (by omega),?_⟩⟩
  simp only [Prod.mk.injEq]
  constructor <;> omega


/-- Use the same constant prefix for the unrestricted and lane bounds.
    A radius covering the halting inputs alone must already suffice for
    all the payloads in the self-application family. -/
theorem bounds (programs : Hosts U q E) (correct : Correct U q E test) :
    ∃ c, ∀ n r, (∀ t, size t = c+2*n → Halts U q t → Fits (E t) r) →
      n ≤ 1+2*r*(r+1) ∧ ∀ lines, OnLines E lines → n ≤ lines.length*(r+1) := by
  obtain ⟨p,h⟩ := separate programs correct
  refine ⟨p+p+4,?_⟩
  intro n r small
  let pic := fun i => draw (E (code p p n i))
  have diff (i : Nat) (hi : i < 2^n) := (h n i hi).2
  have off (i : Nat) (hi : i < 2^n) := small (code p p n i) (by rw [code_size]; omega) (h n i hi).1
  have agree (i : Nat) (hi : i < 2^n) (j : Nat) (lt : j < i) (x y : Int)
      (far : r < dist x y) : pic i x y = pic j x y :=
    (off i hi x y far).trans (off j (by omega) x y far).symm
  constructor
  · rw [←diamond_size]
    apply capacity pic diff
    intro i hi j lt x y out
    exact agree i hi j lt x y (Nat.lt_of_not_le (fun le => out (diamond_in _ _ _ le)))
  intro lines lane
  rw [←cuts_size]
  apply capacity pic diff
  intro i hi j lt x y out
  by_cases inLane : x+y ∈ lines
  · exact agree i hi j lt x y (Nat.lt_of_not_le (fun le => out (cuts_in _ _ _ _ inLane le)))
  exact lane _ _ x y inLane

/-- Worst-case radius through every size budget L, with a constant
    additive cost c for the self-application prefix and rounding. -/
theorem budget (programs : Hosts U q E) (correct : Correct U q E test) :
    ∃ c, ∀ L r, (∀ t, size t ≤ L → Fits (E t) r) →
      L ≤ c + 2*(1+2*r*(r+1)) ∧
      ∀ lines, OnLines E lines → L ≤ c + 2*(lines.length*(r+1)) := by
  obtain ⟨c,h⟩ := bounds programs correct
  refine ⟨c+1,?_⟩
  intro L r small
  by_cases big : c ≤ L
  · have b := h ((L-c)/2) r (fun t len _ => small t (by omega))
    refine ⟨by omega,?_⟩
    intro lines on
    have := b.2 lines on
    omega
  exact ⟨by omega,fun _ _ => by omega⟩

#print axioms first_spec
#print axioms separate
#print axioms capacity
#print axioms bounds
#print axioms budget
end CA.RadiusLower
